import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s27510 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178785) (lf 57349) (lf 57349)) (node (lf 53330676293661) (lf 1135033563021803622) (lf 53330676293661) (lf 53330676293661)) (node (lf 17114325167) (lf 96766418878476) (lf 17114325167) (lf 17114325167)) (lf 8255299691)) (node (node (lf 900812293645844612) (lf 3277149) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12550774947) (lf 136351119769646) (lf 12550774947) (lf 12550774947)) (node (lf 1035945575395639430) (lf 9445723839029763080212) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 141303419363505)) (node (node (lf 5838675991) (lf 13087653934) (lf 5838675991) (lf 5838675991)) (node (lf 11216124826914795126824) (lf 7822176177757792567324) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1540282755446358038) (lf 129754184122416) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 70926889361469)) (node (node (lf 51129237020685) (lf 954870335063883822) (lf 51129237020685) (lf 51129237020685)) (node (lf 1414197357364863002) (lf 9372080991117006307372) (lf 1414197357364863002) (lf 1414197357364863002)) (lf 123710025195735) (lf 141304359002353))) (node (node (node (lf 1597575) (lf 3359031) (lf 1597575) (lf 1597575)) (node (lf 864779649745649816) (lf 92369446043676) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115691323553) (lf 8191345237617185357836) (lf 106115691323553) (lf 106115691323553)) (lf 13429788193594314408036)) (node (node (lf 94568470126724) (lf 3457383) (lf 94568470126724) (lf 94568470126724)) (node (lf 7315365933) (lf 136352327729216) (lf 7315365933) (lf 7315365933)) (node (lf 1794243) (lf 107762474844186) (lf 1794243) (lf 1794243)) (lf 137455329886418)) (node (node (lf 10330428900450345598996) (lf 878287699444989976) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1080969475564880040) (lf 7822257242551085383708) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 6376087635) (lf 129754989428796) (lf 6376087635) (lf 6376087635)) (lf 141304224653533)) (node (node (lf 121506840682645) (lf 963877535123947578) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738221977629) (lf 6936669400828223897608) (lf 35738221977629) (lf 35738221977629)) (lf 70925010313249) (lf 141303419248833))) (node (node (node (lf 9463472261) (lf 3440961) (lf 9463472261) (lf 9463472261)) (node (lf 10773348923201055637508) (lf 117658348077086) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 9445602264933327044768) (lf 122055320911886) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 69826572574823)) (node (node (lf 5570256915) (lf 3391859) (lf 5570256915) (lf 5570256915)) (node (lf 34637904994319) (lf 125359358771296) (lf 34637904994319) (lf 34637904994319)) (node (lf 5839167571) (lf 8781650062872800903194) (lf 5839167571) (lf 5839167571)) (lf 16980549813)) (node (node (lf 1269787) (lf 878300893853155356) (lf 1269787) (lf 1269787)) (node (lf 1396149973103722518) (lf 9371909845535072895004) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 68725987057749) (lf 130855037943876) (lf 68725987057749) (lf 68725987057749)) (lf 14093889002893577404478)) (node (node (lf 52229017165851) (lf 1008916280780783688) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115557138605) (lf 8781541966586139164680) (lf 106115557138605) (lf 106115557138605)) (lf 106993846205060452603936802) (lf 3293449))) (node (node (node (lf 10134610055) (lf 3195211) (lf 10134610055) (lf 10134610055)) (node (lf 8486285992611741450374) (lf 95669054717996) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1026937276696404162) (lf 103364025614356) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 1144046262788374758)) (node (node (lf 86321931657363) (lf 3416479) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040452239) (lf 7822122132363240767512) (lf 16040452239) (lf 16040452239)) (node (lf 12544308434414017740820) (lf 130852622024736) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 8389615723)) (node (node (lf 18143888236565) (lf 774711499381112872) (lf 18143888236565) (lf 18143888236565)) (node (lf 3825541145) (lf 7084306415907579953182) (lf 3825541145) (lf 3825541145)) (node (lf 139103322218653) (lf 1818718) (lf 139103322218653) (lf 139103322218653)) (lf 70927023841345)) (node (node (lf 122606218076303) (lf 1035945575126450262) (lf 122606218076303) (lf 122606218076303)) (node (lf 4362592287) (lf 8117234002149041668108) (lf 4362592287) (lf 4362592287)) (lf 1099008066820260036) (lf 3227925)))) (node (node (node (node (lf 286727) (lf 3195173) (lf 286727) (lf 286727)) (node (lf 10625756967207516225564) (lf 1135043458626453624) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 70922862567473) (lf 7231970430594467725324) (lf 70922862567473) (lf 70922862567473)) (lf 1941739)) (node (node (lf 106507) (lf 3211615) (lf 106507) (lf 106507)) (node (lf 128654538801314) (lf 109963645616186) (lf 128654538801314) (lf 128654538801314)) (node (lf 180324806475784) (lf 8117288053041151606810) (lf 180324806475784) (lf 180324806475784)) (lf 16175177905)) (node (node (lf 10268893319) (lf 13423370312) (lf 10268893319) (lf 10268893319)) (node (lf 106114751783085) (lf 7379472334386467536924) (lf 106114751783085) (lf 106114751783085)) (node (lf 118211661586583) (lf 8707854091473201627184) (lf 118211661586583) (lf 118211661586583)) (lf 114852675792889672658419772)) (node (node (lf 88521223397525) (lf 1080971124630487086) (lf 88521223397525) (lf 88521223397525)) (node (lf 16845873339) (lf 9298239982621621616704) (lf 16845873339) (lf 16845873339)) (lf 123710025162911) (lf 141304358969569))) (node (node (node (lf 873787397950718084) (lf 3506487) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1008911880453062808) (lf 109961632350236) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 106115557171361) (lf 122055186694156) (lf 106115557171361) (lf 106115557171361)) (lf 13429788193594314358828)) (node (node (lf 9961593105863866925062) (lf 3244397) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11879686285) (lf 123158724870216) (lf 11879686285) (lf 11879686285)) (node (lf 6375989319) (lf 8781541976481743814682) (lf 6375989319) (lf 6375989319)) (lf 8121131093)) (node (node (lf 84122774184073) (lf 878307490654584856) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094074901) (lf 9150422815860589019164) (lf 4094074901) (lf 4094074901)) (node (lf 14832853203) (lf 122058407919676) (lf 14832853203) (lf 14832853203)) (lf 139104664527037)) (node (node (lf 103914386137229) (lf 900827140743299136) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723570810909) (lf 87970057289736) (lf 68723570810909) (lf 68723570810909)) (lf 15101321437) (lf 9482770506746634698944))) (node (node (node (lf 13221601413) (lf 3195205) (lf 13221601413) (lf 13221601413)) (node (lf 3154452519) (lf 138549069316126) (lf 3154452519) (lf 3154452519)) (node (lf 680003) (lf 5903651739295679725588) (lf 680003) (lf 680003)) (lf 69826438324271)) (node (node (lf 10403111059) (lf 3252619) (lf 10403111059) (lf 10403111059)) (node (lf 11879702695) (lf 136354743648356) (lf 11879702695) (lf 11879702695)) (node (lf 14295916691) (lf 103364830920736) (lf 14295916691) (lf 14295916691)) (lf 2039929)) (node (node (lf 85232590957988797898440714) (lf 1008913529384468508) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1564839) (lf 9371954881531346681884) (lf 1564839) (lf 1564839)) (node (lf 12839492374438441861204) (lf 1622086) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304358887647)) (node (node (lf 52228882915343) (lf 1117002671837872200) (lf 52228882915343) (lf 52228882915343)) (node (lf 139101174472877) (lf 129751499767816) (lf 139101174472877) (lf 139101174472877)) (lf 15772475619) (lf 3244301))) (node (node (node (lf 13356032135) (lf 3342667) (lf 13356032135) (lf 13356032135)) (node (lf 3288670217) (lf 117659287601196) (lf 3288670217) (lf 3288670217)) (node (lf 1026937276495052932) (lf 8117450179329202356244) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1974385)) (node (node (lf 117108525703317) (lf 3383707) (lf 117108525703317) (lf 117108525703317)) (node (lf 1450033) (lf 7822203197156533583896) (lf 1450033) (lf 1450033)) (node (lf 117112149942421) (lf 129753110380576) (lf 117112149942421) (lf 117112149942421)) (lf 17114833147)) (node (node (lf 15944730714125) (lf 900827139132686376) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416622761) (lf 9150539910550412492830) (lf 12416622761) (lf 12416622761)) (node (lf 1135030266232520860) (lf 1933420) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 70927023743041)) (node (node (lf 7010483411371519295630) (lf 1026943873429831776) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8523341883) (lf 6936669403027247153164) (lf 8523341883) (lf 8523341883)) (lf 1612349146651181094) (lf 3408153)))) (node (node (node (node (lf 548883) (lf 3457321) (lf 548883) (lf 548883)) (node (lf 123705863954589) (lf 86871619387416) (lf 123705863954589) (lf 123705863954589)) (node (lf 96718788228421268288241712) (lf 107761535320076) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 1925347)) (node (node (lf 1206980094170578948) (lf 3375457) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1417261) (lf 136351925076026) (lf 1417261) (lf 1417261)) (node (lf 13490512009) (lf 96767358402586) (lf 13490512009) (lf 13490512009)) (lf 1007715)) (node (node (lf 10671546503) (lf 15033983072) (lf 10671546503) (lf 10671546503)) (node (lf 106114751766697) (lf 8855211860285916020764) (lf 106114751766697) (lf 106114751766697)) (node (lf 118211594469526) (lf 107764756545596) (lf 118211594469526) (lf 118211594469526)) (lf 141304224768221)) (node (node (lf 86322065875085) (lf 954870335466537012) (lf 86322065875085) (lf 86322065875085)) (node (lf 1126004373065261210) (lf 9298185957018279116896) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 1008928926708973726) (lf 141304224751841))) (node (node (node (lf 73733) (lf 3440955) (lf 73733) (lf 73733)) (node (lf 15235080355) (lf 131951865233436) (lf 15235080355) (lf 15235080355)) (node (lf 106115288670369) (lf 6936669404126758780942) (lf 106115288670369) (lf 106115288670369)) (lf 132507057823917)) (node (node (lf 10604372102) (lf 3260783) (lf 10604372102) (lf 10604372102)) (node (lf 15906218125) (lf 123159530176596) (lf 15906218125) (lf 15906218125)) (node (lf 6375989263) (lf 129752707727386) (lf 6375989263) (lf 6375989263)) (lf 8389566517)) (node (node (lf 101715094446217) (lf 1008913529116033048) (lf 101715094446217) (lf 101715094446217)) (node (lf 134702859460757) (lf 9371810766343270563868) (lf 134702859460757) (lf 134702859460757)) (node (lf 16846151899) (lf 1605700) (lf 16846151899) (lf 16846151899)) (lf 9445872513900345131196)) (node (node (lf 6936696433977169445004) (lf 1026927930309902400) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 95509714816837451367415836) (lf 103363220307976) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 15101321377) (lf 3227907))) (node (node (node (lf 4764803079) (lf 3342661) (lf 4764803079) (lf 4764803079)) (node (lf 11745435815) (lf 102265856147496) (lf 11745435815) (lf 11745435815)) (node (lf 1728707) (lf 8117261028144852451348) (lf 1728707) (lf 1728707)) (lf 132507192090855)) (node (node (lf 46731190542357) (lf 3449251) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318524477583) (lf 136355548954736) (lf 97318524477583) (lf 97318524477583)) (node (lf 1744981) (lf 8117450185926272122912) (lf 1744981) (lf 1744981)) (lf 206716307144760)) (node (node (lf 120409073885339) (lf 1144021518205829148) (lf 120409073885339) (lf 120409073885339)) (node (lf 1515577) (lf 9371972895929856196636) (lf 1515577) (lf 1515577)) (node (lf 12839492374438441811996) (lf 8781641079862801956934) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 1153061709118554302)) (node (node (lf 88521357615247) (lf 1008922877850550356) (lf 88521357615247) (lf 88521357615247)) (node (lf 7084401006900703232156) (lf 8707854069482969071624) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 64328745918533) (lf 3162383))) (node (node (node (lf 9740205143286557491204) (lf 3408215) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 828759099802173576) (lf 136350985551916) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 98530627489893313900199942) (lf 120956211920916) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 70926084186161)) (node (node (lf 6641530511650192507012) (lf 3539327) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62125695688745) (lf 6346391615862070296604) (lf 62125695688745) (lf 62125695688745)) (node (lf 134704470204565) (lf 8707709976285125509168) (lf 134704470204565) (lf 134704470204565)) (lf 17114816747)) (node (node (lf 51129237069837) (lf 1080971124227833896) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953526425) (lf 9298185926231953539112) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701911) (lf 140753327095916) (lf 69825498701911) (lf 69825498701911)) (lf 70926889590849)) (node (node (lf 8191210140627843072142) (lf 1135030264486920288) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953575611) (lf 84671790792716) (lf 12953575611) (lf 12953575611)) (lf 130857387704518) (lf 3195163)))) (node (node (node (node (lf 1335429) (lf 3326257) (lf 1335429) (lf 1335429)) (node (lf 106113677893785) (lf 116558433779736) (lf 106113677893785) (lf 106113677893785)) (node (lf 96718788228420168508112928) (lf 122055186694156) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 68727060930661)) (node (node (lf 94568470126724) (lf 3342691) (lf 94568470126724) (lf 94568470126724)) (node (lf 33538393350157) (lf 116561118134336) (lf 33538393350157) (lf 33538393350157)) (node (lf 876623) (lf 8117414153830718210074) (lf 876623) (lf 876623)) (lf 2007251)) (node (node (lf 1253401) (lf 16644595832) (lf 1253401) (lf 1253401)) (node (lf 864788446912544936) (lf 6862972507520915324956) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6376104027) (lf 108864268189756) (lf 6376104027) (lf 6376104027)) (lf 139105067049149)) (node (node (lf 121506572230797) (lf 1116999922052169780) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723839311931) (lf 76974940848136) (lf 68723839311931) (lf 68723839311931)) (lf 1843297) (lf 141304224555201))) (node (node (node (lf 4630618117) (lf 3326269) (lf 4630618117) (lf 4630618117)) (node (lf 6778363945) (lf 92369580261406) (lf 6778363945) (lf 6778363945)) (node (lf 7121298999747529801888) (lf 87970459942926) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1135039063399415980)) (node (node (lf 1204243) (lf 3441009) (lf 1204243) (lf 1204243)) (node (lf 130304812884109) (lf 139652204838996) (lf 130304812884109) (lf 130304812884109)) (node (lf 1835208) (lf 120956614574106) (lf 1835208) (lf 1835208)) (lf 16712114389)) (node (node (lf 828750302635278484) (lf 1144021517937393688) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 134152768102548) (lf 8855392004271011168284) (lf 134152768102548) (lf 134152768102548)) (node (lf 9224371956933029675162) (lf 120959433146436) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9445872510601273245884)) (node (node (lf 8117414155484147122316) (lf 1135014321366990912) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 139101174472891) (lf 107761266884616) (lf 139101174472891) (lf 139101174472891)) (lf 141302345474209) (lf 3383707))) (node (node (node (lf 9597689991) (lf 3375433) (lf 9597689991) (lf 9597689991)) (node (lf 15503515811) (lf 125355600674856) (lf 15503515811) (lf 15503515811)) (node (lf 11953868501719538221060) (lf 8117288049742616723476) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 140203907735727)) (node (node (lf 83418980732527781374738436) (lf 3187075) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 131403519221903) (lf 139654620758136) (lf 131403519221903) (lf 131403519221903)) (node (lf 64327135043605) (lf 120957017227296) (lf 64327135043605) (lf 64327135043605)) (lf 16712106168)) (node (node (lf 981886983952629915) (lf 1026927928028200990) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8120639541) (lf 9298275991627431346204) (lf 8120639541) (lf 8120639541)) (node (lf 139103053766869) (lf 1802332) (lf 139103053766869) (lf 139103053766869)) (lf 2105473)) (node (node (lf 122606352326807) (lf 1135023667417153620) (lf 122606352326807) (lf 122606352326807)) (node (lf 9298023808193998979228) (lf 5682263784414951669772) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1099008066820260036) (lf 3293455))) (node (node (node (lf 110511187370117) (lf 3490139) (lf 110511187370117) (lf 110511187370117)) (node (lf 101166882300040) (lf 102266258800686) (lf 101166882300040) (lf 101166882300040)) (node (lf 127008023044231) (lf 130851816718356) (lf 127008023044231) (lf 127008023044231)) (lf 141303419363565)) (node (node (lf 7822230220957683957892) (lf 13087522846) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62126769446957) (lf 8412426952121298173980) (lf 62126769446957) (lf 62126769446957)) (node (lf 1098995421161226388) (lf 108863462883376) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 9372081034554964132026)) (node (node (lf 33537319477261) (lf 878307491996762156) (lf 33537319477261) (lf 33537319477261)) (node (lf 16711622809) (lf 9298167914032467279916) (lf 16711622809) (lf 16711622809)) (node (lf 105784551419033653416149022) (lf 8781713149551467921500) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70926621089889)) (node (node (lf 35736342749209) (lf 1117018065000661092) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819325103) (lf 8117288045344570212364) (lf 12819325103) (lf 12819325103)) (lf 1925227) (lf 3490077))))) (node (node (node (node (node (lf 155653) (lf 3211553) (lf 155653) (lf 155653)) (node (lf 53330676293657) (lf 1117024662070427760) (lf 53330676293657) (lf 53330676293657)) (node (lf 17114325151) (lf 8117360102938608271372) (lf 17114325151) (lf 17114325151)) (lf 16040960235)) (node (node (lf 7379454317793297612932) (lf 3293533) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15772115117) (lf 138550143057966) (lf 15772115117) (lf 15772115117)) (node (lf 1646665) (lf 9445732846229017837588) (lf 1646665) (lf 1646665)) (lf 16175194289)) (node (node (lf 5838725143) (lf 13087703092) (lf 5838725143) (lf 5838725143)) (node (lf 11216124835161333678124) (lf 8412471988117571960860) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1540278906820018198) (lf 130853695766576) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 68727329366077)) (node (node (lf 51131384569877) (lf 963877534318641198) (lf 51131384569877) (lf 51131384569877)) (node (lf 12819341499) (lf 7822284277342989189172) (lf 12819341499) (lf 12819341499)) (lf 140202833862875) (lf 141304359002337))) (node (node (node (lf 1335443) (lf 3408183) (lf 1335443) (lf 1335443)) (node (lf 1008894837821505688) (lf 94568469331996) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 141300197744817) (lf 120955675049996) (lf 141300197744817) (lf 141300197744817)) (lf 13429734148749317144620)) (node (node (lf 1171471) (lf 3539303) (lf 1171471) (lf 1171471)) (node (lf 7315234829) (lf 138551351017536) (lf 7315234829) (lf 7315234829)) (node (lf 1925315) (lf 9445615755937240875034) (lf 1925315) (lf 1925315)) (lf 2007157)) (node (node (lf 10330428896601853558792) (lf 878297595049787416) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1080969475564863656) (lf 8264979100320919928860) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 6376087579) (lf 130854501072956) (lf 6376087579) (lf 6376087579)) (lf 141304224653501)) (node (node (lf 103914654638221) (lf 1080971125435793466) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723839311925) (lf 84671522357256) (lf 68723839311925) (lf 68723839311925)) (lf 12987084341976450695200) (lf 9482770506747171700960))) (node (node (node (lf 10000343173) (lf 3522881) (lf 10000343173) (lf 10000343173)) (node (lf 10773348927599370584068) (lf 123155906297886) (lf 10773348927599370584068) (lf 10773348927599370584068)) (node (lf 9445602263833815416992) (lf 1163278) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 62129856897071)) (node (node (lf 10134659219) (lf 3473779) (lf 10134659219) (lf 10134659219)) (node (lf 61026184060943) (lf 136354475212896) (lf 61026184060943) (lf 61026184060943)) (node (lf 6107603027) (lf 96767761055776) (lf 6107603027) (lf 6107603027)) (lf 16443547861)) (node (node (lf 32437673631771) (lf 900827138327379996) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564857) (lf 8412724189696705167388) (lf 1564857) (lf 1564857)) (node (lf 53332555767837) (lf 140750642741316) (lf 53332555767837) (lf 53332555767837)) (lf 14093889002893577273406)) (node (node (lf 18144022421519) (lf 1026930679290298440) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115557138589) (lf 120955406614536) (lf 106115557138589) (lf 106115557138589)) (lf 15504023779) (lf 3326217))) (node (node (node (lf 11208351879) (lf 3244363) (lf 11208351879) (lf 11208351879)) (node (lf 1384489) (lf 102266124582956) (lf 1384489) (lf 1384489)) (node (lf 954873085387358340) (lf 8117414150532183326740) (lf 954873085387358340) (lf 954873085387358340)) (lf 1080995317913796782)) (node (node (lf 99516071190675) (lf 3441021) (lf 99516071190675) (lf 99516071190675)) (node (lf 131403384938639) (lf 7084261376612771282968) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544308438262509764628) (lf 140748226822176) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 8389615707)) (node (node (lf 18143888236557) (lf 878296496611885096) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120639529) (lf 7822176178857304195102) (lf 8120639529) (lf 8120639529)) (node (lf 139103053717661) (lf 129757271130206) (lf 139103053717661) (lf 139103053717661)) (lf 70927023808625)) (node (node (lf 122608365592731) (lf 1080981571400237142) (lf 122608365592731) (lf 122608365592731)) (node (lf 8523358271) (lf 81373255860236) (lf 8523358271) (lf 8523358271)) (lf 134156258156740) (lf 3277077)))) (node (node (node (node (lf 548871) (lf 3227941) (lf 548871) (lf 548871)) (node (lf 10625756967207516225560) (lf 1144050657881211000) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 70922862567457) (lf 103363488743436) (lf 70922862567457) (lf 70922862567457)) (lf 16040943843)) (node (node (lf 122891) (lf 3277151) (lf 122891) (lf 122891)) (node (lf 128655344124076) (lf 116560715481146) (lf 128655344124076) (lf 128655344124076)) (node (lf 180324806459400) (lf 87971265249306) (lf 180324806459400) (lf 180324806459400)) (lf 17248952497)) (node (node (lf 14429659287) (lf 14228676692) (lf 14429659287) (lf 14429659287)) (node (lf 106114751783081) (lf 7822194192156302082076) (lf 106114751783081) (lf 106114751783081)) (node (lf 122609976533143) (lf 122057602613296) (lf 122609976533143) (lf 122609976533143)) (lf 114852675792889672658288700)) (node (node (lf 88521223397517) (lf 1116999921649516590) (lf 88521223397517) (lf 88521223397517)) (node (lf 138001394393243) (lf 9298276011418640646208) (lf 138001394393243) (lf 138001394393243)) (lf 140202833862815) (lf 141304358904001))) (node (node (node (lf 1089541) (lf 3522871) (lf 1089541) (lf 1089541)) (node (lf 1335331) (lf 116558702215196) (lf 1335331) (lf 1335331)) (node (lf 106115557105825) (lf 129751768203276) (lf 106115557105825) (lf 106115557105825)) (lf 139104396091627)) (node (node (lf 9961593105864873598986) (lf 3260781) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 15906250925) (lf 136352864600136) (lf 15906250925) (lf 15906250925)) (node (lf 7449731143) (lf 120956614574106) (lf 7449731143) (lf 7449731143)) (lf 8121131061)) (node (node (lf 88520954929289) (lf 900827138058944536) (lf 88520954929289) (lf 88520954929289)) (node (lf 7852171285) (lf 9297996768450533867548) (lf 7852171285) (lf 7852171285)) (node (lf 16846135515) (lf 108864805060676) (lf 16846135515) (lf 16846135515)) (lf 139104664395965)) (node (node (lf 121506572181645) (lf 954870336271843392) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723570745373) (lf 87970057289736) (lf 68723570745373) (lf 68723570745373)) (lf 141302345490653) (lf 9482770504547611443392))) (node (node (node (lf 13221666949) (lf 3227973) (lf 13221666949) (lf 13221666949)) (node (lf 6912548903) (lf 139648580960286) (lf 6912548903) (lf 6912548903)) (node (lf 811075) (lf 6936669407425293664276) (lf 811075) (lf 811075)) (lf 69826438291503)) (node (node (lf 14161240211) (lf 3375481) (lf 14161240211) (lf 14161240211)) (node (lf 12819243183) (lf 138553766936676) (lf 12819243183) (lf 12819243183)) (node (lf 14698602707) (lf 8117414157129253093408) (lf 14698602707) (lf 14698602707)) (lf 206716776947828)) (node (node (lf 85232590957989897410068490) (lf 1026927927893983260) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564823) (lf 8855464061865049227292) (lf 1564823) (lf 1564823)) (node (lf 12839366271999406669852) (lf 129755660517446) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304358756543)) (node (node (lf 86441664369572614550798358) (lf 1135017070347386952) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 103915996946589) (lf 130851011411976) (lf 103915996946589) (lf 103915996946589)) (lf 15504007331) (lf 3260685))) (node (node (node (lf 1122313) (lf 3391829) (lf 1122313) (lf 1122313)) (node (lf 10920724719606218145800) (lf 123156845821996) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1630279) (lf 9445615752638705991700) (lf 1630279) (lf 1630279)) (lf 70926084202605)) (node (node (lf 99516071190661) (lf 3408255) (lf 99516071190661) (lf 99516071190661)) (node (lf 26941189365801) (lf 7084360455804573614104) (lf 26941189365801) (lf 26941189365801)) (node (lf 134705007206597) (lf 130852622024736) (lf 134705007206597) (lf 134705007206597)) (lf 16980599019)) (node (node (lf 33537051025429) (lf 954870334661230632) (lf 33537051025429) (lf 33537051025429)) (node (lf 12416622745) (lf 7822257249148155150376) (lf 12416622745) (lf 12416622745)) (node (lf 1135028616763703452) (lf 1949806) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 70927023611969)) (node (node (lf 8191075032088930599054) (lf 1035951072684589152) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4228243487) (lf 84671790792716) (lf 4228243487) (lf 4228243487)) (lf 1612345298024710182) (lf 3490073)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178801) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677910169) (lf 92369177608216) (lf 106113677910169) (lf 106113677910169)) (node (lf 96718788228421268288241696) (lf 107761535320076) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 2056427)) (node (node (lf 1206988890263601156) (lf 3440993) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 4094042157) (lf 138550948364346) (lf 4094042157) (lf 4094042157)) (node (lf 13490495625) (lf 8707655920994969059354) (lf 13490495625) (lf 13490495625)) (lf 1666398940121808978)) (node (node (lf 14429708439) (lf 15302418532) (lf 14429708439) (lf 14429708439)) (node (lf 132503030833321) (lf 9150359765465805717532) (lf 132503030833321) (lf 132503030833321)) (node (lf 122060220711062) (lf 8117450201319434911804) (lf 122060220711062) (lf 122060220711062)) (lf 141304224768189)) (node (node (lf 103914386186389) (lf 1008913530995081268) (lf 103914386186389) (lf 103914386186389)) (node (lf 1548349) (lf 9298276037806919712880) (lf 1548349) (lf 1548349)) (lf 1144037465621479582) (lf 141304224751809))) (node (node (node (lf 4630585349) (lf 3506491) (lf 4630585349) (lf 4630585349)) (node (lf 1859747) (lf 136349911810076) (lf 1859747) (lf 1859747)) (node (lf 141300197695665) (lf 84671925010446) (lf 141300197695665) (lf 141300197695665)) (lf 139104396091565)) (node (node (lf 11678113926) (lf 3285391) (lf 11678113926) (lf 11678113926)) (node (lf 103915728511117) (lf 125358553464916) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449731087) (lf 130852219371546) (lf 7449731087) (lf 7449731087)) (lf 7852564565)) (node (node (lf 101715631349897) (lf 1026927927625547800) (lf 101715631349897) (lf 101715631349897)) (node (lf 103366442524820) (lf 8855337961075482624028) (lf 103366442524820) (lf 103366442524820)) (node (lf 14967070875) (lf 129755526299716) (lf 14967070875) (lf 14967070875)) (lf 9445872513900345000124)) (node (node (lf 8117288054694580748428) (lf 1035935129564659776) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 95509714830349899516968988) (lf 8117414143935113560072) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 141302345490593) (lf 3252619))) (node (node (node (lf 1543626759) (lf 3162439) (lf 1543626759) (lf 1543626759)) (node (lf 11342766215) (lf 105564391079976) (lf 11342766215) (lf 11342766215)) (node (lf 1859779) (lf 84672327663636) (lf 1859779) (lf 1859779)) (lf 140203907735787)) (node (node (lf 46732801155093) (lf 3473785) (lf 46732801155093) (lf 46732801155093)) (node (lf 131403519221927) (lf 138554572243056) (lf 131403519221927) (lf 131403519221927)) (node (lf 51132995624981) (lf 107762877497376) (lf 51132995624981) (lf 51132995624981)) (lf 17181909236)) (node (node (lf 120409073901723) (lf 878300893987373086) (lf 120409073901723) (lf 120409073901723)) (node (lf 4362543157) (lf 9150666010240467468316) (lf 4362543157) (lf 4362543157)) (node (lf 123709890978005) (lf 8781650087062056714310) (lf 123709890978005) (lf 123709890978005)) (lf 1153061709118423230)) (node (node (lf 105014166282395) (lf 1035944475614822484) (lf 105014166282395) (lf 105014166282395)) (node (lf 9298023808194401697964) (lf 129751499767816) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 7315693637) (lf 3211535))) (node (node (node (lf 9740205152082650513412) (lf 3424599) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 101166882300070) (lf 138550008840236) (lf 101166882300070) (lf 101166882300070)) (node (lf 98531217785703672605851654) (lf 122055723565076) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1657395039200723052)) (node (node (lf 7822122132367603810436) (lf 13087473688) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62126769446959) (lf 7084261378811794538524) (lf 62126769446959) (lf 62126769446959)) (node (lf 1098999269653364932) (lf 107763951239216) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 17114816731)) (node (node (lf 51131384569883) (lf 1116999921246863400) (lf 51131384569883) (lf 51131384569883)) (node (lf 16711688377) (lf 8265096202707324796972) (lf 16711688377) (lf 16711688377)) (node (lf 53332690001951) (lf 140753461313646) (lf 53332690001951) (lf 53332690001951)) (lf 70926889525345)) (node (node (lf 8191210140077751713934) (lf 1144037463741677664) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575599) (lf 6493974566855176880140) (lf 12953575599) (lf 12953575599)) (lf 130857387704486) (lf 3244315)))) (node (node (node (node (lf 1597573) (lf 3375413) (lf 1597573) (lf 1597573)) (node (lf 123705863938201) (lf 125354526933016) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115691421873) (lf 1146892) (lf 106115691421873) (lf 106115691421873)) (lf 62129722662957)) (node (node (lf 10470137988) (lf 3359079) (lf 10470137988) (lf 10470137988)) (node (lf 59927477755949) (lf 123158187999296) (lf 59927477755949) (lf 59927477755949)) (node (lf 647179) (lf 103364428267546) (lf 647179) (lf 647179)) (lf 2056419)) (node (node (lf 13745439023113) (lf 16912449603) (lf 13745439023113) (lf 13745439023113)) (node (lf 8855301943827497320616) (lf 9297942725255005323292) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6241869907) (lf 120958896275516) (lf 6241869907) (lf 6241869907)) (lf 141304224719085)) (node (node (lf 121508719730843) (lf 1144021519816441908) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570860077) (lf 76974940848136) (lf 68723570860077) (lf 68723570860077)) (lf 70925010329693) (lf 141303956250849))) (node (node (node (lf 172037) (lf 3350935) (lf 172037) (lf 172037)) (node (lf 6778429481) (lf 94568603549726) (lf 6778429481) (lf 6778429481)) (node (lf 9445602264933595545776) (lf 8117414147233648443406) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1135037413930598572)) (node (node (lf 1812111379) (lf 3457393) (lf 1812111379) (lf 1812111379)) (node (lf 1062952877965025420) (lf 123159664394326) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1966280) (lf 8707854079378573721626) (lf 1966280) (lf 1966280)) (lf 16712114357)) (node (node (lf 828746454143238280) (lf 878288799225069596) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 134153036538004) (lf 9150539909450900865052) (lf 134153036538004) (lf 134153036538004)) (node (lf 1810525) (lf 8707854102468317904964) (lf 1810525) (lf 1810525)) (lf 2089087)) (node (node (lf 8117414157133615890572) (lf 1144021520621748288) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 139100906021045) (lf 108860778528776) (lf 139100906021045) (lf 139100906021045)) (lf 17248821409) (lf 3178761))) (node (node (node (lf 10134560903) (lf 3408201) (lf 10134560903) (lf 10134560903)) (node (lf 11745419399) (lf 136350717116456) (lf 11745419399) (lf 11745419399)) (node (lf 11953940559313576148996) (lf 87970862596116) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 131407411994799)) (node (node (lf 83418980840616371656237074) (lf 3219847) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 11745419407) (lf 139654889193596) (lf 11745419407) (lf 11745419407)) (node (lf 12544308438262509879364) (lf 122056528871456) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 17181909176)) (node (node (lf 981886983818403986) (lf 1080971123556745246) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4362543145) (lf 9372062967922403770396) (lf 4362543145) (lf 4362543145)) (node (lf 121510733455517) (lf 129757136912476) (lf 121510733455517) (lf 121510733455517)) (lf 70927023841401)) (node (node (lf 105014166282383) (lf 1144030866671910996) (lf 105014166282383) (lf 105014166282383)) (node (lf 1564735) (lf 5903624713299868942348) (lf 1564735) (lf 1564735)) (lf 134156258156770) (lf 3326223))) (node (node (node (lf 110512261243017) (lf 3178845) (lf 110512261243017) (lf 110512261243017)) (node (lf 11745468579) (lf 105564793733166) (lf 11745468579) (lf 11745468579)) (node (lf 1035945575462789314) (lf 140747421515796) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 16175194349)) (node (node (lf 7822230220957885309060) (lf 11274838056) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 62126769446953) (lf 9150296715071022415900) (lf 62126769446953) (lf 62126769446953)) (node (lf 9003002017000365523092) (lf 120958090969136) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2072701)) (node (node (lf 51129505521677) (lf 1008913530458210348) (lf 51129505521677) (lf 51129505521677)) (node (lf 1531963) (lf 9371954890327439704108) (lf 1531963) (lf 1531963)) (node (lf 105785658228184424664186910) (lf 129757271130206) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 70926621089857)) (node (node (lf 53328528793625) (lf 1135032463510175844) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819325087) (lf 87970325725196) (lf 12819325087) (lf 12819325087)) (lf 7449976939) (lf 3359007))))) (node (node (node (node (node (lf 548869) (lf 3277089) (lf 548869) (lf 548869)) (node (lf 10625612834976808796184) (lf 1135039060579942512) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1581121) (lf 96766418878476) (lf 1581121) (lf 1581121)) (lf 15906726115)) (node (node (lf 900812294652502150) (lf 3342685) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 15772115119) (lf 139649654702126) (lf 15772115119) (lf 15772115119)) (node (lf 40136939708425) (lf 6936696432321592819738) (lf 40136939708425) (lf 40136939708425)) (lf 17248952557)) (node (node (lf 10268893331) (lf 13087752250) (lf 10268893331) (lf 10268893331)) (node (lf 11216124835161333678120) (lf 6420241642551826022428) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1540282755446259734) (lf 140749300564016) (lf 1540282755446259734) (lf 1540282755446259734)) (lf 68726792364093)) (node (node (lf 51131384569869) (lf 1008913530592428078) (lf 51131384569869) (lf 51131384569869)) (node (lf 105016045559963) (lf 9150539925943575281722) (lf 105016045559963) (lf 105016045559963)) (lf 123710025195679) (lf 141304359002305))) (node (node (node (lf 1597587) (lf 3424567) (lf 1597587) (lf 1597587)) (node (lf 1008911880453079196) (lf 95667980976156) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 141300197744801) (lf 8707854071681992327180) (lf 141300197744801) (lf 141300197744801)) (lf 13429788193594314407980)) (node (node (lf 9961448981879698046982) (lf 3178861) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 59927477723149) (lf 139650862661696) (lf 59927477723149) (lf 59927477723149)) (node (lf 1925339) (lf 108861986488346) (lf 1925339) (lf 1925339)) (lf 8389599349)) (node (node (lf 10330428900450345598984) (lf 878300893584719896) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1482805) (lf 8412553052910864777244) (lf 1482805) (lf 1482805)) (node (lf 104576584825608357357961242) (lf 140750105870396) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 141304224522429)) (node (node (lf 121506840682637) (lf 1116999922454822970) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723839311901) (lf 8117261021547782684680) (lf 68723839311901) (lf 68723839311901)) (lf 1585337444088922144) (lf 9482770506747171700928))) (node (node (node (lf 13221568645) (lf 3547567) (lf 13221568645) (lf 13221568645)) (node (lf 10773348927599370633220) (lf 125354929586206) (lf 10773348927599370633220) (lf 10773348927599370633220)) (node (lf 565315) (lf 129751902421006) (lf 565315) (lf 565315)) (lf 69826572574767)) (node (node (lf 10403094675) (lf 3506547) (lf 10403094675) (lf 10403094675)) (node (lf 61026049777679) (lf 138553498501216) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430150867) (lf 96767761055776) (lf 14430150867) (lf 14430150867)) (lf 16443547829)) (node (node (lf 85232590831888008332066826) (lf 954870333855924252) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1515687) (lf 9150593952646429409308) (lf 1515687) (lf 1515687)) (node (lf 68725987057693) (lf 120959567364166) (lf 68725987057693) (lf 68725987057693)) (lf 141304358985967)) (node (node (lf 52229017165839) (lf 1035937878545055816) (lf 52229017165839) (lf 52229017165839)) (node (lf 139101174472885) (lf 122054918258696) (lf 139101174472885) (lf 139101174472885)) (lf 15772459235) (lf 3178765))) (node (node (node (lf 13355835527) (lf 3260747) (lf 13355835527) (lf 13355835527)) (node (lf 26940786663433) (lf 109962706092076) (lf 26940786663433) (lf 26940786663433)) (node (lf 1026930679425286276) (lf 103364025614356) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1144046262788374702)) (node (node (lf 86321931657349) (lf 3539325) (lf 86321931657349) (lf 86321931657349)) (node (lf 131404458745999) (lf 6346436649659320827928) (lf 131404458745999) (lf 131404458745999)) (node (lf 121510330785989) (lf 120957017227296) (lf 121510330785989) (lf 121510330785989)) (lf 8389615675)) (node (node (lf 33537319477275) (lf 878300894658461736) (lf 33537319477275) (lf 33537319477275)) (node (lf 8120639513) (lf 8412471989217083588638) (lf 8120639513) (lf 8120639513)) (node (lf 1135030266232520916) (lf 130856782774366) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 70927023808609)) (node (node (lf 122606218043535) (lf 1117010368419266646) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228341807) (lf 9445399575458545303564) (lf 4228341807) (lf 4228341807)) (lf 1892455) (lf 3326229)))) (node (node (node (node (lf 155659) (lf 3309861) (lf 155659) (lf 155659)) (node (lf 10625756967207516209176) (lf 1144052856904466556) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 70922862469153) (lf 8117414146134136815628) (lf 70922862469153) (lf 70922862469153)) (lf 16846282987)) (node (node (lf 221195) (lf 3318163) (lf 221195) (lf 221195)) (node (lf 128655344107682) (lf 123157785346106) (lf 128655344107682) (lf 128655344107682)) (node (lf 13490512069) (lf 8707583863400931000346) (lf 13490512069) (lf 13490512069)) (lf 1153054011731837104)) (node (node (lf 10671546515) (lf 14362894422) (lf 10671546515) (lf 10671546515)) (node (lf 132503030849705) (lf 8264916049926136627228) (lf 132503030849705) (lf 132503030849705)) (node (lf 122060220809414) (lf 129754184122416) (lf 122060220809414) (lf 122060220809414)) (lf 114852565098911132447113276)) (node (node (lf 103914654638235) (lf 1135014320159031342) (lf 103914654638235) (lf 103914654638235)) (node (lf 12819325083) (lf 8412724220483030745172) (lf 12819325083) (lf 12819325083)) (lf 122610245099679) (lf 141304358772929))) (node (node (node (lf 872488965) (lf 3359035) (lf 872488965) (lf 872488965)) (node (lf 811043) (lf 123155772080156) (lf 811043) (lf 811043)) (node (lf 141300197728433) (lf 130851279847436) (lf 141300197728433) (lf 141300197728433)) (lf 139104127639781)) (node (node (lf 96217938911367) (lf 3309933) (lf 96217938911367) (lf 96217938911367)) (node (lf 12684992653) (lf 138551887888456) (lf 12684992653) (lf 12684992653)) (node (lf 5302181903) (lf 122056126218266) (lf 5302181903) (lf 5302181903)) (lf 8389566565)) (node (node (lf 88520954912905) (lf 954870333587488792) (lf 88520954912905) (lf 88520954912905)) (node (lf 11363716799950966136852) (lf 9371783744745506291740) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14832853147) (lf 120959433146436) (lf 14832853147) (lf 14832853147)) (lf 139104127525053)) (node (node (lf 121508719730837) (lf 963877535526600768) (lf 121508719730837) (lf 121508719730837)) (node (lf 95507501207548606221221916) (lf 96766150443016) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 123710025212065) (lf 3162371))) (node (node (node (lf 1105927) (lf 3260741) (lf 1105927) (lf 1105927)) (node (lf 6912598055) (lf 94569274638376) (lf 6912598055) (lf 6912598055)) (node (lf 1614019) (lf 7231817312605183361044) (lf 1614019) (lf 1614019)) (lf 110620845065368920025317422)) (node (node (lf 1220629) (lf 3408249) (lf 1220629) (lf 1220629)) (node (lf 11879702671) (lf 138553901154406) (lf 11879702671) (lf 11879702671)) (node (lf 14430134419) (lf 103364830920736) (lf 14430134419) (lf 14430134419)) (lf 1693423836756607032)) (node (node (lf 102815008792731) (lf 1116999920441557020) (lf 102815008792731) (lf 102815008792731)) (node (lf 1368215) (lf 9150611967044938924060) (lf 1368215) (lf 1368215)) (node (lf 12839492374438441861148) (lf 130855172161606) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 140203773386943)) (node (node (lf 86441664369572614550765582) (lf 1144024269602144328) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 139100905971869) (lf 140746616209416) (lf 139100905971869) (lf 139100905971869)) (lf 1876069) (lf 3293453))) (node (node (node (lf 40134926082057) (lf 3424597) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318121824393) (lf 125355869110316) (lf 97318121824393) (lf 97318121824393)) (node (lf 56630687899719) (lf 108861583835156) (lf 56630687899719) (lf 56630687899719)) (lf 62129856946225)) (node (node (lf 117110136316053) (lf 3441023) (lf 117110136316053) (lf 117110136316053)) (node (lf 62125695688749) (lf 7822284261949826400280) (lf 62125695688749) (lf 62125695688749)) (node (lf 121510330671253) (lf 7231970450385677025328) (lf 121510330671253) (lf 121510330671253)) (lf 16980599003)) (node (node (lf 51129237069845) (lf 1008913530189774888) (lf 51129237069845) (lf 51129237069845)) (node (lf 16711622837) (lf 8412580081105698816040) (lf 16711622837) (lf 16711622837)) (node (lf 1135030266232471708) (lf 2097280) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 70926889590897)) (node (node (lf 8191210140627843104918) (lf 1080987068958376032) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523341871) (lf 8117261023746805940236) (lf 8523341871) (lf 8523341871)) (lf 131407143526599) (lf 3522841)))) (node (node (node (node (lf 1106053) (lf 3211569) (lf 1106053) (lf 1106053)) (node (lf 123705863954585) (lf 94568200896536) (lf 123705863954585) (lf 123705863954585)) (node (lf 96718788228421268288176160) (lf 108861046964236) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 1941613)) (node (node (lf 1206988891270258698) (lf 3490145) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 3288702989) (lf 139650460008506) (lf 3288702989) (lf 3288702989)) (node (lf 110514207752328) (lf 7231970438291049119770) (lf 110514207752328) (lf 110514207752328)) (lf 2056437)) (node (node (lf 14429642887) (lf 15436636262) (lf 14429642887) (lf 14429642887)) (node (lf 132504104607917) (lf 9297933718055750565916) (lf 132504104607917) (lf 132504104607917)) (node (lf 999917328870719638) (lf 107764756545596) (lf 999917328870719638) (lf 999917328870719638)) (lf 139105067180253)) (node (node (lf 121506572230805) (lf 1026927929504596020) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738222026805) (lf 9372063014101892137072) (lf 35738222026805) (lf 35738222026805)) (lf 1144037465621446814) (lf 141304224686305))) (node (node (node (lf 1409392645) (lf 3522875) (lf 1409392645) (lf 1409392645)) (node (lf 6778429475) (lf 138548935098396) (lf 6778429475) (lf 6778429475)) (node (lf 141300197695649) (lf 8117261024846317568014) (lf 141300197695649) (lf 141300197695649)) (lf 1135039063399416036)) (node (node (lf 11678236815) (lf 3309935) (lf 11678236815) (lf 11678236815)) (node (lf 130304812916909) (lf 136353669906516) (lf 130304812916909) (lf 130304812916909)) (node (lf 16175079625) (lf 140747824168986) (lf 16175079625) (lf 16175079625)) (lf 16980582645)) (node (node (lf 6789122479188201341064) (lf 1080971123154092056) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 134153036562613) (lf 9298059818845317169180) (lf 134153036562613) (lf 134153036562613)) (node (lf 14698569883) (lf 130855037943876) (lf 14698569883) (lf 14698569883)) (lf 9445872513899808129212)) (node (node (lf 8117414157133615939732) (lf 1080971125838446656) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115557187765) (lf 103363220307976) (lf 106115557187765) (lf 106115557187765)) (lf 17248821469) (lf 3514795))) (node (node (node (lf 2617368583) (lf 3211591) (lf 2617368583) (lf 2617368583)) (node (lf 15503532199) (lf 116559507521576) (lf 15503532199) (lf 15503532199)) (node (lf 1613893) (lf 9445426601454356086804) (lf 1613893) (lf 1613893)) (lf 140203907735783)) (node (node (lf 46732801187861) (lf 3506553) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015240155279) (lf 139654083887216) (lf 105015240155279) (lf 105015240155279)) (node (lf 51132995510293) (lf 8707745996286051516448) (lf 51132995510293) (lf 51132995510293)) (lf 140754200461496)) (node (node (lf 837756402579759250) (lf 954870333990141982) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3825639465) (lf 9298239962830412316700) (lf 3825639465) (lf 3825639465)) (node (lf 139103322218715) (lf 8781713137456840015942) (lf 139103322218715) (lf 139103322218715)) (lf 1153061708313116862)) (node (node (lf 122606352326811) (lf 1080980471888609364) (lf 122606352326811) (lf 122606352326811)) (node (lf 9298023808194401697948) (lf 130851011411976) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 130307497681093) (lf 3244303))) (node (node (node (lf 79791760605869319544422404) (lf 3490135) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 96768366002312) (lf 139649520484396) (lf 96768366002312) (lf 96768366002312)) (node (lf 98531217821735768159698950) (lf 1212436) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 13577380161132323242032)) (node (node (lf 7822230220957885309074) (lf 10469531676) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35737416605737) (lf 7895918118056491204636) (lf 35737416605737) (lf 35737416605737)) (node (lf 990909030104334484) (lf 107763951239216) (lf 990909030104334484) (lf 990909030104334484)) (lf 17114816699)) (node (node (lf 18143888187405) (lf 1135014319756378152) (lf 18143888187405) (lf 18143888187405)) (node (lf 12416524441) (lf 9298113870836938735660) (lf 12416524441) (lf 12416524441)) (node (lf 69825498701855) (lf 8781650099156684619868) (lf 69825498701855) (lf 69825498701855)) (lf 70926889525313)) (node (node (lf 1318945) (lf 1035953271707844708) (lf 1318945) (lf 1318945)) (node (lf 12953575583) (lf 6936696424625011425292) (lf 12953575583) (lf 12953575583)) (lf 127008761233574) (lf 3277083)))) (node (node (node (node (lf 1204359) (lf 3391797) (lf 1204359) (lf 1204359)) (node (lf 123708011454621) (lf 138548666662936) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691421857) (lf 129751768203276) (lf 106115691421857) (lf 106115691421857)) (lf 68727060930605)) (node (node (lf 11543879812) (lf 3408231) (lf 11543879812) (lf 11543879812)) (node (lf 59926672416781) (lf 125357211287616) (lf 59926672416781) (lf 59926672416781)) (node (lf 876635) (lf 107762474844186) (lf 876635) (lf 876635)) (lf 2056403)) (node (node (lf 18143619751945) (lf 16913031292) (lf 18143619751945) (lf 18143619751945)) (node (lf 1080961229026328744) (lf 7084360458003596869660) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 8255152219) (lf 122058407919676) (lf 8255152219) (lf 8255152219)) (lf 141304224719069)) (node (node (lf 88521223348365) (lf 878307492936286266) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723570860061) (lf 81372987424776) (lf 68723570860061) (lf 68723570860061)) (lf 53332690051105) (lf 141303956250817))) (node (node (node (lf 4630683653) (lf 3375425) (lf 4630683653) (lf 4630683653)) (node (lf 6778429485) (lf 105563719991326) (lf 6778429485) (lf 6778429485)) (node (lf 9445602264933595545760) (lf 103363622961166) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1135039063399366828)) (node (node (lf 5570207763) (lf 3482023) (lf 5570207763) (lf 5570207763)) (node (lf 1433647) (lf 138552827412566) (lf 1433647) (lf 1433647)) (node (lf 1966304) (lf 8781641055673546145818) (lf 1966304) (lf 1966304)) (lf 16980549861)) (node (node (lf 828750302635278472) (lf 774704902311346204) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 516153) (lf 9298113862040845713436) (lf 516153) (lf 516153)) (node (lf 53332555817045) (lf 122058944790596) (lf 53332555817045) (lf 53332555817045)) (lf 70927023726687)) (node (node (lf 1302559) (lf 954873085252239432) (lf 1302559) (lf 1302559)) (node (lf 103916399599773) (lf 8117459179931387346952) (lf 103916399599773) (lf 103916399599773)) (lf 1153045214564941984) (lf 3211529))) (node (node (node (lf 11208302727) (lf 3457353) (lf 11208302727) (lf 11208302727)) (node (lf 15503581351) (lf 138549740404776) (lf 15503581351) (lf 15503581351)) (node (lf 11953940565910645915652) (lf 8707583860102396117012) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 140203773485231)) (node (node (lf 83418980840616371454885892) (lf 3375485) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16040452263) (lf 6346382606463792283672) (lf 16040452263) (lf 16040452263)) (node (lf 12544200348022960848916) (lf 1310752) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 2056315)) (node (node (lf 981886983952621714) (lf 1116999920575774750) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4362543129) (lf 9372080982320913285148) (lf 4362543129) (lf 4362543129)) (node (lf 139103322218709) (lf 130856648556636) (lf 139103322218709) (lf 139103322218709)) (lf 70927023841393)) (node (node (lf 122606352326799) (lf 1008923977362178134) (lf 122606352326799) (lf 122606352326799)) (node (lf 4362592315) (lf 6936642381429482881036) (lf 4362592315) (lf 4362592315)) (lf 129757741859012) (lf 3178773))) (node (node (node (lf 756688309476966532) (lf 3195229) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 12550791341) (lf 123156980039726) (lf 12550791341) (lf 12550791341)) (node (lf 963880284776317062) (lf 120956211920916) (lf 963880284776317062) (lf 963880284776317062)) (lf 132507192107185)) (node (node (lf 1237015) (lf 13087604776) (lf 1237015) (lf 1237015)) (node (lf 11215908654132681343016) (lf 9297870667660967264284) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1098999269653250196) (lf 122057602613296) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 70926889492573)) (node (node (lf 51131384602653) (lf 1026927928967725100) (lf 51131384602653) (lf 51131384602653)) (node (lf 1414197357364871227) (lf 9298185928430976794668) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 105785658228184424664121374) (lf 130856782774366) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70926620958785)) (node (node (lf 53330676293663) (lf 1144039662764933220) (lf 53330676293663) (lf 53330676293663)) (node (lf 17114325179) (lf 6936768482219049484300) (lf 17114325179) (lf 17114325179)) (lf 8255283307) (lf 3440927))))) (node (node (node (node (node (lf 155655) (lf 3293473) (lf 155655) (lf 155655)) (node (lf 10625756950164884652056) (lf 1144046259834699888) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 35738221944865) (lf 8707655913298387664908) (lf 35738221944865) (lf 35738221944865)) (lf 16846266603)) (node (node (lf 900812294652502148) (lf 3162463) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 102266259734690) (lf 116560312827956) (lf 102266259734690) (lf 102266259734690)) (node (lf 1477220814650114056) (lf 87971265249306) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 141303419347121)) (node (node (lf 10671562903) (lf 13087801408) (lf 10671562903) (lf 10671562903)) (node (lf 11216124835161333661736) (lf 6862963500321660567580) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 122609976631495) (lf 120958090969136) (lf 122609976631495) (lf 122609976631495)) (lf 114852675792889672658419804)) (node (node (lf 85837127663781805736280084) (lf 1026927929101942830) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685107355) (lf 9150666030031676768320) (lf 12685107355) (lf 12685107355)) (lf 140202833862871) (lf 141304358969585))) (node (node (node (lf 1597603) (lf 3473719) (lf 1597603) (lf 1597603)) (node (lf 1008911880453079192) (lf 102265050841116) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115557171377) (lf 9445723834631716569100) (lf 106115557171377) (lf 106115557171377)) (lf 13429788191944845590572)) (node (node (lf 9961593097067773902854) (lf 3195245) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12685025453) (lf 117661166649416) (lf 12685025453) (lf 12685025453)) (node (lf 15705260226) (lf 108861986488346) (lf 15705260226) (lf 15705260226)) (lf 8121131109)) (node (node (lf 88520954929301) (lf 878304192119652376) (lf 88520954929301) (lf 88520954929301)) (node (lf 64325255864341) (lf 8855274910680699322396) (lf 64325255864341) (lf 64325255864341)) (node (lf 14967087323) (lf 120958896275516) (lf 14967087323) (lf 14967087323)) (lf 139104664527069)) (node (node (lf 121508719763613) (lf 1144021520219095098) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570810925) (lf 8707556831907562078216) (lf 68723570810925) (lf 68723570810925)) (lf 1585337444088905760) (lf 9482770506747171569856))) (node (node (node (lf 10000375941) (lf 3178821) (lf 10000375941) (lf 10000375941)) (node (lf 1368103) (lf 136350046027806) (lf 1368103) (lf 1368103)) (node (lf 581699) (lf 129751902421006) (lf 581699) (lf 581699)) (lf 61030076833839)) (node (node (lf 14161191059) (lf 3539315) (lf 14161191059) (lf 14161191059)) (node (lf 61027123585039) (lf 139653010145376) (lf 61027123585039) (lf 61027123585039)) (node (lf 14698586323) (lf 8707655924293503942688) (lf 14698586323) (lf 14698586323)) (lf 16443416757)) (node (node (lf 85232590957989897477251082) (lf 963877533110681628) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1515671) (lf 9298167905236374257692) (lf 1515671) (lf 1515671)) (node (lf 68725718556701) (lf 122059079008326) (lf 68725718556701) (lf 68725718556701)) (lf 141304358985951)) (node (node (lf 52228882915351) (lf 1080973874818842696) (lf 52228882915351) (lf 52228882915351)) (node (lf 106115557073053) (lf 1114120) (lf 106115557073053) (lf 106115557073053)) (lf 15369789603) (lf 3195149))) (node (node (node (lf 13355901063) (lf 3293515) (lf 13355901063) (lf 13355901063)) (node (lf 3825606697) (lf 116559775957036) (lf 3825606697) (lf 3825606697)) (node (lf 8412670170696942895236) (lf 107762072190996) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1144045712696983726)) (node (node (lf 99516339658901) (lf 3359103) (lf 99516339658901) (lf 99516339658901)) (node (lf 8781505959783715618958) (lf 7822176175558769311768) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510330785941) (lf 8707854082677108604960) (lf 121510330785941) (lf 121510330785941)) (lf 8523833403)) (node (node (lf 51129505521691) (lf 878307491728326696) (lf 51129505521691) (lf 51129505521691)) (node (lf 12953526453) (lf 8855193846986918133790) (lf 12953526453) (lf 12953526453)) (node (lf 1008927827197329564) (lf 140752387571806) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 70927023808577)) (node (node (lf 122608365592719) (lf 1144031966183538774) (lf 122608365592719) (lf 122608365592719)) (node (lf 4228341791) (lf 5903651734897633214476) (lf 4228341791) (lf 4228341791)) (lf 61029808365639) (lf 3375385)))) (node (node (node (node (lf 286739) (lf 3375401) (lf 286739) (lf 286739)) (node (lf 106113677910173) (lf 85772107743256) (lf 106113677910173) (lf 106113677910173)) (node (lf 96716463925156082222497824) (lf 103363488743436) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 1958123)) (node (node (lf 1155085) (lf 3342687) (lf 1155085) (lf 1155085)) (node (lf 128655344124066) (lf 125356808634426) (lf 128655344124066) (lf 128655344124066)) (node (lf 110514274869385) (lf 96767358402586) (lf 110514274869385) (lf 110514274869385)) (lf 958547)) (node (node (lf 14429642899) (lf 15033172035) (lf 14429642899) (lf 14429642899)) (node (lf 132504104607919) (lf 8412490002516081475612) (lf 132504104607919) (lf 132504104607919)) (node (lf 122060220809366) (lf 9445795912016963928112) (lf 122060220809366) (lf 122060220809366)) (lf 141304224768237)) (node (node (lf 121506840682651) (lf 900827139937992756) (lf 121506840682651) (lf 121506840682651)) (node (lf 16845856923) (lf 9298185950421209350228) (lf 16845856923) (lf 16845856923)) (lf 1144037465621479638) (lf 141304224751857))) (node (node (node (lf 1409359877) (lf 3391803) (lf 1409359877) (lf 1409359877)) (node (lf 1368227) (lf 125354795368476) (lf 1368227) (lf 1368227)) (node (lf 141300197728417) (lf 140746884644876) (lf 141300197728417) (lf 141300197728417)) (lf 139104396091621)) (node (node (lf 95668115988614) (lf 3342701) (lf 95668115988614) (lf 95668115988614)) (node (lf 15906349229) (lf 139651399532616) (lf 15906349229) (lf 15906349229)) (node (lf 7449862223) (lf 1261594) (lf 7449862223) (lf 7449862223)) (lf 8389566549)) (node (node (lf 101715631349909) (lf 963877532842246168) (lf 101715631349909) (lf 101715631349909)) (node (lf 103916265447573) (lf 7822284264148849655836) (lf 103916265447573) (lf 103916265447573)) (node (lf 14967070931) (lf 122058944790596) (lf 14967070931) (lf 14967070931)) (lf 9445872513900345131228)) (node (node (lf 121508719730829) (lf 1008913531800387648) (lf 121508719730829) (lf 121508719730829)) (node (lf 95509714830349899919622172) (lf 96766150443016) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 17248821471) (lf 3195139))) (node (node (node (lf 1006706695) (lf 3293509) (lf 1006706695) (lf 1006706695)) (node (lf 11342766243) (lf 98967321215016) (lf 11342766243) (lf 11342766243)) (node (lf 1630403) (lf 84672327663636) (lf 1630403) (lf 1630403)) (lf 110621361578709332567638062)) (node (node (lf 29139004497941) (lf 3424633) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040468655) (lf 139653412798566) (lf 16040468655) (lf 16040468655)) (node (lf 8043744303020015894674) (lf 107762877497376) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1693423836756607032)) (node (node (lf 120407194837147) (lf 1135014318951071772) (lf 120407194837147) (lf 120407194837147)) (node (lf 104465954029718) (lf 9298185919634883772444) (lf 104465954029718) (lf 104465954029718)) (node (lf 12839492372788973043740) (lf 140750776959046) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 1153061709118554334)) (node (node (lf 88521357615255) (lf 963886881576763476) (lf 88521357615255) (lf 88521357615255)) (node (lf 139100905906333) (lf 120955406614536) (lf 139100905906333) (lf 139100905906333)) (lf 59930162520133) (lf 3326221))) (node (node (node (lf 9740061028098481635332) (lf 3359063) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 101716705222793) (lf 131952938975276) (lf 101716705222793) (lf 101716705222793)) (node (lf 56629748359175) (lf 108861583835156) (lf 56629748359175) (lf 56629748359175)) (lf 70926084202545)) (node (node (lf 117110136348821) (lf 3473791) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737416622121) (lf 6198817663272125448220) (lf 35737416622121) (lf 35737416622121)) (node (lf 134705007206549) (lf 103365904662576) (lf 134705007206549) (lf 134705007206549)) (lf 16980598971)) (node (node (lf 33537051025421) (lf 1026927928699289640) (lf 33537051025421) (lf 33537051025421)) (node (lf 12953526441) (lf 9298023796645367906344) (lf 12953526441) (lf 12953526441)) (node (lf 1826911) (lf 130857722298476) (lf 1826911) (lf 1826911)) (lf 70926889590881)) (node (node (lf 8191210140627843104910) (lf 1117015865977405536) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8523341855) (lf 8191048000041778364428) (lf 8523341855) (lf 8523341855)) (lf 131407143297191) (lf 3162395)))) (node (node (node (node (lf 1204357) (lf 3309873) (lf 1204357) (lf 1204357)) (node (lf 123708011454623) (lf 98966247473176) (lf 123708011454623) (lf 123708011454623)) (node (lf 96718788228421268019740704) (lf 120955675049996) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 68726792478821)) (node (node (lf 9887652997285959254020) (lf 3514795) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 7315267629) (lf 109964048269376) (lf 7315267629) (lf 7315267629)) (node (lf 745551) (lf 103364428267546) (lf 745551) (lf 745551)) (lf 2007267)) (node (node (lf 7895918115861830975622) (lf 16107724912) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132504104607913) (lf 9371720694350722990108) (lf 132504104607913) (lf 132504104607913)) (node (lf 1794139) (lf 108864268189756) (lf 1794139) (lf 1794139)) (lf 139105067180221)) (node (node (lf 103914386186381) (lf 1080971125033140276) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738222026781) (lf 9372081028500401651824) (lf 35738222026781) (lf 35738222026781)) (lf 1144036915530088606) (lf 141304224686273))) (node (node (node (lf 106501) (lf 3309885) (lf 106501) (lf 106501)) (node (lf 3557138473) (lf 139648446742556) (lf 3557138473) (lf 3557138473)) (node (lf 141300197630113) (lf 87970459942926) (lf 141300197630113) (lf 141300197630113)) (lf 1080994218402152620)) (node (node (lf 95668115988614) (lf 3342703) (lf 95668115988614) (lf 95668115988614)) (node (lf 130304007577741) (lf 138552693194836) (lf 130304007577741) (lf 130304007577741)) (node (lf 16107962568) (lf 8191345245313766752282) (lf 16107962568) (lf 16107962568)) (lf 16712114405)) (node (node (lf 720660063086346376) (lf 1116999920173121560) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1098981675520925844) (lf 8412670146501176623132) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 16846119067) (lf 140750642741316) (lf 16846119067) (lf 16846119067)) (lf 9335178535360133824700)) (node (node (lf 8117414157133615939724) (lf 1116999922857476160) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557187757) (lf 107761266884616) (lf 106115557187757) (lf 106115557187757)) (lf 15101304993) (lf 3547567))) (node (node (node (lf 4764852231) (lf 3227975) (lf 4764852231) (lf 4764852231)) (node (lf 11745419427) (lf 123156577386536) (lf 11745419427) (lf 11745419427)) (node (lf 55531042054213) (lf 87970862596116) (lf 55531042054213) (lf 55531042054213)) (lf 132507192058031)) (node (node (lf 83417800140907063963435012) (lf 3539321) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 131404458762415) (lf 138555109113976) (lf 131404458762415) (lf 131404458762415)) (node (lf 64327672045589) (lf 108862389141536) (lf 64327672045589) (lf 64327672045589)) (lf 140754200461496)) (node (node (lf 981871590655615122) (lf 963877533244899358) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3825639449) (lf 9372026939125384740892) (lf 3825639449) (lf 3825639449)) (node (lf 123709890977949) (lf 122060555403356) (lf 123709890977949) (lf 123709890977949)) (lf 1148555359906676926)) (node (node (lf 88521357582479) (lf 1117009268907638868) (lf 88521357582479) (lf 88521357582479)) (node (lf 9298023808194401632412) (lf 78074720927756) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 134706081079493) (lf 3260687))) (node (node (node (lf 110511187370119) (lf 3539287) (lf 110511187370119) (lf 110511187370119)) (node (lf 101166412513416) (lf 98967723868206) (lf 101166412513416) (lf 101166412513416)) (node (lf 127008023060679) (lf 129752305074196) (lf 127008023060679) (lf 127008023060679)) (lf 1657395039200722992)) (node (node (lf 7822230218758660702340) (lf 13087506460) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 62125695672361) (lf 8264852999531353325596) (lf 62125695672361) (lf 62125695672361)) (node (lf 1098999269653364884) (lf 108863462883376) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16846119099)) (node (node (lf 51129505521685) (lf 878300894926897196) (lf 51129505521685) (lf 51129505521685)) (node (lf 16711622825) (lf 8412724198492798189612) (lf 16711622825) (lf 16711622825)) (node (lf 69825364418591) (lf 129757136912476) (lf 69825364418591) (lf 69825364418591)) (lf 70926889394241)) (node (node (lf 35736342749213) (lf 1080989267981631588) (lf 35736342749213) (lf 35736342749213)) (node (lf 17114341567) (lf 87970325725196) (lf 17114341567) (lf 17114341567)) (lf 1071983720075411622) (lf 3326235)))) (node (node (node (node (lf 1335431) (lf 3506485) (lf 1335431) (lf 1335431)) (node (lf 123708011454617) (lf 86871887822876) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197744829) (lf 140746884644876) (lf 141300197744829) (lf 141300197744829)) (lf 68726792429613)) (node (node (lf 11544002701) (lf 3424615) (lf 11544002701) (lf 11544002701)) (node (lf 4094009357) (lf 131954281152576) (lf 4094009357) (lf 4094009357)) (node (lf 12175328519692063621130) (lf 8117450182627737239578) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 1859795)) (node (node (lf 31338296188949) (lf 17047249022) (lf 31338296188949) (lf 31338296188949)) (node (lf 1080969475564880044) (lf 7379535384781250838556) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 6241869851) (lf 1540156) (lf 6241869851) (lf 6241869851)) (lf 141304224719037)) (node (node (lf 103914654638229) (lf 900827140340645946) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738221977645) (lf 81372987424776) (lf 35738221977645) (lf 35738221977645)) (lf 70925010329633) (lf 141303956119745))) (node (node (node (lf 565253) (lf 3408193) (lf 565253) (lf 565253)) (node (lf 10773132750418941853700) (lf 116558836432926) (lf 10773132750418941853700) (lf 10773132750418941853700)) (node (lf 9445602264933595480224) (lf 107761669537806) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1957999)) (node (node (lf 1812127763) (lf 3359091) (lf 1812127763) (lf 1812127763)) (node (lf 26941189316623) (lf 139652339056726) (lf 26941189316623) (lf 26941189316623)) (node (lf 16107962568) (lf 122056126218266) (lf 16107962568) (lf 16107962568)) (lf 16980549845)) (node (node (lf 828750302635262088) (lf 878296495806578716) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 516135) (lf 8265105201110486532124) (lf 516135) (lf 516135)) (node (lf 68725718605909) (lf 129755526299716) (lf 68725718605909) (lf 68725718605909)) (lf 69827243663455)) (node (node (lf 18144022454287) (lf 963880284506996808) (lf 18144022454287) (lf 18144022454287)) (node (lf 139100906021021) (lf 108860778528776) (lf 139100906021021) (lf 139100906021021)) (lf 6913040483) (lf 3227913))) (node (node (node (lf 13355786375) (lf 3162443) (lf 13355786375) (lf 13355786375)) (node (lf 15503515783) (lf 139649252048936) (lf 15503515783) (lf 15503515783)) (node (lf 125908377215173) (lf 96766955749396) (lf 125908377215173) (lf 125908377215173)) (lf 140203773452463)) (node (node (lf 83418980840616371656237060) (lf 3391869) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 16040583343) (lf 7084252369413516525592) (lf 16040583343) (lf 16040583343)) (node (lf 12544308438262509879316) (lf 129753110380576) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 8523849851)) (node (node (lf 1286173) (lf 1144021518340046878) (lf 1286173) (lf 1286173)) (node (lf 8120705081) (lf 6346436652957855711262) (lf 8120705081) (lf 8120705081)) (node (lf 123709890928797) (lf 140752253354076) (lf 123709890928797) (lf 123709890928797)) (lf 70927023841377)) (node (node (lf 105014032031887) (lf 1026938375871692886) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362592303) (lf 81373255860236) (lf 4362592303) (lf 4362592303)) (lf 134155788370116) (lf 3195157))) (node (node (node (lf 900803497552822404) (lf 3244381) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 15772016813) (lf 131953073193006) (lf 15772016813) (lf 15772016813)) (node (lf 1035937878814244998) (lf 8707854076080038838292) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 17248952559)) (node (node (lf 2080579607) (lf 13087637548) (lf 2080579607) (lf 2080579607)) (node (lf 91882494649641645491191848) (lf 9371657643955939688476) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1761367) (lf 1441840) (lf 1761367) (lf 1761367)) (lf 70926889492541)) (node (node (lf 33537050976269) (lf 878307492130979886) (lf 33537050976269) (lf 33537050976269)) (node (lf 11585104751533025091610) (lf 9372062976718496792620) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 105785658228184424395685918) (lf 8781713150650979549278) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 70926084087873)) (node (node (lf 35736342732825) (lf 1117019164512288870) (lf 35736342732825) (lf 35736342732825)) (node (lf 12819226783) (lf 7231916387398939181068) (lf 12819226783) (lf 12819226783)) (lf 7449960547) (lf 3490079))))))
set_option maxRecDepth 524288 in
private def p27510 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a6c3b28aa09e4316842a64f1f880e0c0a78ec6130d413c6e14184a6913f234444f4f198c1e0a2a40cc83b10313c5e26286a0918323043494f15808e064406280f89dd30b843078ee89e271e8458847ff912e1ffa788c4e71e1f3be43504f0d820e3a2254bca9f096a2a5a755c1e11d551f7e46d87de9e1704641134f09869610e2783c483096d3c163e58f03900a0832780c36f04e53bfe2c78efd822614423f0c8c90fc13bee46788928fdf1fbc46c884690e723444394ef988a618442534ef78c263bd630886a09de7047424b82051de31fbc46c88009ddf0b8475d4e738a4e39ca776c4a70c17183430586a09dd7101c1044ee9851e007c05b4ee783aa3aa2772c5b709713b8e1bd828c9dc314cc0ac4edf84660a3a76ec67f1db71d243324ed98d6a1cda76bc4530d413b560c5809a9da70dc421c4ed18b361532730c3250489126e2dd8e76892f126c24b8e609d9f04b403f4ecd803e3ab2765c01702b53b2622684931d193b1e2d784bc9d8b016405947cf90761f3a761c209100b22cc4024ec18c1e3afe15d828a9d7b236c43e4ebb8c1e199275cc60f094d3ade35f87309d6b05f42a64eb3818a1ce2758c05901613abe1bd8ead8c1e0a3a755c0c51d5314cc0ab4ea7834a026a752c02d01253a8e24c8e969d43069c11442d985b202ca74fc02d00e53a761c381589d37058c74580bb1cb51fd645987f49d331a0433247138e261c7c3504e979d22024a74ac705054a06143128d9301293a4e4568882886b109421a834e9d23364c3124e8f85c202ca40bc88d102d395601c8e549d1b012c27684629d17022401a817501213a26040807f06ea04e2743c1d703b60d3a742c24b1b013a0e01a80971b26188a456c88d11593a0625285908ca7194c2534e7f821e143a716c3fd1c5939f636f875d0c8a1d0273dc0e71cf30dac19b4e778cfe12f23e8c7d111b21eea73ac347068607ca739c5ad0ad121a6434849e9c870fdc21d47bf91921efa473ce4311cd229e46d88a69ce30de436b4e6f87ee1e2c2204e6d82860dfa735c347068607a2734c8e911cd399e1bb86d49ccb148c0e481449cc70d2c2204e618176051272fce53012539763e9884991b6212272dc1451cb3365c3e24e559caa024272bc4c50a21395622c8e538f9e20ec428485790ae23243ea484390862114472482d91d220b2626c1711899394612a85f48fd31fa41964e4f86ee1b5a726c4010cc5392e1b783f7062e10ea6ffc6a91b1a1b44437ce4310dd1ff60e583411bfe1ff2724c18317d9391e374874e9c772334435c8e110d5048e71d81229c8b0f141b386c1066d390e47488ca902320441354e418c661cd271fc841119f23444674e3d8d7a1cca71dc7b511a9204640888bd11a507be1b3833683d707ac1a581ee9c7305b45f34e378f8e318e46d88029897312c0b88c629c6b1b0439947b78f6e210a719ccb91846058c67248a1917a2282718c6bb06da1b523f4c7e9024122fe3f381208f731ee445f86928fd320743f44e2f8b8617d240ec8e1103938b637a875290431ee44108340913723a444d4da982420d046d487e69b6336c46c648bb917a22ea624c17b189131663628338907b20f420747eb82e2058c62c47b58f6a1faa715c6f50d410f961f28e298dca0df2713c8e910dd389637487509c4706841144e2181b221343f1c8b30fc5387e26284f88e7314b40ab47358e721a5439a4e1d8216386e262850e9bf31adc6fc4e198d7a1cdc5cac69b0bb5178e35f87368bbb0d046d4883c88871a5434e84f6827f177434b85e2826f04fc1a38136887f110c1a1843e97270d0c1a48276970f2e1c5c987611729385e0d084ed0acd38560ea8e13818a055a708c1a51c1f012404d4e0d8f1a382e1fb87529c1304f409d819d833a10ce023809a884710cc211834e9c0f22a4425c8c9109538161a4843a9c07011c0d5809a8db70dcc36d4e01809211926ffc8d1104911fe227847e9bfb012404e44fd86ee1b6a27ac4f50d3213f26fdc6950d3a13ca13cc375021604f213ac275068a09e26fcc3770db137de1bc86da9beb0de436c4df38b6216526f8c5c30be537be35b86d29bdb00dc14a80931bd70c043e388db102937a616786628f67024c3e487b31096116a6f3c54d1bcb1f2c6f1c8b31101378622285d3007e116a6efc609094d377630184a69bb708cc3504dd9856218da6ebc68909793756427880d911a20326e9c52f0d410e161c281d302a9374633d86030c6d373e16180a89b9b14cc2534d91806e36440494dcb8e0a189a049c0890125372600c8dbc9b8f00fc134848500a201ca36bc6b50dad371600c8dc385620272054c08b0151370634484ba9b7f1a0c25d4dbd855202726ddc5cb04b217ca6dcc2cd016536de29f86269b6b020403f8db386ea09ca6d8c69310e236be47088c090a723644294dad8cda188a6d5c341103636a647488209b4f12146a74da5823a081a6d1c027003211926d0c0570151367e33d84ba81cb100c37480e49b3b1f146cdc8d90fa13666095834e9b2f23643f74d958fe2236c3e94d93915a22343e64d918482202e3e488c91015363e2a086af0e15225644b88949b1b130428040e58b161e0c3a940e181c203940144d8b87fa1bd41c8441787c207f420b465f8cbe362612e85f69b0f09542f94d858216143a6c1c353072a10426c0c5bf0bd1) (q (ReplayFast.packedGroup 6 0x714053503380ae12b40df81632063029c6ce8090a05f17ec3218622a05b1c9c277856aa057180c6e64fdf9fbe1a82814c36b0279409e0278070a04b40040485023823a01c242bc47310ae029a810c60f1b99407e2cd8548a03b0ac4050501b8562027a80cc2b7013d405e7298f72a02b1f8c3e55013852a024a11ac23501b940460e48896a01f3ffc6d0500d85920a22805c4b1039202aa804c0f10d8e03ca803c6ef1e5140160ee8eb0a007024c800ce5308b53ffe3e98ffd8f8e024a7fdc6071ff318143504ff781e203cc363833486771b1419d4ff5817605a44364ff38466177a7f8c473057a17943314e6189a2115c73080f49fdf0b841474fed8b9a116a7f5c44d094d3fa634f850e9fcf14dc1c7815a9fcb12c472d4fe3855618da7f0cf890fa201ba7e8c4b11fa13f7e06384ce81f711cc42b8da081eb03ec00b80f49fbb0a541348ea51e7e3a7a7edc60905560a2222fc5d50bae117c76c856b1fb318b42534fd78a6a1a8279ec6350e4e1c5476c8f3d0d413f5679f80909b8f0a546e38f3f1d493f4e0c084d511853f460e480a69f9f135406c4fcd91b201f27e5c7210c693f2626a84589f8f0adc6fe4fc58df618d27e1c7c5012d3f066ce80969f7f0ff437a8756904b22844124fbd816201841a74f8989663e2224fc7f5093d3eee2e686369b3314642a54133826636627dcc8511f6f1f3c0484fb58f8a02427d9c3f907213ec60a885350a6e376c146485590aa1f1c0484f999f323eaa7d7c05f00fd3eb63a4858e9f5702ec0b681448def1bdc7944fa9869e3e9e086811100513e966cd80a69f471fd43eb80a69f4302ec0a24f9f81a601ba7cec6fd0ce218a27cdc6170a9d3e663f78f729f2f0aa47a24f95857a02a27b6c4631dc71b0c2ed47f38076091406e85cd09a211a23d8c6fd0ce21892009c0bb0a3e022c3d882bd01521f4c3f880131eda08ac77147b185120a2c115837b0f621fcc0a44f0b880a3c2a7c9c5cd04813e461b583349f1f21ec2a54f8d855202627c5c2a91bf93e260278dce9f0f12943304f85910e22727c1c1891c253e06209882f107d3dfe16680b49efb147c0a34f7b89d21a82478c83511e13de60c08035012d3dde02584689eeb12742a648e9831223a22eec5dd08253dce26a845c825704ac46c4f6f9b2e147c7b781449ee3365c28f81491edf00444134f6d8a3e3d6605d81489eaf10847ac4ef3805a0242774c04b09da11a274dc523112d3a0e02780a69ccb0a7475247ad824e04bc1a74235846a1eb272dc04f015139560328e8e9b07210c38548e9818a03ca470c2c31b41237e0e4886d11b7001c053464f8bf60b0c32748d984da09bc1a748d180ca02c2464c04f0f8a366c05448c790f21c2a462c37b1dd1230e0448e549183023474d48bd82c23bca44cc0891d051ece01c87b2912f00d472d488d888a3d5a436c08d1cc91fae0b487ea88b3111422c445d888a117222dc44508b511d62238474829702340a54149811a05220a3c08d028d11ce2238472828b02340a240ab811602aa052c08b0149029e04580a688e3111c238484587ba360a048c089012102560448094812f022404b4835908a20d23f6c8450fd91ebe46887ae907723444364839907620e23fbc83b0fed1f9641d87e48fb720ec3ed485f91b6217a009c8db0025202646d88088a4b225c2924875912e21d23fcc8970ff1217645e885c910f2384460487991c2237a417c8e1105d1fee47487fa906f223441b47b191921ec2413c8d9104d1eb646c87ac90cf23644434693918e1a4a432c8c50d25218e46186928b8322642e0452590f2149224fc865093d2186431849e90bf218424f482990ce127a413c85f093d0d064148340904b209c1a047af904a0d02009c7af00251ec63d880128f5b1eb40094da1895a022c6d04f6b808a11927b4c79d0db539f61f68e7c9cff133473f4e4b8f16392a240c44f090111ee227847a899f1144267447d889e11f2230c44d08c111a6226846888cf11342334465889a1192746c44d1d193d9e3c78e4e9c0311347004f6589a2159a459c0651b7122c6458888b9166222a72dc08902d202ec72d80969ec7008c140815a9ec321243de4ed98a563b627afc26f04da074c0e7834e9ebb0b441a748b5911a22d27adc73d0c9d3d662188f4e9eaf00e415185d30f653d56377828c9e9f016c7a74f5388420b5c1904f518552027a7a7c05d069d3d362fd864e9e97381c3114f49834a1f0e020809a810f20ec3e14085810a00540434f478d7a1cc27a2c60f059e0a227a1c5b509793d06382854c9b5f014474f482386821a4c6d7882285c7018c17180b29e6b131c29c4ed98a521a82415c341108a20aa3d4c7a91db21eaa3f8c8db0fe13b7e3088ede98c7083443ecc6310f9118e2268462999714cc0f08f34990b32145fa8be902ce3032642cc8502c605ec64c4c85999605c46424f3f8f7a1f1e46d87c69e7b11442534f3b881a349279cc9af13761d944db4881910222cc4264f378a4e159a79ac157196f00740584c21996e30840b98bee996f05bc0c28cb69e671bcc3a94f318e0a1892797c27f094d3cb602c804300f93cae03085129e2315a42b386ef0d7e3c42794c3fb07212f9e5f3817902ca05f45f64be79e5206140b98be69e532fe40b78c889e4f1c046ad4f258b5e39da306c69b0c1a17d43334f23954a) (ReplayFast.packedGroup 6 0x5128d2c17d0b3a14647a051a380820ab404e51a182f2025a85cc1bd2171467e01c84589f0b123423045fd8b7e17f47c28d80a11314644338d9b0b3a40d40e2804d2111448e4298d9b00ae448c05384ff227918ae252862b0ad546762d484b8a3370a740494f6582be3d92751c29d1d45152622c88810a914666058822700c2018c21a51978226143a8cac48d08c53a2603f847d02163a228c9c17b1f6f15347db8884a32316bc34284b6a31f1afc27b518d83ba2342271d13701291376271868f09b943861ab90e09b1b040c6c6503d80ce40f28c5c6bb06da0cd28c4c8df0f89461e0278fd4a30b38dc74551838a4e163a8c0c7c5170705bc46f4b1d809211a2238c4ab08e12bae011801901ed2b7e58e8adf01a2033c5c14adf95d62b7a8bfc44f094d2bae57580d515d945f62df8822a2f7058c833517980ca11f221ec371087945de0858510a2eb0d2c1a1813c965f12b48914b1d95be2c740698b2ea2e707247415171853e025a560ca291456115c5174aa995522ac422b8ac0a2df069404f516d8d521b3a8b5c55d0d7e1cba8b4c58b08061d528b3c36501fe1eba3fac4a100ba00a4022813e829302ec01a87f5029145966788c06a2b3069c1eb44df8ae6137a084c0ed22b1041608481050051458e01c8092a2c3069c392856c91bf365c6cd84b111bd457e33c90daa04b00e4812515d821e00a28adc2331db11fd63fa87cb012d33c614a829f19e1456636383389857174c61551578e3a1b0c2b65155809e02928a9c3ff07f63ab2448ce69112145461ce8143192d41f6355907ca29f233c45c514d905a23728a5c0391cbe11628a4c04f00e5451e25280a100320a323d9c4450f65402e805886d9b2a21b28a2c2bb0519450e3e28092a28319fc25b4fa5809e3e943e24e998e923a6289fc29d0cda189289ec1bd0b2144ee46d8144a273060488691379bca152a16ec28d05120fe416e834e88e7015c23948158606205440987c71b36024c00080a4a0cb0584832513582c60a7404a41118222041c03f5133807243126d9c07f010209446d951319bc61542897c04120e544b639e857ca25706bc159809ea253005c04d48b78f9e22da893c37504ed3a467488096a24b10ac18f512380ae11c2890c53303aa16427d5c51f1f55447e440854ea23b124425c511b8fee221288cc12f086208a288bc8810a953f360968043084210ac2188ff71e9e030c7e6511583a202c2889c131065e03c2888c15b221f008c146510d806a0604048510b80a211c2884c17120cf00e40484f9b888a00e426a818101221f143e487cb104e212c6f18f9b08b91f7608e8161017603643ee8d9b1b2e419a883c07f0102041c46c5105818a440e1c3815aa2031d543a783430d2a1b5287fc6a70d9543f632b825d0be5383637485871c1943ee2c38e0d0d3a3612376c02904ae0d3a375c6eb0dda129a87cc3ed0e810b9617281db83b602d287bc1a50acd43d62db84bca1e71aac36850f187e20e42877c065016543b636f8740a1d71b04377839106860cd2874c76107c6104a873c6950d32161c287834b0ea5439632a8754a1c7194c3a84e7b879a39ea870c0d30241437e0a68f28a1bb1dc41af86cf1c7e104a86dc6030c71436637487529da3146476850d78a4e129a86ac03721a70a8c04950d180020242867c4030ead43362fc86fb0c7115862b0809ea197209c4528624a0ef41dc70950c9808e06ac0505023805e408a7bdc4f11ef5431e01690c582f60242861c1a520314306296815aa17f3e943dd4e15831238527fcc63d0c6e1bac7fc50bd83ba02c285dc4a50c6942e615e80b4a16f10dc19150b5837e029a859c8710a0142c60288fd5805a3f52857cd93012542b628f885ea15700d404950a9a0121a82853cd9b102542962e1847e8b5716ac2b450a38962071405550a19b36422a84fc53303e142763018664a1371b1419a4fef8c1e3fba84cc00900e5425e3778390a12b0a5c2fd882920c137566ea824083cb07940585093803e0a22848c5c30d4141a62989068a11f14c4297906c905322b4414508d807e174c22e508b80ae12b405350898af213fc23e5087858602aa842c0411b79373e2598dcea10713547e488811b31420637e85a10aa141f61ac86cc8fc7213442887e3010e41f406c507f8ad2159c35f86eb0d4141f60038070a0f702ec82550798dea0ff61fe87509ec3013c01e90231ec23f2283bc3fb02b53f2601e8fc8a0eb21e43845073856e0272838c1c50b3a4102837c5370a6a41b62ea85d70d4141ae6cc90350fb62212834c613094d419e0279038a0cb00bc02790230f7a1eec3f88d9b20713c36786807ea0c706fc74150618ba636b282fc325047d41761a781311e59416e08985129b5b17ec6d6505980b236e282bc6bd0bb541562938ddea0a712bc4134f5d81623d740595001a002025a3f2c7e511093fee2738ffa9ebb0ffc7ae44cd899a14426ccc59d1b3141460ca80c502b5413e2938564a09b1ef43e38ef28a0f031c28384cea097070429181449fab05d47ea9022a0933fec25344df8982140426f886b10e13bc628f81bf028a3bc410350478a3e06fc7d18144901f04c47a7426b9042203c13550458c163732821c44f1bb9410681a8207207f20143eb503d80d20d3a81ac4b1206940ee09b8a0ea07306fc24bc497014d40de05d80d8a06b))) (q (q (ReplayFast.packedGroup 6 0x36660bd8d98a21712ac88552e18a46209a96fc30d01654b7629181c1028d4b6e2db8dd6a5b314b488252d7831e074465b8738a5ab1b0c27c52d38a6e3f5a968c0591d9d3ece1468fb30511073e30481cea59f008c0aa52cd8c1218ea965c4a50c754b260ee80b4a58f03140ae52c58d2a1a6c2ef4fbd9d0e3ef2961c31d063e4b061b78276a57f007c05952bd8c123fcc1464f5b895e3d6a796c1291e59142608785089bab00fc6ea51db8312476a8dac2a5236940e60b09038a08f059c8234fb1894a3ec27ccc03d1f313bc60b38ef09ee302347b84f6f811a3dba91fce47247d39660b88e5890871dc442150118a4640420a4c1690291193e336864e9d2b022474a51cd82ce473295dc76d245d468601691a08fbb00bc3ee51138086444a7e9c68b1e8517062228fd28897112c2e04f73807a3dca940c2af250149161fa9244a37b010c8de521f87c6487a239c4ad08e548661f49218a2c316e48b050eb877643aa879c35921e53d2e7a5845a83df0f0c0f7522b878a48aa95cc04908c504261b581089cf71b0473d52b78216395a95ac6b71ccd4ace56c8aa50ee22b6a958c42b06454abe08381f0a55b16c46eb52ab892212ea954c44f20a94a9e296818f0ad14a962068302a5470fcc17352a18e5a18ea94fc66d0c994a762488dc0a3b3113c6ef46498c9215f20e7c387221e0552099c0c5026610ac0c49105070e0a9c2529243051a0f4414581cf003e006419786eca25b166c8964509821614248ec529b808601fa94cc6c50bb14a5e16791ae91d3010c09688e89c9b3934330529589223b926c3c5c31b0d467e2d685669bb71af46ed50178072405c8864f65a33e3d9483348c3888a230a949c6850c714a4626a908ca51f057c7074eb3832a3aca946c48f1ed54a2e2498f6aa51316d425b5287a02a035a942c52b20d9418614b9060a10714b40cd856a870b05dc8414133831a0e12095c13300fe04ac040413380ba016c09988d901094a0e153838305960a1a940c60907060a2a93fc2b9013949f62ce927b8a3244e293cc8850f9e4432788c5a91e2149de2d484bc9d9f010c76752759ca63de21bcc3790da9402e05d82c320153a26020805f09223a22939c2b1239549c607180288aab1554253526f89a2452a936c04f206949ae28c854c8a4314843dc88dd0e153b5e2288ed69e370664296809b013e005c00d8f1b02b549a63608f90a0f7058483d503782c240da933c48d0975499635c86d2a4c73fc43dd4eed889a13942a98eeca4c3111c28c84a9104d497e2c58752a4bb17342304e158a66385292dc2b11bf9496628c854ea4af182414452558962422237bc045091e118a0a9c1530ded37566ea845a8af30714258859d0a3215e2929c4b1014d494602380a0a49f1314286524d80b23ac402284930972492e10a807ea0a714648294f9f8d06124c25d42459f3e0912924c295012d41060e29040a48f18341c85245842610f2478c3e90dce0df44788740a48703140aa52418b7612f291fc7551c5a0fdc1eb523d8dca1c2a642c6ad0dca18643844be797ce321291dc5731b1939e636380ed1cf148e612686431b0148de1b186cca46b0d948b652338c4e364c04a412182020482714c82d1c5148c6416881aa45f1a94366522d8d620cb2421c35f0d4a0e64372841310861c22915c36724531b0419a46d78f260dcc36b522781ce06c2912c6b50da5488e372837ea44310043aa521f8ec23e9636f87429de73e9477951bb90f22332869c03921a6394c846480b9016090a86ec6a521b9396628f91bb1cb2025290ec56b0b9a134422e521b8e4a15a290cc6e70e85485e0e28caca09b00b4027904d00e548561b48c58a427173481252118d760db436c4ff1895a3fc2907c68321e907be36380ef03dd48369068c8702e23362906c16302f632aa905c16f241305e46435207a40e058c0b48c56a40f313c0ba8c868d0f1a1c620c7230c7130de9038c3703823102903c1c9037e336a902c72d0c71480e0b68bea90c3212c4305177889e11448bb5201922200a2786c3ff00fe02040888f0d026209441a751ff8d7237d28fec25d05cd474e6fb84fd010915e68e98578911f1f6c44751fb89fa37dc03e51f9878e10fa8fbc0ab214e0c0a8fac17b012946fe02091bea3e70c041ad8302a3e30a4c78f5013806e404a881c52d220547b629391ec9d3b14b40cd8e9ca3df02fc07f8144a20b064c88246d1919a1b428f6c5a90b2547ae0c88432a3d33e2416191e6a39f473c756420582d606fc203811d040945ce2589172a3cf429c18048bd855a027a102c8bd040a40fc74146678946199a8f2c5b10971478e1b58332a3c3017c04051df873208228eec4a3005146b615491ac8387014c0e180a6a17f42fc03851db818a3e0c29a873923b3402427980f2a3af007c6dd847ea3ab124402f847ea3a7223c3ed80a6a3a30a1c011815aa39f38b433351cd8a3e06fc0a351cb808202728e4c15d00460a1a8e3c7d30f8e4432750c42b1d4147160cc87c2a38703240e78156a3830da419951bf834602628dec0c3025203da8ddc171028946e66f28094a36f011423351b58e0a17ec74851b387ce20aa8d8c36b01da04ea2f5c24b0b7e17aa8d7c3870515448e25691229fe3015c6cd88531fe202a28d6c2cd013a005405951ab8572027a8d4c0591e1a3ac28d3c51f02ce) (ReplayFast.packedGroup 6 0x5ec6948c9b1a4e013402b90511d6634641fd8491220d397602793b51a531a2401c815f02c605ec64d8d2720a214b47f18f110b9a34a422d8e5d206930e61dd93a8975712c485f43bb826211549d8868924261a240af816302f60a441dd8cb90c123f8c302c3870c721ca495e43bb8e5a4b9497192eb0c0a40b42ef42778b523cda137c0c5031203c2098cd1f111a115413b8131033e0eea098c13104de010c1488ce90d1218247f18639258a1af42ef92bd1dae08cc1c18f4f213223621ddc29108aa04b421582290b6e4ec434486091fc618e435e85df257a1a7c1dd84f301e904c61488131033e2eaa098c04323c20a4467486890646106c2138f4f0262203a5d5c12d08564ac404284b5045109de13b815f033e2eac9da8c3884ef0a449d8868927663fb49dc8263209a09dc5d553b985224ac45d593b5a09a08e48124fed8d120a4401c93b504c609dc5d58fed22914ede22d85cd1fc509de344842b04ed4ed6344829108aa4ac43048fe325c618e435e8ce5257a05c41c38c8aa7671a241488c3908564ac413bc31f04a210ac5c982770f5a0d1c1108229026616c40f953b1911a35a2646cce702e23232854c233020e42a2909d2131fc53fb63de8fed1fc54ebe0df91a6a75b0b2c94053ab8a6644129d4c88d1a414e9e0b88ba2a1d7182407a90eb051a008c00c80f28c571cb431553a5838a422a407c0430102203c04253a387ee19927fec0391ff94e861fd81f085a70b4c9d04f458326384a18cc5af097d04c6021831900fa04c40948077069e08bc1648f450512098430885f086330b2c20d8318a3c312448f04de98c1e37a29d0c2d7069d440e0cd9102a73f06fc44b5399854e4e62960c2cd01660c7c18e806325814e7624a84baa7371d2475dc2cf1d754e6688284a5235d3fb64248feca72f1bfc20583b2a72b1cec79187670ed62b0a9c9c6ff11a54e465e284851a8d4e3e5e184851a894dd69ba93711ad9369e6d38bcc9ca73de47298f72a6eb22342418dbf26e94e365e384851a914dd69ba866b1ad54dd6446848326ea12fc15185b7271a1bf42e990af0c514e366ae85d30bf619ac9c65375854619a49c793750bf635aa9bac6fd26e94e3e33482a3111a4e2c2e98d5d0bf64e368578622a717120c77253898962209a9c3c6fd11a50c6e16782a706354e161538f44a6474c8c3e6407f803e006403f53839bc6153a24fc0890a46127c7fa53818dfa346a310c5fb0cd618829bfc5b70ad142fe02790bea6fb16dc0d08568826744142508132a6f70a9c18c53798a4e448a748c66b0bf63a429bbc5b1097d4c962e993251bc13a4637f817f1d214dd601c8e9691a719ac469536788564d9a9b9c17f012d3cfe7528f3f204d400e2e69002a15f00e4857536fa6de08a29b8c68b24814dbe0838224a6db1a2c9b4536ba5a605729b4c5bb097d388e0968e22a36b06148da5367854e0c7a9b2c5d30c4d4d8e12d86eca6c316d48a0535f82f63c829aec16303824c12790c6fd1e414d6e296819b0ad14cae0218f0d80b23b147868eb09e3b0a3c76f8f1ca09f16a4827526b8b3a49aa755c1951d55030e061932aa6b306842b6535783021bf4748420b8b3e10341055355870e0aea952c67125493fbe1158feea6a7058c825535191ce1d02448c7431122168a6f5cdeb23354d3e0d3856ca69b0d9c1a7534b8ba63e6628f8f98a68b4d1476a5349895e4b8288dd34122363eaa9a3cfc911024d029a2c01522294d0e058801d01e20d9c11053418a3e13540b6854aa67f14442cb533d85361c14314533b851e0a2415d9339876e0ef41144e258f0a38921eac3d904fa0f5299bce79066e1b042b6533584a209ca999c3f30875381e7038626a133030c0144dd58bf6414a631c59d234a05f463148518bf612ac4134087806637842e9829704d221446ea8087213123160de88c48fc700cc08e8fc909aa05dc3f151318f4210fa432c3f70ea914962928864909b3f2426a817722622132998c1c10a4615f2997c4d519b14cb666c870519914cae06281ec8b57149c2d54147837a051a994c37b075d234e2fd8624914322844695327910e2274742414b804602e40a55325909e4c8e4568628a6430fd41e38438a63f0f741ca90dc9e97174c7a5531d8006469a98dc0430252030c07953198326056a98bc107069d3c7e14d8f1ea62b04a40618116a62307049885313835a159a988c1651dd54c3e19483ac9f9f059c019811d01763f3a798c29b1e6132de0f08cb702b94c3622b854ea617054c1474fa1869a09ca757c1611f41052e757814aa60f147c9835309910622b47ce50cb8bf619b48654839907222ba983c1670a9542562229094a60b10342cf82089f1f14642ce817709aa3e3a981c52d0ad54c064568626a28f0ab4765c387032e451c76580a0a5ff03140c880f2a5c3023497052c78a664b1a97ec38707ad4bee1fa8438a5f3064492152f782fa16748d2887d1dd541462969050a5eb1684644c40b0411312602c806509291fae3f58c4902ea06046444c498fd6312462852f38b1a1202978c1bb258e06da977c03902e24bb40f2cde5012d018603081e4a5db147c0b8854ca5d7129431c4f5d80c63d72974c2d5016918ae31e862b0c75445e26a91171f914b9e26284f28fdf3f243f78faaa5cb0ad4396863ca4eb49d47e44fe38c123f8a971c2b52409)) (q (ReplayFast.packedGroup 6 0x398601f8e6088bf113422f507f894a41faa39c6f1094d501ea0387d2a1a31f4c3e39012a11342242bc87c521a151c62688884a8df1b0c27b50f78a4e43daa36c0570e9203ee3328661057a179407d546b9b3a431aa34c5b10979519e258808b1b36209c0059034a8cb0b8c1728fbca8c716bc68e4851888e2142a30c171096606fc7b787c5218a00040019046a8bf113475c41e383c60e3496347fd806209a4039411b87d60d84124811b0ff9054e1588609013a129c00c8153051951767aa863aa8b717ec4148daca8b31a7c2ed54578cc2393479951418b76450289fc5fb227d51562428ff0a8a71a7c34b84f6a7d30a8c33585fb27d151466f792651eed513e747860f05c2007c01084a7016a054c756544d89da512e0259194a10f12cc8435449892612e239cc55f25710326317905680cf019c064847d02261ce2a23c223044a0dc409d54458b12386a94bc2a7252d510e37e94418e0a3492a1fc21f010950f626a8181226e3de2a1dc3691d0d492e7588059249550e65378a730c3229b26f3c1811bce3de2a1bce3101e150d60c29170a867448c3e24cf18cb210043a84b97854633c25c5c5d31ad10fe61fc828c97130a8c6994b87a5662e2c5c38b9717112e2e3b187690eba2e2a5cbc77b0ece2e5a5c4c7630eb62e225cbc771172d50c66798cfb09aa317aa17c30b06de4cca972c03925ca025a7dcc0391f7211728f3d1e701514cd61869334a3b7010c8ed542d82ee41c2a15c59922714fee03990fd987a409a7f4d17900ca11fc25d88d10166044c7f490fca68702c405a801504b61eb49a18fbc9b33120c446465b8cb609742e448859b3205ec835888500021f3c862438b8a6e0e2a852d28d091e017c85293faa853062c3e154278562436a44cc2a502fe2262a05c0451ed6118c361940aa7d7181c02f86f727d6131423e5425a5e23b82a11c48323215086299917ea83f011c80e541d9b36373aa0dc05f08fe361c040541580721114044851f28294c4e2d49312a8331a8427484cea82f124c8f24f3789da3cdaa0ac82728271f149ef5411802a01a46f88464a81f124c8ce540d8c12502e30885da917b068c45e5409835210ca798c5fb0cda3cc2a03c7c727bd457e34192668c6f14bc29884a50e9219e48af86370cc21c6c848540585721c8c8af5403808249faa00c29d23ea1f343e588ad1bc61ec424e935ea7ff364c8fa53fd8b5e45029fdd28d1dc61bda9fcc8d1097216248bc53f78cf612f29fac02d012d172e12c85cb0be94fce0df908a9eeb02543e687cb115a378c7ba8626a64f41640984ced865a061c3fc881e981b16fc9934be9852a0a7c6764bdd981a2f740b68be8a7e31d6c55153efa72a2b1a9f6c34d068a04ea9f5d06d25194fa637e8e96a7cf113486b53e581660ffc05853e38dce0df22c1c583094d4f86390915ea7bf05c40484f5183323d42929c04f24a54f7635c86d4a7b7019423f53d98fe20512543c4d506522a1a9ebc72d269d4f560d191aa9bdb09a46f653d38c06435a9e8c11d1425429e8538f1ea79f367483342438076090a9e6c2b30369284608e8a10a14342843e24cb78a6632da9e5c33d06f94f2605d9046a78f03cc1b580f8a633058c98c53c58f8a44ca98ccd9726920044825438b818a0e2c98c5053a0a61f129c9c2a52725218e15186268be7386c2b545c98b9217ca42ec85d10c53bd61538ef4a787179c34953c182c6327a9dfc44d035a3a3422f8ee8a77b134495c533786d64cda972d2e50f914eee37d8550a50b14a494253b9859a0a9c1c38286a76f18247f553b586f605729d9c1c11d353c8606293188897147c0b38f20845b08b42254c8b8dfe322a310c6fd0c414ec615391ae9d970acc76553a9854230229cbc38703753bd6296819b1de94dee34c850e9e1b49347865171806e45c29bcc1bd1d353c3602284931e1925de4bb823b12f94d6e34e87308217042c289483990724e5a121c3290485202e0bf83291016025a997c2cd1fb54b96425845ca57b303c0b28bfaa42b05a464c4ff7820e3fda909c2cd26f5312e625816f030a314282ec73d158d3cb6796905ca34f132c28743d398b20f4a8acd32f18ad427e2ef86c50d862baa811c72526b53f8e15382889ecb1b0c279869f0bbd397602790229917102c1d74c65a13e056a62dc4d51ab5236e84c85a90f8a211c7b24605837e236c8d343d98c0a18da098c13107b231d42e08d5887b34ec409880390d12397434483d908aa0a447f185cd204a316c0ba817f02d233343028c8a98b7316c0bc816318ca181462943d98d120f6490991591a3d484e01c868907b2319414f8e5ca3c3017c248847c87b3069c21582b50e5a0f64972921525614746376825b069d45660bf92129deb0e1c8e847198a5a069c1c3915902b61c64395802301963bd414646058c1218128cfc05f09223b3a883c17111bd3d567aa8fb2826304c401c9003176a4ec285fd17f092942662d493789ce339c436b8228987b0d840278e5b014e092461e4fdfa05a15ac38a8fde9ff30aac31c4fed856a18f43948ff89e6f149c0d0919e83cb00e40c281e51e231c047684e5d81261f2442593b69b530aac1914d29894a15aa68cc313061a0a2261ec0ff07d636a261cc22f051d04c614f8130976b1a247f143bb8e021542098c131077630e43448c3d1cba2ed4909804302c6) (ReplayFast.packedGroup 6 0x57c18a88d9167243d413088d9042630ac0578c0f17e205cc61140af91b2098413684830842084c6158bdd025a0a4408c8ba5030a05c45d0934d005a02bc79f8c30974b2364130826d090610841098c2b17ba04b4148836b02322ecc0b78ba5269a00b40578f3f18692ece241834f176602bc0168f3f18752f767248bdd1896060490a4bdd9c922f72615c15f167b490c8f14b33a45215b246cc15f24d2236459c8b3317cd2ce621991e2966749a446c815f1cf20dac2b694c10f862cd246cc15f1cf24c0c37cc36b0272057c130836b01c610cca618b33269913763ce8e3084db0dac19a84dd0d8a2ce48f180eb062a039c04c8e7908ce098437c8d15181e349c1369243193605c456046f989ba1b043628b3923c603ac18a80e7013239e423380e3061e09841b586f929864d3446c8b33a486084c7ae81e891b3137436086c51672478c13080e71cf203ac2338315061e026465086f98df22ccc511949d11b12ce68f18e790d821374187831504c2039c694828a96673a6422b8b2091b334cc15193a889bb098473c8f910d461b0435d86c523c6033407580e708ce236429d90510ada087c7018c2b167a2d4c5998b3916962d5422b84dd10d6233436587590eb610f41fb8b56967b334c6c683111446289c1cd8a3496432c2c590839b1679363629d80cd144228ac5608a33146a4aec71d84dc99a72b0468a4c2b8ada087c59a45778aee3632609cc2b1825236646c84be9943356465781731a3d23668f180e701d63e3410f85991f221b1473c91e301d6119c202811911b234e468a8c1319a60614782917091b3087c7c886c51cf2478c07380e304c20dac09e905903d2490c59a8ac0901f23644074abb958e2aec2bb8a42966b2cd495e8bf0966b2cd49048c9a966b05bc0b18ccc963f328468a816f18252c265aa8b590ec62d7237ccb35163e0e6c58441e987ea07a2267c4cf0df21a82a62c3f7269907a663281e8a9870fd4210924317cd530610f813ca94f0dac09c4e49a94e39245ec817317c139260b58e48a94f05fc62551db843e12f2596c75b1a492ca65918b290eca2cb2632cc6502a93a665a78b2507362c3a709c4a3004e0a3a136c68b248909861f891e306d60cd49a68695045e09b487880e701d648ac84d8261087210ec1098ed51c26128425291db04b60a2415d86850c6909b61b5844f207a476a130c3f106d60cd49a68695045e0b24878869723c6426c73c94a71c2a10f409e826d1e9e476c13084a31d3217c24e8c5470a8a2742a53d34d045e0b2407380eb023253041098fcd1daa384ca5384a51eee0a241488513178e306ca5f8131187d5306073836b027a3d3c82c91db03e2128470954bf805a3cfa7bac5470a8a2ac25a0c2a50e0a2c5259fc2a50e0a3dd257fd1db0942384c6554af595ea2bfc59f857716912bfe2ba857316812bd657b8af50ae22bfa168c063016102be03182d1015d52f607180eb1cf2476c900890b11ee52ee2a18d1aa97352dc5168541145552de51a8ab70a862b12a53c063015d4fb623b85109bff0d8c6ff53bd961a2c542a08b0aa4e30dac1a788d927da094c12791db81d649c2891c253294d43f624193bc9d0300cc258904d0b8202443e487bf0f8a366c01690fc8ea3448c3dd465d825a476a2cbc4a50b2e3a0432e84010b5e1d42a5ac5af0d1941ae0bb906aa9671bf4768513d8116366c41380a70a2e44f25d5c1c5175552c66ce90349fff00e47ff903491b7149c46d54af8262303a07dc057095a03eaa56c6d31bde1ad431a54aba18e05ec78254a9838a421a78cc2cf1e31529e12780288de31bc43a754a5835a18aa972c5d325c9528e26a9138a94319ec25b500180720614800549f84a20b9a90bc48d177541d628b88508e971d2c1ff85929e57234479580b0986730dc643921718651aae355907d20ea2332a4ec6090515341e018806e979f341c1348bcea937174c69c4dbd808e36f2a4cc44f089a12525cac6951729525e34f869b0a7152563458ec691574e0c45554938ba633a2a48c5a10b3e355a083c1070b1607b2a47c1c5037e32fa8a7d14f0d99144e9c68d3088f339fc0148479022a144a928c8bb11dd06a60d49250a91b0d241a18270a88b0ac48645049889a423c82453e38b62077403080b5097a4f8ca22851090ab00b442a8472a917180c7f5548980961134249928b08c61b0c84784e92091521e332866104ba17d2398c5271dd213b42269313209e3fac35e86eb0c5a1cc2844c4b102f64222a42c04b20da11929d0ceb320a2065403393a0a907058c46f87c522f552062498d9ea62b20b498a547f87ea10ea6cacff51b2a45caa3ec2ad036951ee2d484b69c3f1afc70f4f9b811214642588f9aa5cb0a8c972527d89aa49f2a3cc02302b951de26484c702b5494615c9250a3134f7c0b89188a8eb38b475654458d3a14bc6788592a7c716442ca853119e122e644f88b88e131b943849381a29a0dfa20cc3692451105620c833d08293c9e79393811a413c9e37f8f269c7f0e3c78e4bfd882238fc83e4b979a420a5c5cb8bfca6430114247805f010543de1079320839f0abc0e7484387ba210a327c4b30c9d16b62d690f6a0ef031483b531587d24f8a283c52f0a0d016e02d9314a52f183c94b52bb86c64aea266c1132889043e08784cc802705b40094235807608d22fec5d10bf9)))) (q (q (q (ReplayFast.packedGroup 6 0x2242298c36b015e039c1a48439043e098454680af06d6039c1a4843b087207d42a387590a622eca19ec33706d602bc0738349087209b421d87590426168c2a386af073a1b9432288e311ba233c4168675067a02bc1b580e7069210e41098a468ceb0f9c736433d976645b419e837f028628e22d1c36b015e039c1a48439042629241368261015e0dac07383490872084c10c821f1cf215b48f1924315750cde73c8ab706d602bc07383490872086410f8e790ada2ac4136836b015e039c1a4843b0eb210e410c821304c239e42a285a316d22e141f38143073a1b941bf8c99106a490c47283370d4619122d1c26d0a8a0dac05780e7069210ec3ac84390426098473c86a50cea168a365c57507de3e9233ac7590a8a1a9491b88cd10f22a2c322c39d2479168e5b18b6b07ce050c1ce86e5270248f2136c36b015e039c1a48439043239e4515836b015e039c1a484390432087c13686fb231610ec3ac81f50df228b451985410d9614c646a88950b4d1086365839b9df6168a136d18b015e039c130836b069210e4109843b0432087c73c8a350f0a28b4136839a864b252c01440e786d648a4073426d94561aa451940e79cf20984a62934d07ea108451f80e70a620dac84d826d23160c945928af916a22cdc5a68b430aea1be45964325a31609b451f80e70a6210849a683f5298a098473c8645064a2ca433a8b91174a2d12322c6a70d662cea1cdca27166628cc5968a36864b462ca6280e7073609b40578645064a04b415d843f0d0a1e8a33ac79f16b90c9651f80e70a6239e4136856d07360a44210934d06d604641928139084a19d23cfcb8d168e2cb45ac4675996a307c63d8d5f017600d49438f788c8b28fc07385311cf215b4210934d06d604f4212861ba972357a136ca3f01ce14c4210934d04da53140578261043e2ce421f87590f3e28941b58e7907b6426c30d864516a22cdc5a58b4d1cfa1be45d046458c8a28c20e3c6e5038d19161b583db2136186c51b86190c8a39f447788bb0ce5186e5958b5d16362d3c5aa8b590dce19143a088ed119e43fa1cdca3f01ce14c4210934d07ea09b4a6280af04c22fc42e68b0b160a0e6c578821f167210fc31e87590cea2c545aa861b22c919d633a861f22c919d658b8b110c8a39f430c92510ce92bc673c8b210d6615b45918b190a822c9c5788b17160e15d4596918b16252c9e30f949d1a112c665958b5d171a2cb48c58b58873709841368421147e039c29880af298a2fc45858b051cf22c8458c829b05320bb41cd8b390ada2c8c593854114692cb63b28b2c964f5274612439b96aa0e6c5934b19884228fc073853114452c2e73c918b172e2c545858b17160e2c4c372875b1a4a4c5446e8d8f190a2c625cbd49d172d30861758a2097e328fc073853108420dac84d8a2e96333c4c5864b0596322c6c1cd8b048df31aa43578b588a63086491340e78df2039c298821f1c064cda5d9c36322d9039e1b592290842531405780e7087e086473c8a2b087e086410f8a351c6228b42a08d5f17231dbc3af8b5a838f09241b19237119620b473488210702071c7d240e7947e10d407387c317212e8647688cf0d952e4621a9028971b2d1c57e857516b92c8e5918bb3168d039e07381b4947f1be451f4b3d8a5a159259cc21f22612cce5168a1f0aea28da596c6cb15b7239c90c4a3f84c24d341fa8b3c88434d341fa826102be2cf42104531a69a1f0c8ba442186d639e413080af04da108410f843f0f421e6429891e302be10ca298c15f17ce34a475f909b1f9510860af934d07ea098473c836b084214c49218a3f16662f9a520ca410a8615145c74a41971a151c5c84a3f82be10841b587c3027914c6a5384218842478a211c15f1eea52da210c261298a4d341fa8425084238c40af92431cf2108c2ca91770a6228fc5208abb0dd638d255dc15f152652dc54ac143195529062a28a41073a2a44525c76f1abd29062a28d2519321dbc0a18a908a6338c45468ac3158e164c2988e35158a0e74596442382be490c520819d0845290621e8d850d321a743998a41151a2ac45218ac50286151c1ce8c98948328fc2ba8a9522a22b6a51fca3f148e292c2a187651abd10f655d8335149615c4520442398423472210c15f1cf20dac59943358ae615d455f426d87e64d320f4c21303d102be1368ba1096a0dac8f180e301d609b4130842317420c3c18a836b066a1a648f18e7921363ddc37c8b39015e09b42418261248a1084096843d051652741fb84a50b26361457a8d7b1a7a2234614442186d6478c73c909b1eee038c075826d04c2125409e8421269a40f41644bb387362c325d2c75b16912e861b591e301c603ac13682611742108e21b8423027a01dc164c2c9045e47741474ba186d6478c73c909b1eee48ac8c586f9167202bc136848317422ecc5ab8ba5084245d46a19327185d2ece1fb8ba5a3b610f25abcb090eda1d6c5ab4ba1a3161be40578a3291b3038c075830907e62c7a37cc0e723c505ce34584bc815f478c057815f04c2490c82882130df102be057815f11b202bc1368b35043e10845d080eb01c604b4a4c8173163f0dac9a6927126c60c720b9c36b21360c3c59a821f1742084c0af826d090639e47bb80b5163e52bc0988bf102e6308c915856c9743057c99b8bdc91b3026407591e2815f) (ReplayFast.packedGroup 6 0x151c5334159a0b201646d980b282ab121444641358216087c9088079015e0f041e183b5078a0e4c1b581e302aa28bc151823100c602bc1e183b519ce04d40b1817507ea32ec9218c7e82ab0dac0578393078a0ed41e080792422042c0f1823100c605645558ab515ae115c30f815482b30dac0578393078a0ed41e080792422042c0f1823100c6084c353815921fd084e1b580af07260f141da83c100f2484408581e3054601e4085821f06d602bc1c983c5076a0f0490881e3042608c403183c302aa2b0419b8457026a1d6c1fb8ab8842702bc1e183c5155a28a430f875b026a0fdc5574159919a21e41278159155a084c544424f95162adc109c6e50c3e1c320acc45702b1078e10f8a7114ca29b45398a670d4e115c0f1875b0eda29d453790fb1cde29a418b84c1149a136c1b1886b0da1078e0f18a708217484405783c107860ed41e28393021614c45388a6d14e629ac3b781e383c6133a085c0af07860f14211810a83c746ec87f410b80f208c4031810b02b30a8c0aac4611a75042e90880790462018c05783c3076a0f141c98aa915820cdc085821307ea04d430f8ac915662a3c3b786a50dca191447188dd119e20b49e5916c826b08c403180af07820ed4673934d02ea31fc075813482170f041e183b50726042c30f81e302b20554252910e83c7023c1e183b51976058c26f8ce70ede1bb4215842f1a1d042e5648a8f148a1dbc35286e50cea45343224079815e0f041da836b02161aec36a842f083e04e403c81c7a69a04d6071825a80f30dac07580790269042e11880af07820f0c1e2836b093e078c08594c11069042e0f1849f046202bc1e083c3076a0f141b5807b00f202641278531043e04e425a80e3038e106c82c831d18ca042c49f88d8838f0dac22083db07ea0fdc1f981c6849f078c2d1849f0462018c05783c107860f141278d09106a12d4a1c424f8b46078c03c8077050e08c403180af07820f0c1da836b0856106c82c813901c6319482c848302624a2c1278d3b29362c3a143c0af07820f0c04c8231076a0dac601842b083604e49a680e30591078e2d1849f03c60a1c21e823100c602bc1e083c306d604ec09e80eb0856026468482a3180510f605783c1078601e404c849f03c60a1c11880630879093e098824e887b35dc1518c2283c7120c1188063015e0f041e183b506d6087ca6085bd027201ec03c91cb251612d407181e30836416430d8c650216252c58f41e38882078c21e461ba0b2304c0988b88850f02bc1e183c50845039e52080e684b7186c117825b050d168e24f823100c602bc1e083c3078a0dac37c821f0b4604ec07580990e1114c69de88910a622de2448c5470a8a2dca2d1c0af07821be48df812d083a084c10f81f5093e08c403183c3076a0f141b583390d2a168a384c709106b29cc5388423149629aa2d1c7090b461d4c770842314c6288c54a8a3a8e13108c37645a3884629cc5388a75147629ac3ad85a28df30ba424f8231015e0f041e183b5078a0dac09c813d088203ac071807b07b60fd41fb83f3013205540e3810b18422892376c2950dd9127e057836b085e04f403d8077093d1bb614b8c248c573c841c58fd68c3708bc2f9d1dd051914c62a18b74899f29cc5318a710d4a48f224fc0af07820f0c1b5842f027203ac04c80e3083e08c41da849f09421bb40598c650879127e05783c106d604e41e180eb013208c41da8f2108790cde55b8acb08ae2ab20e3ca6114e6298c5388a3b14ea2934352875b038d094e1f986ec846302bc1e08253043e0cdc1e283c31a520ed48878253015e0f0c1e282310b52361426585f28463094c10f8337015e0f0c1e2823107ee1e342d48f330ad508c60578253043e0dac1188331027108c605783c50786094c10f8337099e34a41e083b506d6127c19c80eb046213761f9828a8463114c9a68f4f046200a2267c253043e40a224fced9099d094e05783c3078a04242b64063815e018c129934c887b042c21e433786d603b409c42f18962127a129c3f32501018e05783c50782018c31e83b5061e5272127d3c119a1042e7198caf02ce05c45fd4063849e02bc1e283c1066e18f41e183b507260dac26e810b106a18ac29880eb01c6094c0f4806305e1094e31e834904a618542118bcf1442297452a8a5b14ae294451c86a90ede0f9c0a187088a6318ac8d5863d0692094c9658135042610bc0ac85311972108e21194b88a63137c29886f90c3520d608591b08f3f135462746f98df205c40b68be48df3309c0b48c808a6314c437c8143145a1dbc51a46f995261dbc546453194861dbc52444df94662a440a18a46887b288451782391445042e05783c5078218f41b5834904a6042c342844085e30d24178410b86920cdc31e8213085e18ec25c84a50c0e124487185930216358219ecbdf2406305a19bc4a30c750bc637680b284c30604886901501bd093e05783c104a2093c1da828684a7087c3d0844081cf2d3c59b8541168502be057836b01ce0d2421c821f04260864130926923c639e42b6824f04a6033407580e323160bc42118433182e2bfc0b794bc85e3448c8bb89451276253c4a489470df2150408184de84c30dac9148260821715bc085843c84db245c48082f111f909868c58261066e0cf45498261152209b4130853114a1168e36f857507de)) (q (ReplayFast.packedGroup 6 0x2d769a0903703f63eaa5adcd9909752d6602b8ffe8bef1adc2ef425584aa17da320c9150c82247a5aac3bf05192d4600d809d078e026a11fc00f047d2d3e36384f8969b3e2414e8d9d1d492d2e013801b004200949004b498bf63d2a5a3c1a301352d1600d802123f5048e080836502461b3a5a1c3471cc52cee022852f1ed651bc2314b3985460a846074b3782fe45c2599c52d20852cb6293844d09d613945584b2b8d324d6a554c2cf15512ca60c681d1039d2c9e1c382af222122ee30188ba964b12a402b81c5014e2c8e81f8eea96431a1492045498a32166c2a44a85950a31346344b1f8be22c6e12e8e2f0cc12c6693c854e962b2e7c2428c6e9623349414c8d04961f0d242fa8e4c87b7017c12f85f4800319b414e83db058600046f542df85be183c147828907060aea585d4b11d152c1e319878f0e691aee1ba86ba863b1a9436f831c841f0fd41078438960b034c5614aff86de0c5c737498d8dde1cda4c5c98d0ee2262a57cc4c709e52bc61fa83f301692b3607f8ac987c2208245cc3f3061611023f4c357019e1ac41d487e884e30c2c138487582024382419d4531dc51fe671488ca8d1f18cc15d43fb8ac6178a0a6c14d07f6186a10cc2191da519de1b383c10871190e3219239117219da282c5270ad104861b28765020204843f387ed1c4e235c280868f0d9d061e91181870ff220ca1a0c34110ea1412562d47321c529f6628816917d90cf619e816914f9072e0a181ca95870d5c9164ac18a8e314255ec0d501a2249255dc0231d592ae607f91b2956b39ac97d425d8cc2097433242b38566472a559c037053e024a558d0691e1d2ab62e585f508a600a2447c88f0af909ae1ef824906b609aa1ddc5a107752aae02284629553183c7568fe31b16491a35dc2510d75236601c919a83d31cb490288d903d116e62dc921a952b37bc93284689527183c157867b24092a4630482af240905a60b48cae951f12140984a8da50a4b2a09dc13b06ea484a392c72d0e4a1a32545d19b1b3a373a544ced909ca182c7f54a8582d206046554a7d98e205c46274a75868e0d0c0f8454381aa150c6764a69a11e522a533c491283529961f883f31d59298e251802707e20fcc1474a5b8e1e1c6c76b4a578a321bf480f4a5584d200c43e847ff8dd63ada2c6c0390e5a481431a829120050dfe2c6919683970f9c1bf81cb0ffe20ca525c3df21b929260c681ce948f0ef49664a418c0619eca56487f89aa11142a5887b10fe209c42585f91f763dca42fcebd10be43342a64a3f8a321c2251dd443171d1be624686f8946f134492e4a35853a36b445288af1b361f3c6e78001233528b60ca852d1d6641dc0f84a2b8afa0af439d866494530a5c6774835852e09a441a4a279eaa18e2512c191283d288e372867484e30dbc1288270929745cc0e485230176251e9ec87d291df14bc25348e391c62d6c3b58b4491c71d9c3be8b4891b312948168ffa9193095c173486f807221ba23fd3e503d901a603485ef08fd22ee33d866491230ac492b486f9fe2450a435c5cd1f951f4602791490fa2373a41ac66d23d119f6301867d25c520466fe93cd1c1d203e2758eec8fd737247cb4739a65e0b3495f407380a2498c039470981164e2237cd3f91fd115de354857710de1b3a376c3f71e651b5610085451b0643a2368c3ff1f511aee1ff93168c8b1ae41bc4125820204921e2c785078a10ea08ac11522b9187e1e287930875186e1df90968be706bc8d545618c120ac42b086388bb7124425b45a38aba13ca298c0bb1de1137e2fd84b310d113767f887c489b7367492944cf8e921ea224fc163037e287a233d06521fa1f7221ec6fd1a09107e4648ea4883729f4540876515090fae7528d931b590f6e16184b323cd0cde02b941c863b151438542c9891a3802143c767123109863e1944909261ce2073c1a31c1d038e1f580ff104101de2eb904880c7018c1b58077027902be5618ac50eb62b1a03bc0af083a018c1e083b506d6039c09d406380c60dac03b812d18b101de0578077083e018c362836b04a63d3c0714253889a114c2ef40eb8926177a071c06306d6316407180eb015e1b141e083b504a6093a0e3c0391cbe117203bc0630d8a02bc1e083b506d601dc0e3824fa81a0a2a03bc0af076a0dac0318c5901c60f141e086c501d6093c1308077050e171c2ed940d0c710a1e1e083b50be5098620d880f18b1093e220940d09b908c65568acd08da2af2109c493027d07a6694920483c71d745ad41c787e60c3c220410b8eb629d2084d2bb06c62042073c0eb038d026623185de80f31fac1188bed17c205845fc40638212018c08580af042601e4075846707820f0c04c8c13015e0f141e181e301ce087c10980eb0782026403c80e302160ed41b5813d02b207a49218bf717d6059c57c81bf17ad084e1b58213027108c61188e3917b508c60bb816717b1084e05783c3078a087c21181e3815e042c11883c10786027c60b4135806a0982085c36b0216087c09e80af078a0f0c1e0813503c6042c10f859900f2018c2028119236e084c01b824f02f606041518c5c849f28d45178ac10122187c3e58f0319a9084e03c91b7015e0f141e183c1026a078c085821f0462018c1da80eb01c605640f49243042628d45178ac10c3e34ca109c17b054632320f1ca731446) (ReplayFast.packedGroup 6 0x3b448e8d6d0eb62462080c58903d903f600d8021089e02049c640ed8db61cec0368a011ada26e44d7875d019e26d44d585f7096a26c422b89a880db28046b6840500da1cec3b089af141a281c25a80cf0bee272c4ec845713f501b6036891c819f113400d8451004a191435c93dd01fa0db45d9406d9ada1ddc5c6806d019e2e7c3bf8cf10d2a399c0e640cf80da033c5c68a01030e17dc08384b50cae07fc2c384010cb233c48b487550d2a1b7437a856f06f2399c09c80ed07c207dc4b589d3125a04044e741f788ae25bc4fa893313be04061ad824b020211b41a0413992d226f44e1892b137e267c4e2835b04961abc08084c107ba45f2083c5f71ada1dd409c89f680db033c5c68d6d1402041c0fb818709fa01b450384b50bee07fa036cd6d0eea28042c3916901aa1a5436e837907fa17dc31f806d138e25a44de89c3137e195435784c1181a2712036c21508ae261c4b7893300da277a10ac98112d624b44e7806d85de01b4080826a83ff27344fe845713b507de6b6877703ed041e5c68d6d0eee041c0fbc4fd039b07342fb89e8839b25b4718823b1325041e5c684fd020d061e22684510d7203f44a784f2820f061c0838b8d096a280400d8021089e37dc7188083271a25a411b898e830f2e346b6877508a61144503898912b60f7c0c389f7256a1adc4b883791c560d6c12482ef126a268c0fc8399159a20f20c3cd6d0eea04e627e89711c622fb2083c0cf171a28042268027003611440108025096a04e44a7893f1286041c192845717b2251209ccb8d096a242407e8a0111fe242c22b8913020f18c45eb40fd889a11442af8bd881db256422b8954819f35b43b88405003600940af83a5019e033410a8b79141228344bb80ed01e224dc80480f3172e07fc4d283dd020e2574201858b21ca03f2083c44d08a2050c0c3853b09e503b60af8d6d042a28245068977080a2de406683a50ee2113c083895d03ee0ce41f080ed256e266409c89e506a648b44d281031036207437a8e2d10421fec41f8cf10ade073420782bf12e90ce60fb80cd074a057c00d802501f2275c5cb8547134a0f740a18186842b057c00d8025042a191471880f8842b057c00d8025286d03f64b980fd02be35b45048a0d12ee10145bc80cd074a1dc422984510a7613bc71589a507ba04e4076893706ba07fc0c3814312ba2e44266865913ca25d4080824d0f5e20c41f24139819a0e940af801b004a26640788353245a206c4168a2312ba041e2018215020d03f66b68a0d141210145bc8771089a11442798dfb0d8e439c678899913ca25d41a9922d07be093440d88210206257406ac40324bd033e0af8d6d0ee21284067813901aa15ac4eb854718f903566b68771140a03f406a899881fb35b45048a0d080a2de41d2877108a61134228844f06a648b440d833917124adc4f284f90d2a1b0c67889f912ea0f7c11d89671ca20dd44b980fd049a208219ccd6d0ee22824506844d08a207fc27c90e713ca04043f441398272033c718815f13da2814500844f07fa0ce45f187c3162904e6067815f13da281409c8c7c87fb2d14a4c4339874a35b43bb89c1131e26f44e68df706a648b42c3892b103e26fc0ff87b510e904e60af89d10a8e05c44ed897718a5033e0678e311ada1dc42028a0116f2282406a813913ae03445c483390d8a27e422b89c88273113422886c709f503560af84a1089a11445a740cf874a057c6b68771080a28042508453089a114422780d50a7615a42b589ed16f228344cc83530d62033c5c492b713ca13e434a86c319e227e44ba83df0476259c728837512e6093407e88211056237445185d30e1a3604372863f07fa269207ec0fd020604e410a895c81ab35b406a8a051bee2af206ac771089a266406a84f513ad2af655e8991019e24b2502c44d09e926be5cf89bb13721d7c4d749f18d6a262a4f6c4a1089a11442b586b909f11dfe4f68a050efe27c24f6c7750eee27b24e4c4b513912fc65f88f38972f114c2288d8b066238aa4bbc4a1004a056c4bb8156941b2e5c3b8876714192d3e5a7856a97f31afc1b5c44d08a213ca19cc36b06712fc65f889f30ece27ba5f8c77d0ed6282a5f6c23b132d2fa62008659293d2e365c68d6c8b0f1144227858697c309cc99a8c3897b74cd41444b55879e009c5aa4bd98d7213ca5ebc453089a1adc2f04bcf879e0a324a7cd6d0942113400d8451004a253c2b58771129a191471886b9176703c427c4ba58946009c1dc4ba189460fcc9d14995876e0a3a4bbc58b1c59195e229844f0cae362211cc977046e08e44ca4b9f973e28343b589f0973f1ddc3b089f2971b1dc448c4a09971a28243be89f08b471afc2d14b9794161d845044b919ada2e343b8876122d2282a5c7c43b07730ee41e4828c971b1dc43bb89ee971324dc3b88928970b128c013933313fe10ea500c44d1a6127fe1f8828e93670d1470245878b0e14324c5c6e91dad199ea178e4b0ccd25fe5f48c0905262ffa4bac98b12fd259e4b389748bef114c22685f692e726cc500496792ce1dc44b949b393fe1dc44d949c9935227243b889ca96f32de45028a030ee226d2503ca070ed21dd45064a07940e1d845024b7996f226e43b689b696f31dec3ba8a0896eb35b448c876d12392dce0b88c9496d712b402b8b69838a40c25b1c50d1219))) (q (q (ReplayFast.packedGroup 6 0x1e3425e425588a6113c12a4159923a033c092890702b20d943c484bc86cb240448b82f307be128c229844f12320d941d1ce510cc50d961af86a5019e1d647df89050732104442088cf0d9905660928ec7019d049648e8453089e39440678125096a16d42dd85af122a0564484424d874648b20acc44d0036113c6b08d491ab23374289846d08de15e40ac8c4283af1284228844f0a1a14440898592824b075c1268203024a03ac1b2836f0946009c5ed412381a6048a1b2c36f266a0dbc251802706ca265421c43658946009c4ff424d824a33720ebc3f10971049625c844f089a049403d8494824b03ac09280cf049a19fc21280210162527c0eb8e12849b03ac092836f019e10bc0eb86850036083c04d80cf085e128c013914483b3114422781130a29075e0678685024a1e741fe842f084a1e2c1b7867f0eb2114c2278e5101d60d940eb81d9072210842a289e113ce24bc4f289830dbe093447384cc8a8b1144227850c83b303ac067867f024a0dbc21281d7004e114434a8e3f03b1108625081d50b2507660678685024a1e741fe842f0f160dbc0fa8759089e03ac250801b004a15142b7858f0b2607641078e57013615a40798bdd129225344a28541084115160678125084a10bc075867f06de075c1b2878b0d0a114c2278e5108a2151428689e113ce27744c189570c9615d46be45458946009c1b780eb0036083c04d933a83af0084a4f80b1222a42f40eb4365819e1a14092879d07fa10943c5836f0cfe03ac250802109fe163c1b2949f016244540ebc1d70a8d0ff6229844d0d461a9435685d913f10d9625080cf024a1e2c27f858f085e1e741b781f50d0a114c2278e5101d6113422883651a3a15141fe90f10d2a37ec9be84f88a8b12842b28d570e0a358a1fec0cf0d0a03ac00d8ed50946009c99d436586ca24e42b8893086cb0d940678759049a232c46a8e69112a0ff44f589f3130a1b7c26643fd819e1d642b885730b4e257c2a2820f12a10d96505857113dd09361b286ce824b07d4067867f08a603ac251802708a2008411482270b0e1e9c20181250ade42f43a3949f0d421a8c12690df26720a22126c0cf0eb209342c489190d9e235444a85a512210496067867f0b0e1e9c11383fd121a3efc0928e128b130d941ae89b6849b24a449b892712460e645254125819e19fc1138fbf03ea09441268e8728760d440928929126e249498f892688831ac43528998824b07d4220844d0972113c092806b0929161e07583770b0e128c5f0458786ee089c11484a3004e161c86f933917b5161e1bb86950db1151e010834f03e6094405944fd8d8a177a266c64b21f1116e12892a28407009c00d8021004a241c900820311e5110606787590fce1fb441688d7245e26dc4d2837d8dca0f741cc837c883b2464482835f0d9a0f741cc87f8881f0944a4682e687fb11442278efc87e301eca4c433f8946113431c813e81d70cfc1f8844d089e4e74227833f123a033c1f889170eb2128c2288f43097a12ec2d7850d121a03ac48986350c3235a2075c07b11e601ac229844d1bf203ac7b289190d461b14485812301a6240a1f8c4a3004e346219fc2e911fa247406783fd1232042434589168213113422786692576232c734833f021201ac9ce433f819e1d64229844f067e092412583f11202245448f8d890c7e43b21fec0cf2422240c47e844d00360084227868b0976125403e8df50d6e0fd611d891287e3114c22782490496240432f891487cf120c098421f8076087a1bac37523510f963048b2687c3069c2dc43c588a223ba1dbc3f707890db61b6861e874b0ad4343437f80be11f21bcc493242d0dd692584b886af149c9894143806a050a1a0c03908b50ce63af86ca864b011c97f430d89262aaa16ec4cb06fd09ae1fb8e24819f1bec067424d861a2fa2123c4ad28d908e62fd85fc843f0a7c4054217806a4d5a0fbc5c7213d050e1528e9081fb4b4499540ed82fa4bd2068c91d019f35b406780d1004e006c010802512321dbc90040d181a212d40768d6d0eda245a076c0cf16ea280a068c4bb00da034407684a108a20084012844f01fa0dbc18b8aff11722d0c22083f507e2257c05b815d267e30ca07ec90901fa2802067ca010286033c0fb82158bee07fe25a81ca83ef0ff425d41ed847225bc4b2823d12c5072e489890908ae242a0a1cd6d004e006c010802503963da403641078392321a068c06d020e12840f680cf043a15ac0fb80d1022f03b448f40d1883a0e4c10e8025019e087c10b83730042161c08b834f048e050c4828e3101a1050e2518027076e0b7483c40d1804a006c07984a102ae07fc4a98925128226440a180d1158107fe012801b01e6026c250815703fe2af410a8547125a25541ab80ff15860f9c6d5421594fa050c47c41ff928a24ec49083e706ae03fc6d58b0483ef0874012801b043e03cc04d84a1042e055c2cc8bdd027107b625e8f69020d073622684510d7213ea0e5c9170ee64802036c06d120d041e03689071ada24643b780ed004e006c0108025240235b43b7813902be1db40fa84a1004a085c10f8157122e23e448f88f30396041c48241cb81fe0fdc6b6876d122e1b941ce83e70cea072c418856f22ce21948728659122a061e126890082732d2c10e88f6820f362c25180270dea0edc678828881db) (ReplayFast.packedGroup 6 0xd7c0fe890b120645b447c86a9119a053440e8905072a0cb40668bcf0375083e03186b5041e24644888d6d01021df4483420f81ca083c03186c11205083e031871f03761ad448c80cd00c61c6c38f87590d7a1a8c040907d06b2233440e82bb065a083c4be839f1361083e11e88fe83ff020448341ef8d4e1b32090c08100c6262c5f840e581ca009c012801b0042480409081591ada075e031845308a21c4a0acc081120e018c3b581399316247a090c081120e018c38f86b51ada040e3be891881cb020403180270036008401280e502823f9c48388f724020804081890306a60e8476b86a30d7e150c485410380c6114c22886c10d410396072808100c6009c00d8021004a08948038905120e23dc900839717f252ec48540eb935a15c44dd40e597ce23da040c0eb0102018c013801b00420094485810303ea04e40728e791c8a0d9c1db88f3019a247c531836d087624643cc920100da04840eb890c81cb04e4031808112161afc075801b004e0084012836b0aba4804072815906862e12072c027004a006c01080630102242c35f810306d61574900853b120607d43ac8785123e01b41cd80e482b304e4031808112161afc0758d6d08760dcc4c589190eca247a09ccba500c5040e031808112161afc08188f701d6006c04d84a3004e0ee42298451027210fa075c01b0206026c040806308a611440758437085a242c47b86bf02731a8425080250dde1c440ad8be681d7018c0ac86bf1316247c075813912210736031844d08a2168a09cc063089a11442d1815881d303a409c41598102242a09cc6bf01a1040e0318081089a114448586bf0ac613ca072c0631ada41f43c9891881a31134228856309f5033e229844f04aa17c2040c08100c6114c013801b08a2008401280cf1ada0344374826b01ca480408189170ef21a8408bc6b51231040e31f80630dd2114c22886550d42245435e86b50d82244c48c89031d0a228487940e580c6034407288f91c1a243408183f7019e43642b786e90102114c22886a10d6a37fc48c40d1819e35b4031891f022e245c3b180d0822f018c229844d022e048e35e862f0bc1045e26880cf01d624440ff8a008213085450040eb9ada018c3b280d18dae2462067c0630f2e03aa036c06d05f50206268806311fa033c135891f0102245c06880eb8f3212f2068c0631ada1d8c72789188103018c135891f062e1e5c7b380811ada280448c81cb0eca12d448840cf91fa018c2518453004e113c0678e510f2e0ee433340cf91fa09545d080cf06de018c25180270f0a2e3a067c4a308a6113c18b830b07450206317868c80f70424679406380c601ec00d8021019e02040688685090619a4075844d0cfe33fc6988d691ad600fc14b8b48819f034408b80cf00c601ec013801b004200943ac88fd123a056448081230f361e1c3ce8bd72402247c483891305ea0d6c35688ff041e04e44758879103a1b7c36a81cd11ed04e619c8139243d07363858d8f0a76242c0e680cd01de48b4481412380f623f40678063123a056448081ef120e0bd447f827d12321a94091420f87320dc20f7c75912322474352807b11fa0d8c36688cb1cd2018c075802700360084012878b0f42247c900833911f201b490c890504fa23fc0f783ab07260e9c47b820f06ce240a0f7c6df0d4a0d8c36688cd10f208dc6c7831d1206242c0f788f682b31d64013801b0042009417789070f161e843ce891f240224641f683630d4a1b3c4658e6906723e9409cc06d11f1045e031868501a104262e98d0c819f03ac226844f19f233d45d7848529322422036c56f0ae20764486406380c601b419f80cf24221e92067c06300da12f4067807b0f120422031c4a3067e018c1e08639076a009425083c302b62d4406780eb022e24740ac88f7198e301c0b18c92822f10bc0684063867e0d9c07580632482390c08b4063867e0d9c07584390696018c1fa40cf80f623f448e80cf0eb20cfc03d825106ce03ac25184a10036008448b826d05ee0fcc47f86770782426c31a8365122609f469086ad120a0e7437288f7027207bc87b8219043a242c47c807d11e615942a0836117a21c1c1328ab911c90dc613e8904821323f448e89170212246219fc377123a033c1fe807b003600841f88081067e120c1d4433f80f6094400d802107e201f41b8924101d60cfc21c83f304d90cfe1e3833e8753006c04d807b07fa1d6412883df0946114c226844f097a1e3458d8b1f123a245c48c8903123e0ea432086df1a8230b444686aa87fb03ac67f43a9923a240c1d488f687eb01ec00d802100fa0fc6a4c84ba87bf17dc1bbc07b11fa0fd448142fb8aea23e212ac4a300360084012844f04ba2ab4330425191fa245c17d890684270f747c0837c82b3245c30e88fe824b114c22692988247033c3ac841d120d01ee09284bb089a113c24a8255089e114409284bd123a033c2d7850d02b2094425d8f430eb203ac226806b00f609cc1a1835106ee0da43d2844107be084c9628f650c2a1d5c31f81231232453c33941239406278c49a8997024627521efc125123a128c31a8d6906cb244c30c891684ab056412880eb1e01094e9a8907c82b3049425181590cca095448e891f1202245c48a875d1cfa23b444f88cf2472244c2fb891920fa240c362825282b3049448e80cf02b2)) (q (ReplayFast.packedGroup 6 0x36a109c399042513ce9dd86348293148c0a488c51d35133e9cb815c899b1f1474544a7830a3c42251c60f1db500be08e802f17550ed61da8e72894306bc3e1447b8c124814135447986ca133a01dc03b03060a4c194823f05260ca43f9446fa4fe06d21dfc3bf148d0cb602b832c88a70ac43048dc528b9114615886091b8a289a227c18b1dcd113628b833e88830e1c65b44398a664eda1f2c52d07c910b6296835e884b182415792a087cb066c1f244218a5a0dda20ec6031f951066307836a882f0fc4682840b19dd105615383872391104e55d815c88230d9c19943e386ca0f8a121c00f04850ff63828eb487ef04745d543f591c20b0c85343bb82fa0eea1f9c6091bb10fc62038f3a87db0b8414443e9a07e03b21f1cdd3067d0f7e158885e87bb0dec9874325864a49a478a43cd811a42b21e1c38905190f061c4828a8037006c7ec43b980362ac21dbc01b15890ed600d87fe8757006c2aa43a980363e9a1d1c01b0da10e8600d91d0822b006c08a4105803604121cfc01b1bb90e7600d847882a7006c0a9439b803640aa1cbc01b0b050e5600d905486ef006c75c4371803640821b6c01b0dd50dae00d90d686cb006c8344363803641121b0c01b1b990d7e00d8dde86b3006c329433f8036129a070c01b01c100a600d80288673006c9e9432d90da3f4218ec6812735091e3078246862f13542a542fb9f463df217ac28d07fe2322179c01b2396149c7978ec4850f0b6400f9385289d09f6156944e84db0b846e2889084d71824513426580363aec8108d8a84bf05ac4a5425987ee1e1486c42559d1a06ac22f8ee884a706147a042518312490a126c609051d08de7b68f6a843b072425881712061086667d8dbd182d085614a9162841f1b0c78b4203a3c24754945830d1b0e387499042018a3e23020ffc1ab219214b40ab41ef855a37f20f6c03308b9055e00d80c5008e055c83b81f11ec63e9a06fc7610ece2b5a06dc0df0006036a0ecc057095a411c001903283af123c9f59420839b29d47fb81f08397006c83c90211c59061e4d992a282b3006c12c825f0051053600d8f3328e61d4a09cc35d159a22fa092c5cd0a9e134423041238a4e2cea090d28b10660c3208bc01b0b52129c77c907e82130e1c0c692cf051d040e246847d282211ea077cb2d04ed03ae1348d0a81d30d4c1264073805a01ca072c2a1145103460bd8b68819f337c6b181c51889020662d8c7680db0d1c784406399be047463b4027868e3e82012c2c3004300e4807401b80360094031810900c6009c0108a0080c7073400d4027804a12d400d4021839607fc0108d6d050e018c35e8138804b00846b6808100c6241c48b80250ef627c448c4025804235b40408907122e1da448f40218036018c22984510eb21e543c181ff00421794012835f004e1b0448b891f0c820f8c52d86a10dba1d0447688cf03de03ba013c01b00c61e0c48f8025004217940ff801b00c61e0c3ca875907c6009c09080e90dce245c481864104a5009e0128759004e240c03688ed119e41f2036c1ff07c600941af80210bca006c03187830f2a1d6448b8641120a1d0483e8bfd0d22232c1cf889b11fe17a413e8186804f07fc1f180250eb2240c1af839517f9009600d80630f222462010c01b00c61e0c3ca80cf1229006e0408907004e006c0108025240201b403181590efa045a036cd6d00c601b4388871d1dad01b6031801b01ca027404d83cf0942009c2288021004a113c90084bd0c662c1c0ec89190eb21e04068890300da41f4377814d11960fec47c85931c4e242c91d8b6281a3039425e80630036026c04e81d90f02247c0408907079e2c1c48c87590c66009c012802124021b0473d80d10e6e23cc48586dd040648d2072c06301ca03ac35a81d71ada1e3c25e40ef824a244a075c027004a006c01092010102241c174806312321df46b680eb12061b044c5868b0f5503ae040890712320d7c3be806320fa235c3db8417108a23e4482814d11ee08041d0841481cb039425e40e9920a245c13e82f3120103960818d6d01d60394031878f0f0207fc07781230102018c250845100da0534113859301d2361448c891f11f2242c107890c80db009c00d8021004a480448c891f120a01b44818adb20f9048e03183cd083103be077806301d6039404084a3004e048c73d8227029a0a32091c0ef00c6114c226812303d9083e1af857681df018c07283cf0d1d034607780d084070f8c4658e6900da1d0a081c0810406241c08189108407018c35a81d683b30f3c72040eb841e03ac0ebc159122103ae6b680eb00c612f43c78918824323fc17c891681d7083c072808100c61b240908d6d0406262c3d581d7042a03ac347897a83af128c5aa40eb841e04846b6820300c6085447f80e5037606dc0a0820f024235b410180810d92018c4c587ab01d61284319898d0e6e4bc436e81d7105e24141ee838083af0d7c47588cd22da075c4d383e30e8615bc2b881d91341075e41f88eb07ba104c1ca81d700da48620ebc99b01de276a075c063131635b404084a11376075c0db8141042a25e4319898d0e6e4bc44ce86dd07d20e0441788eb243215bc0ec80ea842b08545f98cef14b60a946634215852a2fd452d829b19bd048636481208407018c0728081040603a473d8911120e1d6403184a3004e) (ReplayFast.packedGroup 6 0x2ee218ac3150f310386070929a8b5b0684273c27709ce045a2b0d4170405083ea29820e876b1a242b08dd6862b4a547088ea722de3b9487a8315056219a42418291005633cc5a48d00862b43d42db81a522de44ac8618fd31ea20c54114822526de382473a83b50b591e7634290f48f3338443cc479b8b6e51223cccf490f2f12547724795a3ae192a3c9c29519850c7e21b831f216d1d6e0df90308a4b1b8c29246ff99de1bfc6824183854213540c1875a8f23451c69141fb89aa07ea3c7c2a1055229b21c1c2a707063c623b5c42b054e1daa1dcc6c307711e363558a588f170af425147898c1e473a3c3cc79023a3382386d17b037e1c32128c1d104a206241c693428f0b2f7c26a8c168f0335742e08c788eff454c554477d85424c9234bc33f0a5213e434b86c31e791dee2e9862883b70b540ed477999b6097c6644777978a43543e28d97173a3fd45d146db8baa1b6c76c8e7f1fbd0f5e21583d68e3307447bf4545856a1cb40d38544821b3a7488182cb02190f5e153871883e33efc91f872307ad043608681f08e3b30740bf8c768d831f1c3f8931d21890f460c6842b054e0e1c3b583d10d821cbc309871c8eeb06fc10047738c123fe236dc04b1eee4f1c36d477189d2143a283c4e90a0d1dae0c692fc8ed31cec75d43fb86da0fec70c8b1c84a70a941294767856e41cc04f804703691d96299835e8ec71464a3347618c125082394c2ab293919067b887c487a70abc3048563070e0a34011822f04660b9c951834307fe4dac39483d30c7507ee05d803d0a3e059c3208f731f3207ec710475f8ba604fc522475d8cda3cc416188af10323c7a3adc7050ba642343ad884f093a4c023add11f21191d0e0be859d0e850fd633683f48e8f14cca124743838a2c8ca5447418c1e0422399ce95093a094a372c24b0dc91bfe37f87011a111c7e28f8171226e442206bc32902fe035a38ed10f1fcd071e14e81c68e270a7412580928e230a64630470d9b3a421a079d00915f203ca125c7cd04961f122aac5550fa51c2e8e388e08e13060437e8f79042e1f2c24e93828a5f14bc28846ed888a442428f87cf09bd1b2e217812d0dd9123e22386ca86ff123c37b928d0bae0dfc27b4707806e492237ac29110fd1bc63788d1302de327a378c18516e51bbe85080948ddb067c11446eb89063a02374c11d18cd1b9e14190508497205c45a8d9b04951b9614e90aa814f041c05346df87fa3a4c99e46cb8d962382339c4b10cb1185e3e287cb0e12378c30b92588cb300b432c427b84f619ca326d05b1e550dfe262837e81f339fc32680f884a706148dc82528dbb1a64a2c465b838a4bda240c65b09011b6e84d80f88daf17ec82946d58a3205ec2ce84e28da3101c6314681871e1a02326ce1d01e117ae016919289cb166493d420f8886083a1f7c4e51ded092e14e866d0bf60b0c2598a350002373c32788e1210e47cc326824b0bd6014c1f788248d9f047450c46cda10e1b2e3ed84de8d9300e414e932323351b1e2eb86348d7f12cc831431782ce0c5c3f28fce8d771bc43a786f3067d18f601c916320ce0a440af863d25d6487235cc2b503d10f66157860907b1136e26d8ea48d4f1c0435346579566379425345e18a3e195a22dc4a50bc1045e293811688a34f5422843c38c260f0a185c30b08b51ade01e8b5c83d306b40f443bf877e0e4226fc08b09bd0d361a68f5c8d6b1b245ab46af830a2d02355c5d31a611aa68c693e283a7074c9b543a9843602120f9c3a903e51a9e0c28fb68d4b1a5c34d8732821729c40858a728d47456466746959e464e549f7877d15b11a465688ad50eb62b4a1f1c60307c510ee21d82208d1f2c5c5898765161919e633c868f0ef61da456c468f95a21d9c56a40dfa566037c9f88aa08d0f088ca3f82288d030314969815a8cf32a7c55087631549100e20183ff0cc919de0bb86408ceb0474027942c83f32bd46b3413983f204e2339c3a908fd199e027821c8cbf1c04076840b037a4ed41d74619838a05e430c4659809e034220ecf93083911fe23f80b08caf059c0df84b10b3a4c4432ac80310021fc46cd913a8ca713ac544464b8086160a322d1f9146104462d081bf2235016e021811100b519067b98881062d0376194817f01b9187e14f861e8c6701a470e932104e60d1c287461f852a33ba30ed2c506921d4c58d43c3855e0f0a1f6c36d1c6908fe1f682e11dde3a3c6c58ecc81bb08fc06e4451856211440c5809e8c33167c64445fd865a237c0018fc28bef10fc51e43ed8c063a3c15783ec8be30ae4902447b8562407400c847a820f071408345e9806a4dca2f0c6ed0cc90eb602b8fd0870317347e2426784ce0bbc3d783ad076620c437283808bb3120c85845c7881a168410445b9806a05d47e090348b4f14642ce857c8b174b142c545a38b3a2c922c5d4970a721a642ef45898e8a16f2063c0c7018a14e22c3c6e90f061cca2c1c0c5005115e6837833e8103020469945778d7e0db43994349869238bc726431f844a08a435d831e8aeb0a449374571830a34422b5c4ef1ff5107633c841c8a1b132c28645638c12158a1f6c01f07d9158e15791ae8aab0a4442f45478b9a0d022a2ca8d0ad5150e4a3908a89f732bc6b084fb1a3d145615a912489f714cc20a43e5882a06ea1ccccaf07ca347a06dc32902fe))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d4a0f9c12d0c1e16dc0d084211c46088c1b58a6503e523be37d82b521b523b62048aa2906720cc248859688270e1c209458f8b520ce429387c31d1206bc792927706b2227c2c78b2b098a413a475c8c9203111ee464847a83571f0c0d58e8891cf0a7c5c18fc291cb14b419f48df81561f12460c6090899161e15790da86630cc40db42558c060cfc33d8255292e1f940d488c1290e161ca13415982b238ba460c6030cf609542de833f289613a429c870f284d1e0ea50848d0fca180c33d8ee909da175476c85650e4223022dac603067e19eca4b858b0b7a521c3c186348aeb4a2c2498575294219ec30185b49103180c391c585067d16d61cb8b1a8aeb19ec8f088810bb50cc633d86031ba20f3c31a41298cf6180c30e40f98cf6180c8f091d50bb617b42de8723252618d41e58f65237a4dec2ef4099808619ec30191e123aa12442ed8e7f01f204a470d85ed0b7a0cc439180990c6915b630187210b6a4a4c2ba856c91bb028c0f5849126c210fc20b8b35291e2bca46bc6031fa64a7434b83ab27ed22fe34287210b6a15a445f90ba91ab180c19f867b0a4e1b1c5348b1c8d8f131c36348cf8d7a23362e185de9193180c464833e9197180c19f87c31193155c9fb48c5878a175a460cb1b0692436234bc67b0c06187431a4633861a124c7cf863323c10cee0d886030cf6478424891d50bb64d842f68a41087e105c19f83ab0d2e3cf42948ed9067636148738adf170e31ac5f28c552906320a45fc5690ada455c26384f88cb312c45e086591aa122e66a988851aa11b1e8c786c709ed02ae258867b1b36219c055857d057a1cec84e48af8c0619ec1d282b51fda0d1486d86bd2121175e945830d0bae13da455c6fb1bcd228e3018579251521f63829328832b065427345f785d2290c2da83f10bed192e268830c8c5712447d743ff818a064c88983870c56490c1198edf07fe192a2f1c38728ed0c962f1832480db10fc0368ab50cfe1d242d793fd0b2a164c26593ed1f0d20ce88e91d523c24aac2c086518ca245fa23cc67f0b5e11e240fc1bf103d100e0c983870806490a40fc167089621f42e345978972165c25d44038326031430791050806207a094c04302524c6c80492e6848f19fc123426184c220ca450d471061921d6933848d10e9141613b8e1f0a09227e2d485271dfe47b2448c5a911220daa44dd1a3036922568fc8a9923460fc2448d1d50ca2176a440c58106ed21fe167860f1fc6172c6f448798d064aaa419c4930976165ca2442c980920b244199194903b1c1437e881c90eb12e42cbc67f0b7910562cc8f06821f0d84299838706ca10540ae810f0b2d21b602581cc8f2b37948fa446f8922017c3ca43f9808211bc3e142f5855e18248ea8dbb24ae0fe48fe41cf8c120abc1c3856305ea073a430c6691d8d21560af84e68c973d3c325484582464eda3fac30d09d24a2c03b8202874703140c99105070e1fd4889924307460a3a315c3870c55073696c8eb320a203140ca838d09ce07321dcc533077121062688276907f1fcc25d483d85860a5420f482fa8d63e220cdc2a7070e4414252828d00320e2a08bc5330035032e0cd9103021a032c08b410d821a3bd208ac48d020646548eb8465022a13143618ef70a1e45fc2c084b887170a9c062910527320e2c0c98387094a14d41658c65248642a414643c1854e0f0218cc68b06310f96754853307c920b6969917e80372ed400d8772904b367486a481fa55e03ca2b5d2a10ad65292107c48d232a083c23246218ba6188240ed4631a490f361e687d32169206e2418dc087234f5430482b11b8a37f404f9257051a062c1fc8391258a114a1c7c38f1c79092622a813f0a76092240cc5d3211a0a84703480b8c120ac46e28fb284931cd412447ff9e621c1445541d5833a16c40ea853303161cbe8e1944685d717ec94f42498ba628ea0abc2eb0491037614f80dc827306440ab40ff81fe04e21a6c03727d1029e25880a6862f147c18b40db9bee036a1a2c4a528ad08fe33d823e845f08bc8064267868a0d32124c24904cd197e0be865e81bb00d406e46b789aa1ada1b6c36d0e5d19060b8864127bd1fee0c48224863f16ec345831e8ff34ec425284148fa31114259808b0bf61f423f9d4b509711dc608a87708fdb1a149b447e9a6d234123f3c269009e12cc161829514aa479c2418669096d1f962eb84f11eed1f6e22384b30116147c0b893df10aa1f146cd88270c8e396a3e8c86121191ede8688f88820f06f4759810681b738c493280f481af0a7c59b87cd0f9220343f080db146e035a121c5b7097d035e12180d68f1f09a43e840d7806e035a2aec6890aba1dca1fac045092604aa1cec2a5012d0c5618a839d18350a4e203829305f90ed6018804f04d23f821cecc43076a0e745e38cff009e09a441a80311f1235a43ea87bf00de047415890c918e90e760208dc300820ed431f87c3073a06bc6b48cff1a920fd468f43b5876a44ac7c5813f1a3e35a4355878e827b124c6e04105820a04f23dac5b520451ebe0e281bf17dd1eae34592888f4b12348ce45058b5214121ced1e123aa12448eb919d07391e8634585b5092612fa3ccc68915211576249830d0aba12fa18acd5919ba306c9c58f4922de0a44753802b1c220c543cc90f50cd22d241588bd314aa311a3cccc3f14aa) (ReplayFast.packedGroup 6 0x180c5d48bc5178607142ce81770a3202ac1a543dba4e630645fb8c17182a12441ed447b807a021c30188e508f613f45d48bc529062e8a27ec0870c06239427e8cdb19ae321c808929d0f2513f604780870c06239446b833b0933351ca418ca488f7021c30188e50cf6126423d8b988933021c30188e511962fdc60a88d706772a4c19d403d810e00f424c8cdd00ae2c2c6b0449980ae12645d48bc50a0a2f0a24cc49924e62fda24cc0570cf6180c24c912f28061f0c25d833f27ee057c24185170b32445c6ab8cfb164a346a24ccc190f0a41ac60b403d80ae12b401e860301462394619849902d240c224cc0a30c062394619908b0fa61fc41f688cb067e2ea45d1851701750fb660c8bf720f62faa1c0c5990c06071422680aa86971354423887b1ee60e042a842458ea23972105c13f0f19021e69880871ad107566808cdf1ac6082c6b840cf89321ec2043cc75010e033c122937507d9033e04380cf00d609141a584d5183651a48f281d50cfe120c6578d6d1f92147c0b686fd223d0d2e2d88c1b1ab251a40d2834a848b033c0358137048a14ec26a84f50d9e3372122c0870832356208dd08b1b42409c08d9148810f021c63a41c78ed215f2043cd61010e071c7cd8d58838f021c0678c1b1ab2135433a84f519ba126c6b686fd117a1cd455b4087819e00cc04381c709fa466c3e28d9b18e645cc12244fd89fa483c62f44fd98e6315ca4182458842313a0e3c0cf010e13f4019919b0f921efc3e6880d009e0a7401985d304d209140e344fd819e021c27e920f0a92365467e4549a41e108464844fd9ac2033c043804f1b2a2c2c27e408798ea033c0b080870a923582043cee50906021a2a4c03319ba0fdc105848326c235b2105c11d038a49b481f820a82c333fc3f58c1a819f033c0b08bb68a8750cc7454161819e05845e4445180ae2f145858ba882c3033c2288bbb019e2e740b080cf08a2150c5e18549175212548f2454980ae12b49e483711745150e20c8161819e11445dd80cf173a015c0678451007a05845e18bc509aa41ac5d4849b179a1bf49c6854882c3015c0678451178a05843cb8ba882c340d43e987f120f610845d140bb817605840df85428b1f19fc9b484831fe1104e68e8ec1080e21f2067cd31019e31d21ddc4b1038a167428c8a2b2145092663b937518ad033e1248451019e35246b4857707760fb620c8cff053a3c946ac8d6d09aa0fb21ddc5770776023c2c788d9053a00843e282bd1b36422c0de8413067a06040bf8cd90e82346a209c3bb088a35642098d608b1f111467d943119fa06042c743bb8776015c2568039206235840e485f7884232ba209c4d50826405a2c7d017221a104e28c8616877710840b440cf88a209240678d4b02ea0eec2c78d4487770eec20c8d468777520c2108ca4819f092474587cb1bc61f146cd81f50aee00e405190331b42422c15e81bd0bee033c65885330826183c2108d211dba356c62d83bb1ae117de74587c51b36368415e8039206617dc67f8caf0c1e108476e8d59280235b22fbc1751d161f146cd80571616422c0fa80a3186610846ab858f89aa4b922bbc0a30262155e2418dbe849331d41248d6889df358c1c2c371196109262288c1b0aae13bc1c28d5909ea092424d8cdc849313540208cdd168e09221c2d1cb05221f0c0af81f51ab2135427a83850cd219fc44a8576870b12ec25e84830b320e144269347103a065c65745779a0a1bf48408883115a1dea277c5570aee13bc5ef8f4918ad13be2bb80a303ea17dc3e191cb238a06bc6278c5f0b1e30dc0f584ee8bef2f7c2bbc57718363d2466e4577814607d42bb87c3239647140d7858f03d630cc67f84ef83ea17dc2cc8e7723f213ba2bbc60f08420ddc1b58517182a1ebc84587d30fe23abc5f54557a10a306a2a2c4070e0a0eba282c4d520d513be20b8a3c88a32f1c6988d6908a213bc94a8c750ba60a8c7298d5889df31d42e98451027e13bc80b8d5889df22442778cdb0546404427ec421190d13e60e2930489df174c0ba91d5092212e49558a2f0aae1942228cbc7183610ee1378e8887db19c438443dba4aa3e3a1c6c52909f21b0c21243498fca3cdc2768ee90342151436d43218b6e14b4397430980961234a25810323ae1dc20e9c38d03a50b5e31a82d38cf6180c1a4425d8cf6114212cc7210cf60d7c4678344844319ec301863503424d649bf84ef093623341a241278cf6180c0938dd10c6a0c2412c88ba824f367c1ed84950b7609749628e0a81ab16ec2db867b0c0636fc1ed8495024e088406a8dd10c6a0ad41f6857701e903566df83db092a16ec12e92c501a9049e33d8603024e04bc1698663064217bc893425d8b6e19ec30188bb04ba198416b87ad0bda3d9427e80f487b716ec2db919f06d319ec30186970c3a374415a86a5290e2c3c86c434996360d240a643598b6e4f5c39681a726fe18d429492d48697149c282835923050b7616e84cb0a1e36141a3834b0875086e24d84bd068a086c1ed8e5100f909be02087c30c56086c88e41cba41e072a02ec04509261e6c090940b046e04b4767808500ba09cc19f836904de525a47bd295051d116e79a9194851f01148cf820f23c1072e24d915f0d06183c167845b1bd23aec2e581cb051d116e8af868328be0b3c6f4949708b6394419048f39726)) (q (ReplayFast.packedGroup 6 0x34b41c183168777015c2568d6301a2356a0b2ccdd0146059461980ab07760f0624c8d2a87772094845416599ba00cc30a80a3084202ac047816505d20a741dd8339038a34bc6ab9133004205eca00860f0f9a1f1415e8d67106e19fca2a8bc50086100c20943bb9a56351c6a2825f280219fc6a743398dde422c0bd87d31ffa34b20b2c0ab0842059468f8179054a02543e287cb1b36378c6b081c5234a422c6a2416581564a5c67e8cf319ee0a8c5ac40ab877602ac01983391c060d940b28cdf0c0606a4043833e82cb02ac19c83650066380c6de83c10776028ca04806d06ee0f7c0438d4b1962348423c81bf02ca35c21efcd5b010f0ac431b808686730f041dd80ab011630445fb8c15183a2fac22284ad0cf63c940df93f3183e1f4c3eb88050672305c28f816702ca16842e38c0b10be0ad460043c186e202aa1ddc0a3006602ac60d83711c0636f430a83bb19865024036932d199211e4671873511d90eee05180330156306c1b88e031b7a1854a04806d08f2105c30a86ab027e2a720b2c3e9211502ae60d83bb0066059405583df19be28941e043df82ca00cc8f583df0782358a1efc03328120f041edcd5b1a42178465843c18b6a4fda055c0ab0776306c0b28033011634046618cf319fa33dc10c867b144a111425881c5211614642ce8c8f0fa6059c1ef43bb983602ac01981650776333c6978cf31a5a196ca048d108777306c66e8d61014607141dd81eb0c2a1d7a1ddd1eb006505967018032815700cc6de868318322fdc60a80ab183a155c3018057038a12c481a80fb0fa61f5c39d87f1111605942d38c1682cb10b433e8beb1816059496e837b059e1ca2055c0331b7a2fdc60c81c5182a422c0198dbd17ee071425886830fae222c1dd80ab182d0eee3eb888b0fa621240198dbd182212c45fb868308422fac75d873b1bc21054998425f888a097a1d9c6c501ed0e0e33d8d32865b05c402b821d00060cb21acc179191508e62568039088a022c14e919b22961ecc01087c50d66173c15f8853165e11cc2608d810472227474b88270dc6221a18bc59d062d0cee24183258c06151a18bc17b00ae12b4223808b038a146481a85550ddd097e12f93c485df1bf49868f9c84bf219c6cd8a3f0bf20eea100c4dd1d4907fe256805710ad071e93683bb177904e60198047014607fc0c88dbd014204e429b914719d201ac6728033292604fc13a8325198a09a4666870516e104a675d82cf07060f043a940ab8a3216740e340878cf6374471e90da8067021c094839b0066327463380ab0cf6180c1b594691a5a333c374906508f614c2094c0ab009e00cc043860318ce34bc25881291b2a3274472833f1a5a14d429b8675030244346678ef30f9606f46f1820119e629246888f111fba34dc12ec4830fd90806697849b115e34dc7888d10825300cc6978c670156021c608825d199e097c33a8d2c82230474016804f07ee11ec82040ab810e19ec0889469010e04441cd8033193a319c5db867b199e06fc0558035040240cc6968d2b092251ea055c033176e021c088839b01563042088c033010e19ec3018bb718ce34bc1778c1102224aac24d93f721ea04a42cc8d2d1ba218d428c82911155044601982ef182234bc6338087199e071418b81111a590c5e01982ef199e34bc63380870c06239464e85230176235c19d8d2a85df00cc6978087119644bca0187c3087609746968cf31a22057c69585a3199d044628c83db221900f62ce888e806731d404380330cf651a4043803d00660e6c19c811119ba41943f18caa8223120ca508599195e356418b8cdc81a731cc28c8dd7093622bc68f85990d4e31ea019cc75010e180c088803301a6355c22684fc81a714146ac4033807a0444019804f010e19ec30188e502d2419c3e687c50f9220dc6cd8d970f7e125c907824306b2120c8269025118601c42e680d31ba218d414886fb01d605a46ca8fe5191e325c17783b2892f028c61980a7092e32b2088c087022200f412f8cdd1ac219d46ac45499a8e19d46a2425f8146021c30188e5186607ac03581370cf6097c2a488c90be222fc21f858d023a105c571458d8ef2321a2a4ca1117ed097e30188e50cf64b8c68f88eb1832097c5f540ab81560fe201ec03d18e9151e4378ff10522211c2a38dd089e714641edc59d11bd0d2e2ce81c50a32237c899403d810e19ec01e9469007a021c1a583db09e62f0c5e285058a3213f626a85c108f644e2279c0870cf6180c955849b1b3e04a42418dd1052249d44378d4487b719ec87a434b807a021c088c25d183500f6043867b0c0600f41cd811102d20d2c1ed915919b2321c38f88c308f7166424194a087b70e6c74587c50f921f2c6cb87e11bc60f6c5e186b717450f6e1ed8e8b0f96378c3e487e10f8a365c1cd86031ab2170435b8483194a0cfca50858123c10f6e74587c51b3619ec3018ff11b42120c15e94a107030e5c45d434b811e51ec241858d118606c44204111810e00f41cd80ab06960fe45d48bc3174604440df87ef28462f321a5c39b182e3c945f58c1f02222fda055c339010d00f6043867b007a11ec05583db0696456466d8cd919ae1464a1585da869719ec1ed86031d1605d43e287cb1bc60d2c6ab8d4709aa405c2ed85cd0b3213ca1a5c8671b3619ec30183810776176c6a240ab8cf6) (ReplayFast.packedGroup 6 0x410a052c03f1ad100ae01f80330056306c6b48a250352511466e8d591ac232bc2f08d1e81332f145d18bb10bc22f0a039c0f9013100ae01f8021006600ac0398c011a02330c5d68cfd144a06a4a2281c5009e49b42589043191e347c10c87d30fae145c0b382fb0b3a3af440291df0a9900ae0158c1d253a300201fc0210066033401f8039014a07d48cf80ab23361f146cd80f31c2a32bc307836b1ab205c428f80c71ada19fc3a484a30cc20af45e3874922aa4ff40de84771be5031e01c919b0f96378c3e28d9b0f9a22b414e86710dfa3e74751854f178e115c063904c81e702ac0198021007e02948cf8d6101e635640828d6d0072466c3e29107195e183c6cd829d03ea2f1c26d8fe5037a0af408483591a3d041601c919b0f9a22b414e86710dfa1dea079c0ab0066008401f80a5233e358401c919b0f8a366c2108caf22e62f1a055c0a502ca00fa052c03f014a02ac307836b1e4a35b46ac940119b902ae01f8039014a466c3e28d9b015635845e3926d19b902ae01080a505d200cc021805f092201a46da40a599fe183c052836b007e1854010803301461a0c098831d10f23aec6f484831ada1aac09f874d0bde02ac0cd9385241a007c7dc847d09a2142c1a78427065e0c6c13c8aea8157185439a8f271595029601f8039014a330c67e9483191e108467d817b0b3a146412f8fb70cfe10f2052c577007f00cc05480a505d2185401980a30156306ca0485d3027e09d401f80a101e601b47928b6d07e23372079c0a303d630cc5b240a184d22f1a01fc033007e174c1bb80470c2a028c062842103220dc407980a122ea4abc97c82810b06041402693c709a211744238d9b1ac240d409c8ba8815700840158c1a814b33fc039c0331b7a306a015c1ab1065008e1348072804334c40558021014a00e4011821b005608e46a58ca5177619ec02781f309063f720f9c24326ee07ca015c0230042029401980a3005635a210dc023015600e401080a50066028c6b4802b047232945dd8cf7009e086a11cc0231ad219ec05583250906367a015c3770c1e19ec015869b0de6521a011c0ab004202940198023062e0a7446c87cd0f8a1f2c4568d9b1bc608e46528bbb22e6351c2d68d4502e2147c446848327fa0bbc6a7423981560c5c46c87c51b36008c3078021014a18fc02b8caf1fa235842d8821d0cd2144c11c421d9e0e3fc2011cd49014a02ac3078021006618fc0518317053a23643e687c50f9622b42c78de3004635646578d6d02e2147c19c421ba55a483c0f9cd47043a3512063cc3d297d00ae1bb8043025a008ca349497018e086c079402386ee0684021812d03e6008c804915a804300cc052802108420da40558e15005635146958d4b1a8e33dc33d83d91a2e0a640f2849b1a9d00ae01980a5004210841b480ab018a062470a819d067634b46998d2f0706180c19f802b07b234444bf80930cae1f1469b825d1fe100ae015802d01e604b45db433b8066029421080ab1c2a0e041ce83c10cf60c94242938f07b22ec414c833a87830e7401080ab1b8e2f221cec033014a10840628189008604b40798376870333fc1b4c021014a00cc9078d691c2a126c1b44021804235221acd141030a1baa010c0211a610d2e69680c50312010c32e812d037a03cc37791050ae1008605580a50066385431f84210c1e0c5c14e88d900421f1415e8d9b211606f432e81091ab20cec11c866910dd0cee2418485272245045d881e51b4d0c5e05580a502cb4dd467f40ab80660294054c19d1835029605581650152029418b8d2b1a96335c65280390cf63c940df816322f6353c3e58805072a351428f85a10b8e03b47db8cf711de345a18bc31719be333c6438f2519c60cec9068cd90a3e00e433d832520ce120c3e594a11bc6166497686a70df6161c664433b8cf60ceca3d4317862e34cc64e81d9072a34b218bc039206632c4301867b064a120ca50947b241a419c3e28d9b1b420af41c040a58152059405583171a56335c65281bf22f61f143e58d9b1b2e378c20c8d4508964ebc6a780070cfe1e2c0524317862e337219cc6710dfa3e749868238862f106418b8d2d03b2327218bc039206632ba054c165073635a466e80330842059429980c5073602ac0548d2b1a8a44cc3e687cb106e20149d58d17054a197c6a7867f0b5e1d247d685930226144434c869d0e6e1ea43d183730db102a605580330842059429980a91a5a44146888705054a34440558033084234b40bd81650a6603141cd833923ea06f43e687cb258e20dc402837b0cbe0ebc69b840508f102a601984210a66031488280a9053a236419c87cd037a20dc9638ea906f6057c6ac85451a3d02a601985330072441402b84ad1a3e05e4152839d20621f343e287cb037a20dc6cd88531bc64b1c054837b06b20c5c38283af03fa2cfc39985510c86115c2394317814633ec6af813109064ff20b2c16519b9029e2588039014e40c43e9920b0f8e2124664872d0c7905960b280ab01460d2c61983c121161f4c3e383f7241a419c18b43f7814630cc84587d7100a1f4c3e3803307d234cc6978383193a058c2fe829103d24f8468886191a6d0fa68bd906722c632c490582910cf607a464b434b82ca02ac21083e91a56352c6a3834b1a890fa618b803907760f7e33d8d5904be358218bcd331a5e))) (q (q (ReplayFast.packedGroup 6 0x33a074c0d50066033ca0b8bc6819f03540198615039601745e380130066185406a81cb00ba43543e487bf0f8a366c3e688ad01d2023c016812901424524241914101e60af46ac8fe5019e359a079d45f01e6049c0824129806603540e58cfe81d3004c019861501aa072c02e842101d251343bb90d50f8a366c09440e9a1aa1f146cd80e9025332bc8b98d6081d32f145dd83ad1745035601980130c1e04a49f383610272052c7928d5901d2330c06a8c8e81d309d4906808f0c2a0a740508a4d14420aec1de83cf079606cc1e38a5114ba293c0668a5306fa48c4074414b802600cc09481390c1e4f9c1b0920d0c2a4294945849303fa17349fe829d012a1f344568d591f3a338c65a81d91a9d04e630782cf0d06198c3328397096e123443f85cb04ca3ab2094c033002604a409c814b03e621d42cb80a1090643543e287c91b361efc01b9149178a2ea49d28bba829704e400981290066517c047860f0c2a01149458493061a048411b84d1024e13c4a4b83a3057638647d88d590d5e33244428d1c8273004c09486150066028c21081eb186604e413a8a39014233fa09cc42128be023c8528493061a3b242869361024e154c2ac92650ab6481c16f8afb15ee2bf4799876f03f104a6019945f0a2e004c3078f9f0d0637a42f2808701be04a468f825321aa16643e284b71b36214c4338483091a11cc66b81c71a8d04a6043945f0d063aec3799385252e21fc00c845a81bf2f0c412806c810f1a0c75d8de90c1e0b3c21080871b163b7c61c8ead0ca617d400c9194810f1a0c307887f025212349b0406d9aae49b466c40138c1e1854019808701be4f9c60d80490fd6058413a80a1002651a45a3809b0cfe0fec10a401382c2021c05180330c1e037c60d80a10fd609d41b093e70c2a004c03684790e6a05645b784171992102467140138272013c0a5816118361fac01980df0c1e0d849f380870c2a502415682c904ea028414b89610062086c6438c5719ae12b4009421b810e306c3f582ad04ea502409b816101420a5c57281390433047463a41398296021c0b080df0c1e0d845d48139103e2e8a0a5c03301be048e30793e71ab1037e04386150066037c60d80490fd6048c0a58b470136126c1fd82750142085652e81598c2a3c9ca208d5e8297358409187eb014605640f58c3304ea02840a582ad052e2d7a0acc123228e052e6ac8cdd0cb6347a091c7eb19fd00f625881c5007a49b206fc033010e037c0918c1b009209d475380a10842028c0f58c331471048e0438cff01bf1084019945f0a2e028c167920f0fd61a0c6198c1917ee2fac5cc8de924a61f4c3f8907b02962f7c025944d02b23ba2043c60f006608549f3861501460864174945f2516124c186805d06c2145c2e686c302464ff4268945106da021c8d19449097601b42cc83970cd2037c6718d5f0dbe3492043cbf7182e2fac60f829702ce021a10cc60f27ce3e7ca2f90a52516124c18683c506ca300467b86c327fa1a848d194490f860fec37f85c30b0208c210ac61500660854174945f214a4a2c186805d0d8613442638261183230545fb8057206a1f4c75e87f10432305c27b91a50b3a4c1c60583ff17d5086613084211d920fb45ef42159f3e300402e826083fb330c67d8cf703b2323a0f9ccc3175a33f43398cfa8323064466141ab973a11445dd419199f6221467e4165973a150c5dd405da82e017209cc033179a4ff4241824706f100be62f8cfd198600bc5d641058c1e0412092d0d50f9a1f2c4568de3024a18a2093cda304663b8a082c2891d5a0aec1c483871e6903e62e1878881e7517c307846308c200645ca86dd05123ab49aa8538819f0a74067841e81ab341428f817b0b421bf49af8fb710f6000c6cb93ae818f02ac15a8dd08157180c2bc40a5836a2bba043d309210101ce1bd81fd075d017e0b18ef2807f0d9404340339a620086015803f0b62029495694a1090601cc010804f1fba33fa010c033004200ac8cf8bc6807f0084019802b233e00fc039805f007202a65e38d61195e199c6ac40a78146206c098405f8066008401580a50312017c039803f0cf6467c67f8bc71ac2356402790131fba1f2c2418de307b2450468f84a71ad9017e02f8dd680e700cc054802a80bf049c06a403f8042029433d8033005606740d085b70486120c60d856d04421c5439382591ba20a448a584d10ace14a41a285ed0d4100ae015803f00be029466e839b241a023c6cf93f71102120c81285cd0662127c657405f883200fe66e803f0056017c03983df0107337c5e48d630ce6356a039c02b00be00fc21080690cf601cc0518c331752336c02780a680e700fc01580330842017c1f487c51b3601cca418d6080e732b49368ba280d3337c6b194831961017e015808f004200cc021849123c202ac17480c701e601cc02f81b70a12469c821405f80d2017c82185350a1e36141a38273010503ce063802b0156108454980f319b608546439181199103ce0518033007e1084619802109224d8405582e9018e2a4ca5085990056023c1f488dd082e1f2c0af8ec2818f008401f91e109fe12440158cdf1ac6520c8448cb10842356a055c021007e478427f8491005602ac94e8cc319fa520c8448c8f166633ea055c021092236fc680402b804200cc0158c1b1c060d9405281a9010e) (ReplayFast.packedGroup 6 0x8843e28d9b004e12b481981c3196608d406e8156846b0e546b74027804e3552117ce8b04421f146cd802308aa00ac117856f038a422c45c422f846e08c41108e8b0f8a366c0118455005600d4117908b037a40cc11a422f9aaa08bc45c4235804611540158e8b0f9205d47dc82c1057a1f843e28d9b088a0334047808b095a015c0e18cb3046a02e406e824302af35fc2b18d1c81bb1f243f087cd106e2034194815701b9090e7548533099d08de8698237053a2d640118455005608846b284d5046e008c22a802b04423574268904f11b61bec241845728f619a436442398912116211bc02308aa00ac1108d4c8463088474587c51b36008c22a802b1b423532117c609072a0d8465487751aa108863868e8b0f8a366ca5488e10f9a22b48308d4b194a1d946a341d38cd63d6a0c6d06720621f140de8d9b1f2a1fe20acc5fb0546434c2e98de10912135426c821f0c46189c42d866b0dc6231a092c59d0a3207143b186492145046e0ba80350eb50426a3c824c804f0e546a94023804e013c01a81250212033c011811b1aba2a2c67d411b804e44343e28d9b00460424067817e8047042406781d3024a008c9b6811b030244343e58de302b235cca5991e51ac9056609281d30212008c9b6811b221a1f1430a85fb031a0f448f2873502b2359c48d8a3e831b18540a183d11a3d046e06786151aba357c0a183d11a3504260928d590236009c88687c51b36074c0928023009e03340848d63043635942598dcf1cb633f415e936d031a1a245da8729071e1dca10dc0330cf6180c19f85790d8e1182084c027221a1f146cd87cb1bc6074c011821b1fca0af492981bd044234047c48d6f2282183c6b88109094e3482110d253037a367c3f682211ae6129c5248d228443494c0de804f1b9e34142538a491a3d086e88687cb1bc606040e9812500464db46e08d711da21bec3b58f2683a7008c8f281d2842f00cc6808c8f19e633ec3768d0283a70494013806b006a02a20e5cd63031f4dd4697417f99fe3e246b541619d06494c2598d64824b008c772411b80464792029cd030cf63402011c027006a120c0118053091a35246b480cf1ad617ec08d8d59024a05a465780911b2a1f1484c8d60824b014c24180231ad2033c6b5848d1a9217ec08d8d59004e0584256806b019a063c19083d7037a347c0bf8ef280a7014c698411b888e009c0fa8035221a1f6c3e287c91b3628fc3df811a81f7123467b40538046049424180a302620582011c483004e013c0668053004600cc69a878125b63f74681402380a6120c2468023255a03ec0e58d4c81f74ab4344802700d635ac301849b11e6053407d4023804e352467f8d6b0cf6180c01140538906009c01a80530f1e33fa029c4b30d12009c027806b0c120aac11792c3057a396c3e987d50f8e1efc74f826325622cdc68f4027804e2f1c0a580530975071e3f691e5038e18540fa82c303a6219491091011c8e41e453d8a831502210c53c41d38fda071c16184bf0146474c6b6866f0cf229fc185943e80a72f1c02981d3004e34c4085c7ed23a61a248f281c7251618c43178cff058635b414a8a612442042a0e9c053178e35ac0e3d481006506363448514824f060458c4055a19e1e9a029c055019e049c0298027179634d42499417061a15840c68d6509a2493c6a68ee51a06357414e81810a322a9c27185730ddd01560138bc91a66124c02a4127804e2f1c0b081270297124c6984053804e120c0a58053024f35a40c68d310bf64a2c2e6830d019a0484121812707ea19a494188991a3d06360c68d6f1f3e34ca0c6c0cf1a6a3b94066812080a7052c2418027006a0334772805300aa033c6ae8d031a6a06048cd829d2516505c186828f0f8a1f2c3618d6509a213dca298443249e35348838de30a3213243778cb30a96074c3ab833480ab3b946ad8d33282e0c3425c8d6309a21392029c0270906052c77280531ab634cc680828f0e16352a029c48300a619a4336866b0fd1014e2fd8027006a03340298cfb19e608548da928b061a0a3c0e38d1f0d8613dc0c685e280a70b0c8cd829d15161f343e2805500a6015c40b8d9b090e47cc18190871592216210accf3282e33f20fccd4b21a223820e3ccf7191e111c178414b89063b940a5418791c62cc20a5c483030e052c5e486e51759061e5e1936d02962f242fd8bcd0cd60a8c10b414b9792033c5e54027978e04940a5802702c335a43728cfe804f33fc051845500420584304818723c2124417a917f0fda479425c84cb05ba143c01383a8830f35640c081f91a91058622a8021019a028c94a85b702c20e5410a818f254e22fc7388e47038e33fc1618695030e106a10ac169042a33dc6a3900b194908560b48cff03f34f3c47041c79a0a2c440128d4e82c316dc22a80cd0e5a069c9eb838d0ad1052e09280a307ce12cc04581290d124ab425f82430b3235846ac851903021bd4a1e4129a6ea35a2092c455004235aa091cf311d260ff2082c2f905ee0bb45768ae704e22ba2074c0cf01062f145d48bc3006e071427990c4810f021c01940cf8066183c009945f0a2e03540fa80cf06c204e4a0b82a321aa1f343e287c9102e365c3df80e9009e00b467f80a100de452424193770cd20c0418382c1057e0d740828caf02e247bc09286fd0e0a1772082c0330246)) (q (ReplayFast.packedGroup 6 0x123443a808781aa4d848ce80871b3e07545e44009804e03348f08491001200cc85286f706fe528426285a90c65002606c80270922467407480bd01c603640358b8b1ad6358474587c910961f146cd87cd115a1f3c222802708d62c2ca548009043e347c053802301463404065806881d335ac013929d017a038c74587c51b36036405191d905ea145c296861f273e323ca54870d197d038e01382031a61036605e802723c213fc24880d91ab21dd48449017171635843b08cae81b3033401380e301b234b2071c37f2149036601380bd23c213fc2488775211234c46b08caf03ae429206bc4b3107a330a013c027017b008c66e402b9f3e00ca013c02700ae3522013c0d901ae02f401380e9045e00ac01180cd1a3e038c0a18b0b03561e846b340e38056035c05e8027045e2c2c5e2855d1ac5036601380d9014600ac01180ca81b303a4259811b017a2c2c65640d7823a013c05e802701d212cc015822f02ea008c0518fd51de6120c61980cb01ae347a05ec02702ae461c11780270056503c2d4852701d200d40668bbb20662e8c05e947b0906059205ec02301461a243458bc9179a050c0658d1e804f009c6ac407787ca32aa013c1910ade03a4259822f004e05d401a90c50f8a1f243e78d9b10a61efc3f081c3021e015c6d082c5058e01dc08e806f017a146c28e80d9026a0d5441588770a0211d419593c281b3147428d811d09ae14f4a55835b105621dc34985010bce11d205ec2c7058a12cc02b8447011621a430085ff0c8e11d405e84d309ae36c205ec035026a03640938355017a1ac441140778ade088401a90c50f8a366c6d082c5211601dc08f80e310b2122a03bc035218a1f14118808b0f9a22b43e787750966090c268830d08c2173403b849d0a2e14fc19f860910c62f2203bc44710a221a42fc8361078a01dc5d342438ade088401a90c50f8a214c25980570116111c6cd8da103861f2c40287c90fc21f3c0ba813501b202f4121812710d21b8435885ff0c8e221c85984748487366c6d082c7058a214c2598057088e070c2b7849d0a3a090c23a84ff0a0244f443b859910560d4c10642438bce122c42c8821064e1ee2110c035218a1f146cd8da1058e0b1442984b300ae022c22381c30f9e11c423986470bce21a428d851d0a0221c443b8887044220aa118c483092642c45e3410f845e00ac066810f009e090c5dd410f806a1dd40c880e9096608bc01581750046033481881bd048605d4066808f1776329409b811d0a66043c1b093b70376347c3a382831a960a9456e419181d200d40c88231218a1f146a3812590ce366c2598124846335140c8c0e900ae06445858d56832300d402b84b301a23582088c5fb054a372a074c02b045e00d41188245032212b402b80e91aba03446b240e982ea008c01a80d51f3e03a41dd81111ac106461228231045e00ac01181911f3e15240744245845e00ac09c8d6a848704f40904231845e008c01a82310486091c8198d6b0b52149c06a919d090609145e4839b1745091e2938d4d01aa522c6a54243846200ac0ba80870486354c5e084b1038a3bca121c08700ae2c2c6b24231845e00ac0ba8035281e3e7c6b28b6b1a9908be0138d308443047c26b8327026906466a988b90c961962015c22f005600d41218191044208c46a29033195508c601a90c50eea1f1419b8ca4844335743ba8cb2832308c411781911a9a015c58587651ac90646121802b032208846a2419184860b0c1188027006a43143e28d9b1b4234ac21c8190848708c4117802b004600d46818cf719f607f4259805701a208e63b28cfc846333fc117802b006a08c411acd4d0e26352a118c03500ae08c45458d6a846335bc6ad88e11b3a4312117c02b004600d406a822f1a9640cc1c283ba845f00cc0158175004603340478603045e08c411a88c5019a06cc81d8237823a2f1a11ac1b3014630cc0f58a1e846300cc0118603019a0d8419f85350bae04dc050827527a203a2117c603006607f4451836103e500ae01a802b045e180c472823119ee40cc6474231805608bc30188e50cf600cc1188ca5037e19eca2f8a910a2e187c44b4231806a015c8198395152232b464b82990b7108be015802301aa00d46a59033084232c2015c22f005633fc110819182ea00d46a38191295108be67f802b006a088438983951a9508860ba803511c206463e987c7249100ae67f81750056353411087c5032100ae0158cff006a35346b28d7300ae40cc2dc8cb305321ed4691402b99fe35340ba8057005606443e28d650443055c84c4191806a4922015c4f9207e40d2013c027005633fa0acc13102af120c8ce402b9a9200ac02b8b0b014604c4084c483233a3582015c02b1ab22e2c80b40dd8472173c2e8851b0a3a2172053c15909bd00ae013802b014e33ea015d0170b9a00ac5da85c10906464468285a11182528a015d0170b9a13540118bb50321009e74587c51b36008c22a802b006a088411b80dd09aa08bc0138d791aa235d4819860906c232f2013c02308aa00ac74587c51b36088411b822f04620af43e68837006a009c819908b037a35bc0ba839502123304203815682130e5466082950a5a055c1ee810881bb088474587c51b36008c22a802b01ba08be0e2908b1a99037611781751d1600d411b823105820af401184550056) (ReplayFast.packedGroup 6 0x6f420280ab010e19b414e88148157020c0198d351a5a0014667800918ce06842db812d0452101411181bd058612c43ce82951a6e19bc8fb4083800a15bc004928b0b9a020c51a80870152315c7648cd88153124c08581c681074a2c24980831d92357466c80cf11ee45041698086810731c43cd8c56800b15bc00481f5000a02a406780330106124c945830d0cf6180ca5085d509a22214055880f18e102ae186928b1d9213a42de8f7b0c661d1458d40a9801234d463c830d1d9213444428d5c8107002469988a1010d0016041829529521f6445a88170fa6229c3e382c3038a12c400491f5010e19b451a919b227e3c7c32782eb254a0014356873f0b7e1484366408798ee34cc7648d5a810752a43e987c7052a47d4383816300e705e41cc8d5880db00b402780090f7a1f4c9fd40678ba6044201ac5192259008e5e380230c7e00d402f807300ce01b46b08e8d090612cc016804f00123a94a5f87c50f92366c3df9035187a4522036c04f1a5e3a943e28d9b02c23f440de8eb31939019e0398067004600d402f802d009e12cc0368d331a5e34b45458ea50a3203448c4841f19e61f3c26f8ccf193a0af49cc81891a22061447a406d80e6019c011805f1ad200b4027863f01162a2c75287cd0f8a22b46cd8161037a35847e890350106021c655806d1a8a41d47c140878bf6022c9c392611a9e33dc6528cd70b7610dc3fd40838c7e0c22039c067054635a2033c0351a6200b402f8d61011e028c0338087277e21b468f8caf166a239a033c023005a017c6b0806709061e3c67f834900e6020a033c05f1d1a020c033808799ba19cc6ac4083805a02a2033c04b08c613a4a4284650baa1f940c4868080bf002463a4035805a013c01184b30c7e0024051803500be31cc63880d12312313c0338c5f15160b0c63b841f07a61c42033c009005a4624627851908aa0924344877307b21bec63081851d0210547db405f804612cc41e8cff1ac2019c01a808300be008c31f8bb50b9a021c65591730fa6212440d8340810f2ed415586090d1200b48c48087033e10ac95883a503e24ad433c8cb4810f2ed430482ab0d1218e435e84551fe609aa041c06700be00d4039c0c503123f9c15586090d122ed418f8639026638f2033c05f006a008c25980a300e6019c0418cd902f2066c68d4083805a013c25980d100d1019e25990671de6019c3e281c50bf2366c66c8fe51d022ed41558689057a121431c8fdb19ae1af4119882c80e7028c619920d1de5017e01a80230966017c03980830bf64dd49068066810700b46ad9189196101ce0948023006a017c25980830bf6019c034867301bd01a60518cd9030a066c68f4067888a419c77987c5038a28fc66c405f814604c422a84450966022c6ab8d63039617ec66d9415218e05ec65687cd0f8a1f2c77980c5033622b441b88271bc606f468e851702220a94382815d08ae01cc2a8403588aa008c2598009014600d463987b719fa019c0e58a8f0262336c6a38483274232b4619805e80cf00d401187b719fa002463984b301464b6c3448cdb0d7234740bc8ef3037a3acc6194035804612cc41e8067037a07240e28069020e3acc6479375006901a60048c5f18ae4b6c1244067804612cc004808f09b63bcc0338c5f00d2318415281790e3a4b6c62b40698012028c3cc8c7726ea04349034067804618fc0b087d309b60a7c68f808709b60a4403381e90d1233fa033c4b31de6057c26d80a301562a3c0988483017a01a46a58067145902f615184da810f21241488087025202ae1518d00810f16dc9eb84d10ad617340f6403599624b6c6474023978e35ac0048c75006a01dc0198087005a008c054408780ee180c4728d59006600d403b867b0c060cfc29a8537010e02aca428dd10906123414882011a91021e03b8603067e14dc29a88e5005a013c004821b01a6120c7ee8c5e80ef033c6b44035819e35a403b8d9f090600d40f9804f1fb901de301803300ee0cfc28b80350cf600240638d1f015618d437d80870f8a1f2c6cd8de300da06142a784d1014f3ddc63a4087853e50d48d08cd880ef00b405480358c0619ec019926727ee3d0c1d582d6804f1f1480940238b6e1e0a00bd0c5024a1f12004c0bd02ea002425881c51de6029a004c017010e02f4004802708d6028c0118bb717962f142228e8b0f921f3c4258077175a032c5e4813109be120c01a919d178500d601a84d501ba405a065c009004601dc5d68017176e2f140138bb52552173480b8bc280ef021c05e80170012008c5db8e8b178a2f2c013870d04962e8c3b08bc88047021c05e80231d1636740bf40238046013c05e81091fa9008e00b8d3100ee1f146cd8087017a013c6cb9039019a005c27a811d0012008c09b8175006a023c6ac8d6b195e1354259818d03762b8203bce8b0179005e00b8d61014e013c58580bc802f009c3d28087017a029c08e81750012009c01180cd011e005c24680a32076499c25c81b3037616bc1e9868c802f02f426680bd230a009c2468319010e0334081820f002e021c0538d6d00ee12cc6b540779b3602f40278d97207215bc08e80cd004605d40478e831cb606f415e80770b42083420584fa814f00245e34087814e008c00480270066123404380cb0736356466e8775195d032e06a8d68814f008c00480270066)))) (q (q (q (ReplayFast.packedGroup 6 0x501c6584025805a013c00b8001000a008c00d84b30c7e002404585fb1516317c70a8c8f042e4f7c320851f00961f141bd88511b3603ec67b8e5b08c6141c8eb82bd09e23c7200bc01b00020172002c01b00020094029801700ae001402ecbc31ab62d3467d40578036000406b8ba8800b006c0008005179220bc6804005803600040028bb719e6092c8634005803617ec0bd84b30002008c004808b088a00e489987cd0f8a1f2441b8d9b104e1efc28b802b009e3bcc7c48e5b037a085c16292c71e8a0dec68f82a3000a1c1402b402b803600041258bac802f00940298001003612cc011801717522f245e18bb70bf644cca0a87cd174622b49d5802a802f00940298001004601746968cd91ab6005c0bc920d2756347a00bc01b0bf6111402784b30002008c2b7808b20ce005c3e687c50f9e32ac4568d9b104e4eac72d8d1f0546174c869902f0c4e130c11687030a49017601280530002006c259802300ba337c66785fb282a321c9d580691a3e419c6c9806680bb35a400d85fb0966431c3e2800102f63bcc0df87c910961f34456802500a6008c04580a300ba347c0cd82a7193a1114413806f0b9a07b41518db680df17ec01382a30ba6434c2d78b770a82189a02ec01b0966431c3e28d9b1cb60b140bd8ef3037e06f43e487bf0f9a20dc456802d009e00040118009000a1c14152805706f64b1c0338c9c80af0ebc1d880ff047601ba029c001003612cc0048b9d18ce315c6388c77009e00b4222913302f617ec12583cd0f9a317c62788ad031a00ae0338d1e804b002463a8025005633fc041801a80570004011801b0c7e12343f99266804b0084012804b003618fc08a402799560d3465a4025804a4834016804f003612cc8188cdd037e32ba012c0010046006c2598533004a347c6b482a51d4a1f343e288ad1b36214c9c98e83037a35b42d783190b22120c27f910b1a91009602580a30715006e00080231ad600cc09c8d6b0066033c0008023003600946808053073649dc93381fc804b00846b580330002008c00d8f25019e00240128cdf1ae2031c1b88731196248346ad81bf218e38dc2e340258002006c0118d6b0066367c9fb839b091a16a466e8d49195e07646ac402180022f1a00dc0011ad600cc06780230b62006c5e48bad0cf6180ca508379043a009a00dc01b1ab200040118d6b0066002479b8c74803735ac0678d69005a35ac000802300660dc42d8867b0c0652842468d49195e0874a094005854a4ffc0884001800a00040158d6a800b017c000801b000a4a2c18684f1281a04b4249808526da1b4c03f8ecf282e3b24021863f02563d5c09e82cb25062e5439a82890e9e0c4c5c38d6c800b0014698401b80be010c002863f1a623374945830d1d92299c26884f11ab23524a0681d9110a01746574005807212cc00080a3000a050400d903322f61f146cd8d970c0a008424c81591a89008625980050036058c00b804d0002115431f929d092247545c5813f1b7628bc070805e80373374000937500364b6c6b4401b80024dd402f8d69025a00140a0845500021a245da82ab0c121dcc7b292c503ee43ac0cf8fb2802f00e43ad40058036005c0028057004240d465787651ac100863e987c720ce44cc039401b80be010c00b81f50002023c0518d69195e066c0e68b8b1672347c6ac90af0221005e0048c7519ba00049ba8d69195e1154474800125b63d945da4005800a1154000800918da329400b8cd70cba06249ba8f5f1f9a352c3448da8802f00040048c6d008600e405181f50336073468f8d451566005c3e68d47115a14cc0338d4b0d12006a002c05f0c7e11bc657400199fe000422a80211ad60004012870d195e001401290130f8a366c30494a900bb0d846b0402599ba017c8cf8082800b000422a80211ad601740008cff007211540108005046a0a540124005800a1154010919f19be1c342378cb0800b0b0c259803908aa008414e8005004a17948ea823480bb000401c8009018e31dc3898c5e800b236445b82ea8003001400080bd09260174a0b8d65019e367c6b1405d80120014000805d017a4a2c18686c3010e17540558c7907c631ca055c30d1d9213a405585750cf6180c24994a12516175431985bd20da1d14a4340aba9123592043c0bd001202ac04380c6817b00cc69a40ab99be033c6704087861a13a404380a9819e35aa043d28b061a1b0c2498009052a35bc0438d6306c605ec8fa93fd19621f2c6b881bf100a171a02eccfd19e6317c68180cf29123402000c0050012000402e8cfd19e6317c661928b061a3b242748cfb291234042fd94610772323a02ec00500ba34c400484930152211463940a98c7e1fd4041d0130f8a0cdc6a4405d80ba4a2c2e68a351ad10176699824b21a900060028009042a01740418001146a098c2e6928b18ce04b40a58084810734cca0b8d6280bb02a4698400599fe15bc00280830a7602ac05e805d0189031e63c80cf18ed017602e84931b3e35aa062d28b061a1b0c249800918ae338427480cf0c16337c33d94a1290a18cc2c48b1a817b001466e80ab0ade18fc101928b0b9a28d405481f88157020c28c853b000a002404780a30066319c6678d35233e34ac196848f193a34cc0c481cf12fe0d2a041c0050012020c0198c671a5a333c69a81a10b6e04b416182230452) (ReplayFast.packedGroup 6 0x9a468387bd0f7618243f88d9b06c240e46594021800a001c0018bcb009e31e408e80231ade008468182691a0e1ef43dd87df0fe220244248d9b252240e405e8cb3009200ec3c84021800600140038bcb18f204740fa8137004614ec7c584f5017a135450c4007804649cc011800323961f0c0038021004a348c63c853b1ade060c09080bc804b14ec01994810241008615c81971962033c6594007804610ec001800503ea14ec00081410a3e0fe406380bb1a9a004c6a54003800a07d4011853b004205040018dbd000e1f0c15981b4800f00840028007004a14ec0118021028200140fa80031b7a204463b80810fba2f22012c53b004600840a0800503ea000c3b3907320320adc3448019275a18243b9861b0519000e0028021037e059c28f8141096618fc0fa80230146001c32a8025000634045d6804f0d7e4f2482382fb0fa6317c05c837b1d7a011c0d48d1f01da34143428609056209aca4e825b252608cc17386fb0e361c3c1a191750d4248a41e280f719fa13442ce8550800700140018021037e421c3ec88170586009405082928007008c002802102ce12cc28f81bf0caa171c84387d30fe23abc02b805d028a000c00780b9239a0dec4048025028218fc0fa80a317623184692826914aa011c342848307e64644158949d04b617340f5840f254609045b382f916c101760d4801b18f5015e010851f000a06fc84387d30fe23abc0128007004631dc5e4806728123482012c4b30042147c00281bf02ce19540038141004614ec02b82c3210e171c3e987d90fe2205c75780251ae231dca048d2107b647c44308d6280af008c0028021000e49cc680402180ae017464780210046289402e805700da01a45d6406d804a0082034c00500ae017462f8c8f004219d411c405d8042008c6de912f1f8e017429d84f5000a07d409b8c4f1746327408e879f1431017601080231b7a14ec7e384f5225e1a2415b8ecb1a3e014c02e8bb7150e2e7202ec0231b7a001410c8005009e008c6de82b70d123b2c029901902be07d4897813720e2285c50a823d074e0ca450d8a1d18e618b41b04053a3820ccc1b38322804301746b480230042451c68f402180420e4c02940218bf600140118ecb1a3e01a401080231b7a31cc0c18f8b1a5d01a61508705000a008c6de80090a763e2ca4a873500d2319c2e982a9027e2df2034c2a10e0a060c1948d371072234a02ec057000a07d4011853b191e32c46de8811189e32743cf92910fa2213c28c88ad195a1884a4a8cb480af0014011805700ba32c43ae8835192e468c5d1405d80ae008c02e8067228e20d469040679f121f6440b82c3000a017e134829280bb015c0028023228e01745e4875d17610176011914700ae0b0c00291cb23d6347c20387430eba358c63b8361065209fc53b841114f5015e011805700ba0ba431f80050046028c51283d30c1249cc5d883610e862f1202ed2731745015e161800505d218fc0118f89076a09a43ec811d102e0a4c02b8c970352313a02bc0a3144a0f4c6304053800a33fc3ae8d1e804f08dc63a400982fa05dc630400599ba008c00283911ad100160678d6b0046337445e8d1f0012008c66e8f31114a366c7c480270a3e14646579429000a2f12013cf31114a366c7c484b30046067429d808b212a214401384d109ea4a3c3ff4027804e2edc5dd80492329009e137830d1a55002666e8009004634c47c58cfe801317ec2598023033a022c0138d1f0e0a060c00488190a32147c3cf800518e500ae1c88ce0804f22f40114025a4e6008e0008c1a80371a1430482af1881002e2fd81d2801311144148008800f001c00584b30036001e28f85fb09660f3426f80070fee4eba010d1a50ec621ea00dc011208d00261509364800b062c894844e800300246578005004a1a240008117004500260048001004600140128689004200b400d84b327be1f146cd8e5b057a18245da82ab0ee60d9492b83c51bb500260048d58804b008400280010046006c3048361004a1edc64740258042002400d80250d7e058c0df87d30f8e1b049fa829519f500960008023004200b400d80570b6200949ef87c51b363e2467f40258042002400d87e719f500260028001072a008a002cd6900be006c2fd80050002008c0048ee909da1734827827706ae1bec0af8d1f054a48ca004c05f001200140008023004a00ac01385ad199d00ae2d68cc2804f00949ba8cdc804b0004011805f0012001400d84b3014600940df81631de62eb45db813122f6139c24187cd035a1eac4568d1f27262f32012c05f000a00040118025032a2e8a012c0010046001402f885500be001400d84b31de606f47598cae8013006c259800100120b0c6b4829d083e2e746b4801b146a17340028ee9003612cc161829d083e0ba40008bb70056236200bc0951b2644fa002cd59000a005c000802303ea006c2598009004200b40128c771c2a32c49ef87c700da120c8f24025805a017c00d8001004616c470a802528d21a2c0134025a6ea006c2fd81f509660004011856f0012022c0b8851f27be1f343e287cb115a209c6f18449121e23d40cf8d1f0e0a4e4c088854f0b4a1acc449883b09c1005e00280010046002400b8025173a2f245d6802b1c2a0a749d38094804b005c00080050036008c004802d004a31dc6808e151f12)) (q (ReplayFast.packedGroup 6 0x2543aa807120b20274148809f11ca3d4429684bb097a166404c801d002a31246b68469152a1714141905702b6057c348808119d619ac6744081978e02049fa8c1a813f02542de84bc813b000482c92c0813700040e8809504ce416425e85bd0abe239404c801d015a430414192c2813336e400040818f962014013820680f722cc000407980020b540ef80b480e31ce4000406b99ba018e38c80008067000401e91ad1b7200cc2939277233a3f4c1db8071189100ce00091ad012a00c4035813718ea026403c8a0f023a3372002c00100c200048d68031015200145e38003026e00cc2d78ec70972029467f82691426082c03140338002000c6ac80330136027c7078015055a13d405880b30e6a09fc3918422806700040188005026e2f1c0018d5902be06d40f782ad09ea027400a80b1016606f415e80ab00f600cc20685c7100e205c13482fd060a02e40828671010102e63c3866d00c502de1348a20815f2f1c13a8269160502ae6af8c7b1ae232d49a58d3680f7336466f8ce319c2333c351807b0c4102660188099036501ee45288a91b2e212c8468c671a5a3eac64e4033800233ec62f8cf300f607ec0198c8e8153383ca3e8dfc814b000413a8c4925bd028e0198000808b0004249804506e902660008031196e4e5c6654095800207847bf408b800219ec25e88811d6101f603e831106de1a1c21f4087853a0faa042c29d1b59020e16794751d7501a698c8fb4801b50042ce81c1226a01a43608e590f8a200c44480bf0182365c006820925ba0df44788831266215ec43984a90a0501fea3282e505c6002203bc2e11d82395417180b503a2362c3068f2880eb3ddc2db90f522c24d3c70b80190e560324170915b01f101ce31186250b9a1bec2308b3d057612d45374065891a4fe201dcdb9003e0b3405a833f1fc64c2a005c73d095e019446890ef037a0af401d88b1001501c616680b503c236e400a88b30d1600f40188b2d0e62227c13b904f08d206c434c861b054e093a036c701053201b2037c4830c8a2a5a036c5a100d305ec3ca854c80cf180c33d93f711020e5c4688b1a80c30b84747860f04fa424a02ed38d1119015e28b84a505120a2c00f837b028e02da018c0010d5207742d9918d00c24b24018874b080214bc2ca40318b66077403082d1086a08948cc811925920af485e804d002a0074590918d0eb2015c80283a10f5a0d4403391210b22165402e851709721cec25e84830cd2057c0fa8d6900d2068c67f80e500622f1a034c069011200dc15180970f8a01b45ea8851177d01b60188d6b10a233e2034cc0517360a5c018c03104d201d43de87c1114e1fc440b88b505fe35ac6b485fb1e9a18942558213194e3d646374067a17a00540308b21231a401495b85110dba4794234849480bb16cc0b9405785c24b2202ac02d1d4a1f343e488170f7e0c0c785807080a704dc9e8402582c600dc14a8025012d013e03288d122f24f940898100809322cc24a40098852067c3d680090b7608a2023c40d03ea0a7454d8a6b087e2d0c57883c9069e05341b980ae801310a40cf87ad065e08a407a80091bf602cc8b583d4807f0a74044859d23ea243c36b403d83ce4ba201dc57d0afe145c27f8481217d001e59680ef209e057c003403383c232dc1b08285016900be3428ec680572b1c55784b515a900963e687cb102e201418190b90411008e8fa8de524d5008615e866f1bd900660d385b70d1a1c941f085ab085e14ac00c8055044900660d38f69045237dc8ff91608007496c001860700320cfc29b8453258a000a00cc60705721c5c962863a8007000c2f98f1b1015000e304833f00061a6434f85350046000415c91ab24fe005400c93e50bbe0efc1464003867e00840018023867e0ac46e2828d1016054404f40038002500c8d5927f032e005429c80b10b0a12e424a800300010086136800080234894932904e801b00440068dd4802f0b3413388b31b7202d400f877e800f1bec00340138456417c5754009803a00540784007853a005a000c0011885000e03293e511a243bc6e1860905620d7c6e282db02a60124146809f029e0f0c1df8df125e6162a000c0090006000405183150152008c0048025033235a493980211ad2008c00485f30006028c00083151a46380c63c8329002607d409b8bcb000e1e1c15b868900a6285a012c023203635a2009c0090006028c0008315001235a401180131ad200ac0114021801235a401180139192383c019400980063562003cce11796348c63c8cb3040a340a002c89b0f85000e0018d6b0046001c29d80770c0606a419f803f004601dc301833f0a2e00cc33d800503ea001c512853b04aa525ca50848d290e1cec009803d0012351a009c023000e01dc0d48033290200145128dbd0a7602645d6400980ee19ec301800503ea008c0038dbd0066028c51282552942120c61981ff0bca198c15e8ff110260cfc29d9497091a521c39d8517035200f468e8cfd01d60a4a003c003000a008c00080070042004c0198009018e2f2433a846709dd0026011802100660124003800503ea14ec051860311aa19ec7e3833f04ea1b1c95c9195163a120c169906f005e501461981eb014200240524021800e000c002802318f22f2c01080251a0637047e384831ec202f2012c003000a19d46b2804f023a) (ReplayFast.packedGroup 6 0x111c0058d69053a00b47328d6b0f9a1f2c24d88ad1bc635b4a598a571f3a060426885cd014d002e0008031164235b40058d6b073e290417294650cf63ccc21486788017000437c80311652007400540338012356467f8d3100660a5400080311ac22c846b6859b002e347c28c943d18ea09440cf80db195e05c497786fb006a35ac35d873d055e2c5a01ac00100620e7c172867b1e660202019c009000234c42228d59002e347c0188d610a3233fc6b4829d005a35ac03f8c75287a49d42cd8483228235b2016c00919fe0a7400b8d1f011200c46b085191baa12bc86587c50dfa39947bc8d6d178e31d42dd86ca802f0024000808f0062358467f83930532061400b8d310072079404b8d6d0f9a2c8403b88ad1ad23cc46b54017801200040168c7504a232bc67f82990062358478686f9178e3524752844709521f143e592e11bc6002c25380171ada35ac59085fb1ad100b60048cff053200c46b085e90f9a1f2c4568de3094e35b45908d691e62126c6b5402b801200046ac851f011a33fc0ce8c7502da00ac68f829b0e0a060c69886f91a92111c2548061219635aa015c009033a31d46ac8cff0346039c3e184f51a6209d405084d51601007e00480011ab232bc67f815f19ba07042ce801f1836008468f940918ea3eac88d8d971a6220047868da5178d008600480010a3e33fc09180611ad5007e2ce851f02be0a74129800c803b0024000815f19fe3c345e387070f8a365c65793b7003e0074157801b00ae00846b6401d811e06dc00e80311ac1007e000800902be33fc7868bc70e0e1f243df80a10a5614a42ad906d08c23e142418daf1a91007668f808f1ab206dc32b8b211ad9005e004800119fe005c5e38d49195e01440af87070f921efc3fe84830f8a365ca2f82e100ae08fc004800105c233fc14a808f1ac203cc15d81ad029231d200bc0010c9a005a005ce0f0016306a00bc00100b20114249924d0039002e65780010c9a002c00b8059008a124c00ec05b08fd005e0048cdd02c6005a005c001249a0074005816902de007c68f800921ea3b94015801908be1092015c001249a2f1c77284831d1e01347ee401f801200046778c5f09da4efc03a401d9ab205c40054017802a33fa005c00b002b0024008c275016e2f1a005ccff0013000439c8d6900220054004800b003e4dd464e4009800235a400880150012099c03c801f26ea3ef40978c671ad2004400a80170002007c16680b505464de2004c0151ad2004400480178062063c00f40098002004400a905900120124772400980020024008826700f23ef4218801d002e089c0de802b0d16026a015cd69003e00449ba801500162a1400a8d69003e00449ba8071001600ac43d8d6b0bf634e42578867006a3dbc651402b802a35a400f801126ea00c404a40178002004400b82111efd005e0088d69003e4dd4004801500162a1400b401d9ad2007c0089375001200540058a85011e06e400bc13f0d5628ba004c0010022099c03c8d690062007c9ba80151f7a41645e3802d001601ec04f800905461bc424a809726da1f2c6f18094802b0004008807900620294326801504ce1eb4000804b1b7200ec3098611003a129400b4015802a00449b880311ad2007c047800b00560cf46b0803d0066356201ec0a51a9100ce2fd801f0112498443d94b31ad900ae00a801126e201c40188d69003e002c6598d651ae631e46ae85230b361bf41518de6802b0004008937100f2099c2db8fbd068e02746dc803b0c26018c0158015094a11a47a385648057000482c842b02763a82008c01119b9005e7bd941907663dda008c0110002002c00b8d6a802300440528d690bf6352400082cd016a06f482c8bc7003e00b4255802b02c601a404887c51ede35846ac94950e6200ca015c00b195d004600f8d6900221a2c5ad80111fa634b46678001005622cc695402b800241645e3801f218e1f146b480890016327428f8851007900466b48011005634b469b8001003e41645e3804f218e333a027c00b0f96378c667844b193900ae00088b30002007c82c8bc7111a00ac0058cd71a9e3294041938e802300046b4801f00164164008888d090612e4027805c8023002c64e8001003e41645e3802d199e34dc0b180910f8a219c0088d2f013200f60388d348023000482c8527007a49dc8ce85a900220edc24a806b0d2901a60009059178e007c0168068814b1be4000409f8b6e02760d09118813700041669366813312bc39e859f266101a60b18068812b34f469f8d43296634e2041c51f0dfa16842f540818d6a2c240f18b5280f3076c0004071850e000200fc01f183501ae000830f21dd018e27583ee8057000482c8155178d007e8d68000801701c46b4800100163f4c04a9059178e46b46dc801f2772347c0358d6118360a948d087cb1bc646946ac400b80020254005868305b2007c041400b80c635b404a8d61012a002c2de80790eaa33746b5949120b9002e000826711ca17247a892d7012a01c46b6802b1ad235ac6b0800120b2337460d8d310b3e017400593da8057000404a80810df2193433492d711ca099c2e48d6d00f21d546b58d6100021cf437c8cdd1a92167c55f8acf08da00aa040c0011efe00040408db90002074404a826720b202b496184bd0b7a1b9c47240818002026c0e881bd00f2))) (q (q (ReplayFast.packedGroup 5 0x24c74b87cd0df622b46d686ab000e32bc4728063210601ca003c0090002000c67f8037001a35a414a80930f9a22b46d686ab000e358478680a104ea1f142fd88fb269100360048cff052a000c0068cdd002632bc9d98017872a3582009c42d00050036004800319fe00c42db8b211ac24fdc6b686bb1ad61cf400682750142297a006c0090002000c96b8caf0062358467f829526f23ac2005c001053a3a6c0de8eb1016202d45e3804d057a0152002c3771ad5000e000800919fe002c66e8003183635640098d69053a47d43e4884b000a35842ce851904a6347c0bd800d195e005c69886ab027e49f46f08c750906064c07e80ae802f002400080031836002c66e8d59000a35842ce851919fe004c6b482531a3e05ec14e800d195e0e1c01b91f50f9a20347868bc70142005c2e6808704823fbc6b54017801200047868bc719fe35640058cdd000a35840018c1b002635a414e86d509a23ddc7c2846118ea17646a440138012000467f800b19ba000c60d8d59003a47d43e588050f9a203440b80051ac205ec01186fb0daa134400b85bd0d0a1674304801b067e18d468f85cd080e4c447758037041a32bc0de811920de3ac46988bc70142009c800805f0026398415e81510499007600480050016005c2de8003183633fc14c801b1a3d005e004800b19ba35640028d610b3a146467f80031836005c6b5801d1ada5004036873d1ad2347c15786bb052a2dea00ec009002e35ac0058cdd1ab200146b08cff0006306c01f8d690d0a12f200bc4bd000200240058cdd1ab200146b0859d0006306c67f867b0cfe35a417180471ad900160008009001633746ac8003183605ec67f80051ad200bc6b685a1081a005c6b5808b00ce0e6c1cf8a4127ee367c33d8bc71ba20cc428b8a330bd61db40374017800200240058cdd19fe00146b4802f1ada10346ac85a10006306c337860906c200946574005801200040058cdd1ab2000c60d8cff01120a74a0091f51ada1f343e288ad1e4a35ac79880851a3e1104657851f10a2352403286aa8007002c66e8d59000635a400b80a3000a32bca048d1f004200742d08d6c803b00240008d690e0a33fc0518caf0a3e02347638f25107e19a46b584831e6222944288d4900ca1df46984017801200040018d69001633746ac8cff1ac2005c8f5801d1e1a383c01381970da2347a00ecd61002e47ac63a800b19ba35642ce8519000635a469886ab0ced005e0058cdd1ab216740018d69195e007c0e08e0f086634c488d8c74801700040188d610016306c9a28caf0056000c6b4400b801200046ac80311ac233fc00b8d1f00663c3437c8bc71a92) (ReplayFast.packedGroup 4 0x2e043b78b7a801b0024000800519ba00c46b080030b6e002c9fb8d6b164235b439e80070342036c35d92d7195e33fc14a8d1f02de0054347818700b2010c096807c80170004004800519ba00c46b0800325ae32bc2918007034243d467f8295011e02246b4800b001a35ac00c84af1a3e0aeca2d816f127900360048001000a33740018007034216dc0479465025e08a42148076800b0024000800719fe0a5401b8003001a35842938eab195e058c04b87cd115a003c6b4800b1b5a0012007c003002e003600081f5000e15bc00680591d623b1478680fd00864f940618d31090600a444682571ad23cb4131800e801b0024003800319fe2f1c050800d1ad6003c6b4800b010d003e004800d1ad633fc14a8037000610b46578163012e1f343e2880d1b2e219c304904b0132003c6b682410d0a21aa006c00919fe0a5401b8003001a35a42168caf02c6025c3e687c50f9620346cb880520964d74007841d1ad900360048cff000e0a5401b800301261f146cb800b1b22003c2109353195d002e2e68ee90d55001e0048cff052a000c63a80071ad6002c66e800d1ac24ecc2fb400d98ea001c6b584190005002e0048001001a35a40018cff00624b5c77285b721ea358465784830cd2002a003c00919fe00346b4866d0bf60a5401b808f0006)) (q (ReplayFast.packedGroup 2 0x306c00381a519ba380c63a8cff178e09d40508052800f002400180051836380c63a80071e3632bc68f816b19fe1f0c00840078012001460d800319fe06bc2f984a11c1e35a413a80a104150016004800319fe0a54003800519ba00c42db81a11ac2002c9fb8b211ad635b435d80db0e7a003439682af16fe) (ReplayFast.packedGroup 1 0x400180051836001c0d28f1b00123ac476291cb0002010402c82f304f500260048003000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27510 : (runProg 6 (evenMask 217) (s27510,get4 s27510 0) p27510).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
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
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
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
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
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
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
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
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h38 h44 h52 h72 h82 h85 h102 h103 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6637 u44 44) u52 52) u108 108) u116 116)
  have u89 := (R (R (R (R Z6638 u44 44) u52 52) u108 108) u116 116)
  have u59 := (R (R (R (R Z6639 u44 44) u52 52) u108 108) u116 116)
  have u123 := (R (R (R (R Z6640 u44 44) u52 52) u108 108) u116 116)
  have u18 := (R (R (R (R (R Z7548 u44 44) u52 52) u82 82) u108 108) u116 116)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s27510 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3469,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z793,Z4704,Z793,Z793⟩,⟨(R u91 Z1597 91),(R (R Z6975 u44 44) u108 108),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u37 Z2714 37)⟩,⟨⟨(R Z190 u72 72),Z3746,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u85 Z1073 85),(R (R Z4823 u8 8) u72 72),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R Z1817 u103 103),Z7282,(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2894⟩,⟨⟨(R u27 Z522 27),(R (R Z3996 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1224 u8 8),Z5079,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z7670 u44 44) u108 108),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,Z3174⟩,⟨⟨Z689,Z4388,Z689,Z689⟩,⟨(R (R Z1473 u21 21) u25 25),Z5508,(R (R Z1473 u21 21) u25 25),(R (R Z1473 u21 21) u25 25)⟩,Z2409,Z3292⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3572,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z824 u72 72),(R (R Z4752 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1640,Z7022,Z1640,Z1640⟩,(R Z2774 u38 38)⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3789,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u18 Z1113 18),(R (R Z4856 u8 8) u72 72),(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨(R u101 Z1898 101),(R (R Z7358 u52 52) u116 116),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨(R Z588 u44 44),Z4052,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1252 u72 72),Z5129,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u37 Z2287 37),(R (R Z7715 u44 44) u108 108),(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3198⟩,⟨⟨Z710,Z4484,Z710,Z710⟩,⟨Z1512,Z6768,Z1512,Z1512⟩,Z2451,Z3310⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3616,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u18 Z906 18),(R (R Z4776 u8 8) u72 72),(R u18 Z906 18),(R u18 Z906 18)⟩,⟨Z1657,(R (R Z7153 u44 44) u108 108),Z1657,Z1657⟩,Z2811⟩,⟨⟨(R u1 Z424 1),Z3835,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1156,(R (R Z4883 u8 8) u72 72),Z1156,Z1156⟩,⟨(R u57 Z2067 57),Z7390,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2979 121)⟩,⟨⟨Z618,Z4140,Z618,Z618⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5171,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2341,(R (R Z7764 u52 52) u116 116),Z2341,Z2341⟩,(R Z3233 u59 59)⟩,⟨⟨Z728,Z4564,Z728,Z728⟩,⟨Z1537,Z6854,Z1537,Z1537⟩,Z2511,Z3357⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3663,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z985,(R (R Z4799 u8 8) u72 72),Z985,Z985⟩,⟨(R Z1759 u102 102),(R (R Z7241 u44 44) u108 108),(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R Z2853 u103 103)⟩,⟨⟨Z486,Z3875,Z486,Z486⟩,⟨(R u85 Z1190 85),Z4912,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R Z2141 u44 44),(R (R Z7472 u44 44) u108 108),(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u57 Z3110 57)⟩,⟨⟨Z672,Z4255,Z672,Z672⟩,⟨(R u27 Z1402 27),Z5197,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2371,(R (R (R (R Z7823 u44 44) u52 52) u108 108) u116 116),Z2371,Z2371⟩,Z3268⟩,⟨⟨Z765,Z4632,Z765,Z765⟩,⟨(R u27 Z1559 27),Z6911,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R Z2592 u82 82),Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3489,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z801 u8 8),Z4724,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1621,Z6982,Z1621,Z1621⟩,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3752,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R (R Z4839 u8 8) u72 72),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),Z7301,(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,(R u104 Z2901 104)⟩,⟨⟨(R u91 Z546 91),(R (R Z4012 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1229,Z5092,Z1229,Z1229⟩,⟨Z2211,Z7675,Z2211,Z2211⟩,Z3180⟩,⟨⟨Z698,Z4408,Z698,Z698⟩,⟨(R u85 Z1482 85),Z5748,(R u85 Z1482 85),(R u85 Z1482 85)⟩,Z2415,Z3296⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3578,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z829 u72 72),(R (R Z4758 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1644,(R (R Z7027 u52 52) u116 116),Z1644,Z1644⟩,(R Z2779 u38 38)⟩,⟨⟨(R Z323 u8 8),Z3813,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 Z1124 85),(R (R Z4861 u8 8) u72 72),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u37 Z1969 37),Z7368,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2949 57)⟩,⟨⟨Z593,Z4080,Z593,Z593⟩,⟨(R u18 Z1324 18),Z5135,(R u18 Z1324 18),(R u18 Z1324 18)⟩,⟨(R u101 Z2307 101),(R (R Z7723 u52 52) u116 116),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3202⟩,⟨⟨Z714,Z4516,Z714,Z714⟩,⟨Z1519,(R (R Z6786 u44 44) u108 108),Z1519,Z1519⟩,(R u104 Z2463 104),Z3314⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3633,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u27 Z941 27),(R (R Z4782 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z7173,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2821⟩,⟨⟨(R u65 Z443 65),Z3854,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1175 85),(R (R Z4891 u8 8) u72 72),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u121 Z2100 121),(R (R Z7437 u44 44) u108 108),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3052⟩,⟨⟨Z643,Z4164,Z643,Z643⟩,⟨(R u91 Z1387 91),Z5177,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2350 u38 38),(R (R (R (R Z7778 u44 44) u52 52) u108 108) u116 116),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3245⟩,⟨⟨Z739,Z4580,Z739,Z739⟩,⟨Z1541,(R (R Z6866 u44 44) u108 108),Z1541,Z1541⟩,(R u121 Z2525 121),Z3375⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3670,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u18 Z1001 18),(R (R Z4805 u8 8) u72 72),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R Z1763 u102 102),Z7251,(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2859⟩,⟨⟨Z498,Z3881,Z498,Z498⟩,⟨Z1201,Z4970,Z1201,Z1201⟩,⟨Z2152,(R (R Z7483 u52 52) u116 116),Z2152,Z2152⟩,(R u121 Z3132 121)⟩,⟨⟨Z676,Z4276,Z676,Z676⟩,⟨(R u91 Z1422 91),Z5282,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2379 u102 102),(R (R (R (R Z7827 u44 44) u52 52) u108 108) u116 116),(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3273⟩,⟨⟨Z771,Z4652,Z771,Z771⟩,⟨(R u27 Z1566 27),Z6921,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R (R Z2616 u52 52) u59 59),Z3433⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3512,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z807,(R (R Z4734 u8 8) u72 72),Z807,Z807⟩,⟨Z1628,(R (R Z6994 u44 44) u108 108),Z1628,Z1628⟩,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3758,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1095,(R (R Z4846 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u104 Z1851 104),(R (R Z7339 u52 52) u116 116),(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u57 Z2923 57)⟩,⟨⟨(R u91 Z555 91),(R (R Z4024 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1238,Z5098,Z1238,Z1238⟩,⟨(R (R Z2220 u108 108) u123 123),(R (R Z7690 u44 44) u108 108),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,Z3187⟩,⟨⟨Z702,Z4436,Z702,Z702⟩,⟨(R Z1496 u89 89),Z5841,(R Z1496 u89 89),(R Z1496 u89 89)⟩,(R Z2430 u103 103),Z3302⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3593,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u65 Z872 65),(R (R Z4764 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1649,Z7057,Z1649,Z1649⟩,Z2792⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z3822,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R u85 Z1131 85),(R (R Z4869 u8 8) u72 72),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u37 Z1973 37),(R (R Z7380 u44 44) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z2953 57)⟩,⟨⟨Z605,Z4096,Z605,Z605⟩,⟨Z1352,Z5147,Z1352,Z1352⟩,⟨(R u101 Z2316 101),(R (R (R (R Z7750 u44 44) u52 52) u108 108) u116 116),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3206⟩,⟨⟨Z718,Z4532,Z718,Z718⟩,⟨Z1525,(R (R Z6832 u44 44) u108 108),Z1525,Z1525⟩,(R u104 Z2470 104),Z3321⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3641,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z967 91),(R (R Z4787 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7182,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2833⟩,⟨⟨Z472,Z3861,Z472,Z472⟩,⟨Z1180,(R (R Z4898 u8 8) u72 72),Z1180,Z1180⟩,⟨Z2117,Z7447,Z2117,Z2117⟩,(R (R (R Z3076 u44 44) u52 52) u59 59)⟩,⟨⟨Z654,Z4188,Z654,Z654⟩,⟨Z1394,Z5182,Z1394,Z1394⟩,⟨(R Z2355 u38 38),Z7785,(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R Z3259 u123 123)⟩,⟨⟨Z752,Z4596,Z752,Z752⟩,⟨Z1547,Z6871,Z1547,Z1547⟩,Z2558,Z3382⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3718,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1036 u82 82),(R (R Z4810 u8 8) u72 72),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1787,(R (R Z7272 u44 44) u108 108),Z1787,Z1787⟩,Z2874⟩,⟨⟨Z506,Z3886,Z506,Z506⟩,⟨Z1208,Z5058,Z1208,Z1208⟩,⟨Z2163,Z7640,Z2163,Z2163⟩,(R u121 Z3142 121)⟩,⟨⟨Z680,Z4300,Z680,Z680⟩,⟨(R u91 Z1426 91),Z5406,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2388,(R (R Z7831 u44 44) u108 108),Z2388,Z2388⟩,Z3277⟩,⟨⟨Z775,Z4668,Z775,Z775⟩,⟨(R u91 Z1580 91),(R (R Z6928 u52 52) u116 116),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R (R Z2641 u116 116) u123 123),Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3551,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z815,(R (R Z4742 u8 8) u72 72),Z815,Z815⟩,⟨Z1632,(R (R Z7017 u44 44) u108 108),Z1632,Z1632⟩,Z2764⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3774,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1109,(R (R Z4850 u8 8) u72 72),Z1109,Z1109⟩,⟨(R u37 Z1880 37),Z7347,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2933 121)⟩,⟨⟨Z565,(R (R Z4040 u8 8) u72 72),Z565,Z565⟩,⟨(R Z1248 u72 72),Z5103,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u37 Z2278 37),(R (R Z7701 u52 52) u116 116),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3194⟩,⟨⟨Z706,Z4460,Z706,Z706⟩,⟨Z1504,(R (R Z6724 u44 44) u108 108),Z1504,Z1504⟩,Z2435,Z3306⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3604,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u18 Z896 18),(R (R Z4768 u8 8) u72 72),(R u18 Z896 18),(R u18 Z896 18)⟩,⟨Z1653,(R (R Z7078 u52 52) u116 116),Z1653,Z1653⟩,(R Z2803 u102 102)⟩,⟨⟨Z406,Z3828,Z406,Z406⟩,⟨Z1141,(R (R Z4875 u8 8) u72 72),Z1141,Z1141⟩,⟨(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),(R (R Z7384 u52 52) u116 116),(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104)⟩,(R u121 Z2975 121)⟩,⟨⟨(R Z614 u108 108),Z4120,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R (R Z1357 u82 82) u89 89),Z5161,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨Z2325,(R (R Z7755 u52 52) u116 116),Z2325,Z2325⟩,Z3210⟩,⟨⟨Z722,Z4548,Z722,Z722⟩,⟨Z1530,(R (R Z6844 u52 52) u116 116),Z1530,Z1530⟩,Z2477,Z3341⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3652,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z977 91),(R (R Z4793 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1734 u38 38),Z7196,(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2841⟩,⟨⟨Z481,Z3866,Z481,Z481⟩,⟨Z1184,(R (R Z4902 u8 8) u72 72),Z1184,Z1184⟩,⟨Z2137,(R (R Z7468 u44 44) u108 108),Z2137,Z2137⟩,(R (R (R Z3102 u108 108) u116 116) u123 123)⟩,⟨⟨(R Z668 u69 69),Z4232,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1398 27),Z5190,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2361,(R (R (R (R Z7819 u44 44) u52 52) u108 108) u116 116),Z2361,Z2361⟩,Z3264⟩,⟨⟨Z757,Z4616,Z757,Z757⟩,⟨Z1552,Z6901,Z1552,Z1552⟩,(R Z2588 u116 116),Z3388⟩⟩,⟨⟨⟨Z182,Z3739,Z182,Z182⟩,⟨(R (R Z1041 u82 82) u116 116),(R (R Z4814 u8 8) u72 72),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1811,(R (R Z7276 u44 44) u108 108),Z1811,Z1811⟩,Z2887⟩,⟨⟨Z510,(R (R Z3984 u8 8) u72 72),Z510,Z510⟩,⟨Z1216,Z5067,Z1216,Z1216⟩,⟨(R Z2167 u108 108),(R (R Z7656 u52 52) u116 116),(R Z2167 u108 108),(R Z2167 u108 108)⟩,Z3155⟩,⟨⟨Z685,Z4328,Z685,Z685⟩,⟨(R u91 Z1430 91),Z5492,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2404,Z7840,Z2404,Z2404⟩,Z3281⟩,⟨⟨Z783,Z4684,Z783,Z783⟩,⟨(R u91 Z1590 91),Z6940,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2700,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3470,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z796,Z4712,Z796,Z796⟩,⟨(R u91 Z1598 91),Z6976,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u101 Z2729 101)⟩,⟨⟨Z191,Z3747,Z191,Z191⟩,⟨(R u85 Z1077 85),(R (R Z4824 u8 8) u72 72),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1818,Z7286,Z1818,Z1818⟩,(R u104 Z2895 104)⟩,⟨⟨(R u27 Z531 27),(R (R Z4000 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1225 u8 8),Z5082,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R (R Z2194 u44 44) u59 59),(R (R Z7671 u44 44) u108 108),(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,Z3176⟩,⟨⟨Z690,Z4392,Z690,Z690⟩,⟨(R u85 Z1475 85),Z5599,(R u85 Z1475 85),(R u85 Z1475 85)⟩,Z2411,Z3293⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3574,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z825 u72 72),(R (R Z4753 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1641,(R (R Z7023 u52 52) u116 116),Z1641,Z1641⟩,(R Z2776 u38 38)⟩,⟨⟨Z300,Z3792,Z300,Z300⟩,⟨(R u18 Z1114 18),(R (R Z4857 u8 8) u72 72),(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨(R u101 Z1899 101),Z7361,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2946⟩,⟨⟨(R Z589 u44 44),Z4068,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1253 u72 72),Z5131,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u37 Z2291 37),(R (R Z7716 u44 44) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3199⟩,⟨⟨Z711,Z4500,Z711,Z711⟩,⟨Z1513,(R (R Z6772 u44 44) u108 108),Z1513,Z1513⟩,(R Z2458 u44 44),Z3311⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3619,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u18 Z908 18),(R (R Z4777 u8 8) u72 72),(R u18 Z908 18),(R u18 Z908 18)⟩,⟨Z1658,(R (R (R (R Z7154 u44 44) u52 52) u108 108) u116 116),Z1658,Z1658⟩,Z2813⟩,⟨⟨(R u65 Z434 65),Z3839,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1158,(R (R Z4886 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u57 Z2070 57),(R (R Z7427 u44 44) u108 108),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z2980 121)⟩,⟨⟨Z621,Z4152,Z621,Z621⟩,⟨(R u91 Z1379 91),Z5172,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2342,(R (R Z7765 u52 52) u116 116),Z2342,Z2342⟩,(R Z3234 u59 59)⟩,⟨⟨Z729,Z4568,Z729,Z729⟩,⟨Z1538,(R (R Z6863 u44 44) u108 108),Z1538,Z1538⟩,(R u121 Z2516 121),Z3359⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3665,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z989,(R (R Z4801 u8 8) u72 72),Z989,Z989⟩,⟨(R Z1760 u102 102),Z7242,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R Z2855 u103 103)⟩,⟨⟨Z488,Z3876,Z488,Z488⟩,⟨Z1193,Z4926,Z1193,Z1193⟩,⟨(R Z2143 u44 44),(R (R Z7473 u44 44) u108 108),(R Z2143 u44 44),(R Z2143 u44 44)⟩,(R u57 Z3111 57)⟩,⟨⟨Z673,Z4256,Z673,Z673⟩,⟨(R u27 Z1403 27),Z5199,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2374,(R (R Z7824 u44 44) u108 108),Z2374,Z2374⟩,Z3269⟩,⟨⟨Z766,Z4636,Z766,Z766⟩,⟨(R u27 Z1560 27),(R (R Z6913 u52 52) u116 116),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R (R Z2593 u82 82) u116 116),Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3491,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z802 u8 8),Z4728,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1622,(R (R Z6985 u44 44) u108 108),Z1622,Z1622⟩,(R u101 Z2738 101)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3754,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z4840 u8 8) u72 72),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R (R (R Z1844 u40 40) u44 44) u52 52),(R (R Z7303 u52 52) u116 116),(R (R (R Z1844 u40 40) u44 44) u52 52),(R (R (R Z1844 u40 40) u44 44) u52 52)⟩,(R u104 Z2905 104)⟩,⟨⟨(R u91 Z548 91),(R (R Z4016 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1232,Z5093,Z1232,Z1232⟩,⟨Z2214,(R (R Z7678 u52 52) u116 116),Z2214,Z2214⟩,Z3181⟩,⟨⟨Z699,Z4412,Z699,Z699⟩,⟨Z1483,Z5750,Z1483,Z1483⟩,Z2418,Z3299⟩⟩,⟨⟨⟨Z35,Z3579,Z35,Z35⟩,⟨Z830,(R (R Z4759 u8 8) u72 72),Z830,Z830⟩,⟨Z1646,(R (R Z7031 u52 52) u116 116),Z1646,Z1646⟩,Z2781⟩,⟨⟨(R Z324 u8 8),Z3814,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 Z1125 85),(R (R Z4865 u8 8) u72 72),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u37 Z1970 37),(R (R Z7377 u44 44) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z2950 57)⟩,⟨⟨Z596,Z4084,Z596,Z596⟩,⟨(R u18 Z1327 18),Z5136,(R u18 Z1327 18),(R u18 Z1327 18)⟩,⟨(R u101 Z2310 101),(R (R Z7734 u44 44) u108 108),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3203⟩,⟨⟨Z715,Z4520,Z715,Z715⟩,⟨Z1520,(R (R Z6789 u52 52) u116 116),Z1520,Z1520⟩,Z2464,Z3315⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3635,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u27 Z945 27),(R (R Z4783 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z7177,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2824⟩,⟨⟨(R u65 Z450 65),Z3858,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1176 85),(R (R Z4892 u8 8) u72 72),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u121 Z2102 121),Z7438,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R (R (R Z3073 u44 44) u52 52) u59 59)⟩,⟨⟨Z644,Z4168,Z644,Z644⟩,⟨(R u91 Z1388 91),Z5179,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2351 u38 38),(R (R Z7779 u44 44) u108 108),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3247⟩,⟨⟨Z747,Z4584,Z747,Z747⟩,⟨Z1543,(R (R Z6867 u44 44) u108 108),Z1543,Z1543⟩,(R u121 Z2529 121),Z3376⟩⟩,⟨⟨⟨Z141,Z3708,Z141,Z141⟩,⟨(R Z1014 u52 52),(R (R Z4806 u8 8) u72 72),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1765,Z7256,Z1765,Z1765⟩,Z2861⟩,⟨⟨Z499,Z3882,Z499,Z499⟩,⟨Z1202,Z4980,Z1202,Z1202⟩,⟨Z2160,(R (R Z7484 u52 52) u116 116),Z2160,Z2160⟩,(R u121 Z3136 121)⟩,⟨⟨Z677,Z4280,Z677,Z677⟩,⟨(R u91 Z1423 91),Z5354,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2380 u102 102),(R (R (R (R Z7828 u44 44) u52 52) u108 108) u116 116),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3274⟩,⟨⟨Z772,Z4656,Z772,Z772⟩,⟨(R u27 Z1570 27),(R (R Z6925 u44 44) u108 108),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R (R Z2618 u52 52) u59 59),Z3437⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3545,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z809,(R (R Z4735 u8 8) u72 72),Z809,Z809⟩,⟨Z1629,(R (R Z6997 u52 52) u116 116),Z1629,Z1629⟩,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3760,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u18 Z1106 18),(R (R Z4847 u8 8) u72 72),(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨(R u104 Z1857 104),Z7340,(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨(R u91 Z557 91),(R (R Z4028 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1240,Z5099,Z1240,Z1240⟩,⟨(R (R Z2221 u108 108) u123 123),Z7691,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,Z3188⟩,⟨⟨Z703,Z4444,Z703,Z703⟩,⟨Z1500,Z5869,Z1500,Z1500⟩,(R Z2432 u103 103),Z3303⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3595,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z4765 u8 8) u72 72),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1650,(R (R Z7061 u44 44) u108 108),Z1650,Z1650⟩,Z2794⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z3823,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨Z1135,(R (R Z4870 u8 8) u72 72),Z1135,Z1135⟩,⟨(R u37 Z1974 37),(R (R Z7381 u44 44) u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z2954 57)⟩,⟨⟨Z608,Z4100,Z608,Z608⟩,⟨(R (R Z1354 u82 82) u89 89),Z5153,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R u101 Z2317 101),(R (R Z7751 u44 44) u108 108),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3207⟩,⟨⟨Z719,Z4536,Z719,Z719⟩,⟨Z1526,Z6833,Z1526,Z1526⟩,Z2471,Z3322⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3642,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z970 91),(R (R Z4788 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7184 u52 52) u116 116),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2834⟩,⟨⟨Z475,Z3862,Z475,Z475⟩,⟨Z1181,(R (R Z4899 u8 8) u72 72),Z1181,Z1181⟩,⟨Z2124,(R (R Z7449 u52 52) u116 116),Z2124,Z2124⟩,(R (R (R Z3099 u108 108) u116 116) u123 123)⟩,⟨⟨Z660,Z4204,Z660,Z660⟩,⟨(R u27 Z1395 27),Z5187,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2356,Z7789,Z2356,Z2356⟩,(R Z3260 u123 123)⟩,⟨⟨Z753,Z4604,Z753,Z753⟩,⟨Z1548,(R (R Z6878 u52 52) u116 116),Z1548,Z1548⟩,(R u18 Z2560 18),Z3384⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3719,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R Z1037 u82 82) u116 116),(R (R Z4811 u8 8) u72 72),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z1788,(R (R Z7273 u44 44) u108 108),Z1788,Z1788⟩,(R (R Z2880 u40 40) u52 52)⟩,⟨⟨Z507,(R (R Z3976 u8 8) u72 72),Z507,Z507⟩,⟨Z1210,Z5062,Z1210,Z1210⟩,⟨(R Z2164 u108 108),(R (R Z7645 u44 44) u108 108),(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u121 Z3143 121)⟩,⟨⟨Z681,Z4304,Z681,Z681⟩,⟨(R u91 Z1427 91),Z5474,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2389,(R (R Z7832 u44 44) u108 108),Z2389,Z2389⟩,Z3278⟩,⟨⟨Z776,Z4672,Z776,Z776⟩,⟨(R u91 Z1584 91),Z6934,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R (R Z2642 u116 116) u123 123),Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3563,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z816,(R (R Z4745 u8 8) u72 72),Z816,Z816⟩,⟨Z1634,(R (R (R (R Z7018 u44 44) u52 52) u108 108) u116 116),Z1634,Z1634⟩,Z2766⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3784,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1110,(R (R Z4852 u8 8) u72 72),Z1110,Z1110⟩,⟨(R u37 Z1881 37),(R (R Z7349 u52 52) u116 116),(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u121 Z2939 121)⟩,⟨⟨Z567,(R (R Z4043 u8 8) u72 72),Z567,Z567⟩,⟨Z1249,Z5113,Z1249,Z1249⟩,⟨(R u37 Z2281 37),(R (R Z7712 u44 44) u108 108),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3195⟩,⟨⟨Z707,Z4468,Z707,Z707⟩,⟨Z1509,(R (R Z6727 u52 52) u116 116),Z1509,Z1509⟩,Z2438,Z3307⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3613,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u18 Z898 18),(R (R Z4769 u8 8) u72 72),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨Z1654,Z7122,Z1654,Z1654⟩,(R Z2804 u102 102)⟩,⟨⟨(R u1 Z411 1),Z3829,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1147 u82 82),(R (R Z4876 u8 8) u72 72),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),Z7385,(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104)⟩,(R u121 Z2976 121)⟩,⟨⟨(R Z615 u108 108),Z4124,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R (R Z1358 u82 82) u89 89),Z5162,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨Z2329,Z7756,Z2329,Z2329⟩,Z3211⟩,⟨⟨Z723,Z4552,Z723,Z723⟩,⟨Z1533,(R (R Z6849 u44 44) u108 108),Z1533,Z1533⟩,(R u104 Z2481 104),Z3351⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3653,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z979 91),(R (R Z4796 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1735 u38 38),(R (R Z7198 u52 52) u116 116),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2845⟩,⟨⟨Z482,Z3868,Z482,Z482⟩,⟨(R u85 Z1186 85),(R (R Z4903 u8 8) u72 72),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z2138 u44 44),(R (R Z7469 u44 44) u108 108),(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R (R (R Z3103 u108 108) u116 116) u123 123)⟩,⟨⟨(R Z669 u69 69),Z4240,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1399 27),Z5191,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2362,(R (R Z7820 u44 44) u108 108),Z2362,Z2362⟩,Z3265⟩,⟨⟨Z758,Z4620,Z758,Z758⟩,⟨Z1553,Z6902,Z1553,Z1553⟩,(R (R Z2589 u82 82) u116 116),Z3390⟩⟩,⟨⟨⟨Z187,Z3742,Z187,Z187⟩,⟨(R u85 Z1069 85),(R (R Z4815 u8 8) u72 72),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R Z1812 u103 103),(R (R Z7277 u44 44) u108 108),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u104 Z2888 104)⟩,⟨⟨Z511,(R (R Z3987 u8 8) u72 72),Z511,Z511⟩,⟨Z1219,Z5070,Z1219,Z1219⟩,⟨Z2168,(R (R Z7667 u44 44) u108 108),Z2168,Z2168⟩,Z3158⟩,⟨⟨Z686,Z4344,Z686,Z686⟩,⟨Z1447,Z5493,Z1447,Z1447⟩,⟨Z2405,(R (R Z7843 u52 52) u116 116),Z2405,Z2405⟩,Z3282⟩,⟨⟨Z784,Z4688,Z784,Z784⟩,⟨(R u91 Z1591 91),(R (R Z6942 u52 52) u116 116),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u37 Z2703 37),Z3460⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3472,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z798 u8 8),Z4716,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1606,(R (R Z6978 u52 52) u116 116),Z1606,Z1606⟩,(R u101 Z2732 101)⟩,⟨⟨(R Z192 u72 72),Z3749,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u85 Z1083 85),(R (R Z4825 u8 8) u72 72),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1822,Z7296,Z1822,Z1822⟩,(R u104 Z2899 104)⟩,⟨⟨(R u91 Z541 91),(R (R Z4004 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1226 u8 8),Z5088,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R (R Z2195 u44 44) u59 59),(R (R Z7672 u44 44) u108 108),(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,Z3178⟩,⟨⟨Z691,Z4396,Z691,Z691⟩,⟨Z1476,Z5677,Z1476,Z1476⟩,Z2412,Z3294⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z827 u72 72),(R (R Z4754 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1642,Z7024,Z1642,Z1642⟩,(R Z2777 u38 38)⟩,⟨⟨(R Z321 u8 8),Z3810,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1115,(R (R Z4858 u8 8) u72 72),Z1115,Z1115⟩,⟨(R u101 Z1901 101),(R (R Z7363 u44 44) u108 108),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z590 u44 44),Z4072,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1307,Z5132,Z1307,Z1307⟩,⟨Z2299,(R (R Z7717 u44 44) u108 108),Z2299,Z2299⟩,Z3200⟩,⟨⟨Z712,Z4504,Z712,Z712⟩,⟨Z1516,Z6773,Z1516,Z1516⟩,(R (R Z2460 u40 40) u44 44),Z3312⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3620,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u18 Z909 18),(R (R Z4778 u8 8) u72 72),(R u18 Z909 18),(R u18 Z909 18)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7155 u44 44) u108 108),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2815⟩,⟨⟨(R u65 Z437 65),Z3840,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1167,(R (R Z4887 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u121 Z2093 121),(R (R Z7430 u52 52) u116 116),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2981 121)⟩,⟨⟨Z640,Z4156,Z640,Z640⟩,⟨(R u91 Z1380 91),Z5175,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2345,(R (R Z7776 u44 44) u108 108),Z2345,Z2345⟩,Z3239⟩,⟨⟨Z733,Z4572,Z733,Z733⟩,⟨Z1539,(R (R Z6864 u44 44) u108 108),Z1539,Z1539⟩,(R u121 Z2519 121),Z3372⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3666,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z995,(R (R Z4803 u8 8) u72 72),Z995,Z995⟩,⟨(R Z1761 u102 102),(R (R Z7244 u52 52) u116 116),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R Z2856 u103 103)⟩,⟨⟨Z496,Z3879,Z496,Z496⟩,⟨Z1194,Z4937,Z1194,Z1194⟩,⟨Z2148,(R (R Z7475 u52 52) u116 116),Z2148,Z2148⟩,(R u57 Z3112 57)⟩,⟨⟨Z674,Z4264,Z674,Z674⟩,⟨(R u27 Z1404 27),Z5202,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2376 u102 102),(R (R Z7825 u44 44) u108 108),(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3270⟩,⟨⟨Z768,Z4640,Z768,Z768⟩,⟨(R u27 Z1564 27),Z6916,(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2594,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3495,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z803 u8 8),Z4732,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1626,Z6986,Z1626,Z1626⟩,(R u101 Z2740 101)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3756,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z4842 u8 8) u72 72),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u104 Z1845 104),Z7304,(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R Z2907 u116 116)⟩,⟨⟨(R u91 Z550 91),(R (R Z4020 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1234,Z5095,Z1234,Z1234⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z7682 u52 52) u116 116),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,Z3183⟩,⟨⟨Z700,Z4416,Z700,Z700⟩,⟨(R u85 Z1487 85),Z5796,(R u85 Z1487 85),(R u85 Z1487 85)⟩,Z2421,Z3300⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3589,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z4761 u8 8) u72 72),(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1647,(R (R Z7032 u52 52) u116 116),Z1647,Z1647⟩,Z2784⟩,⟨⟨Z343,Z3816,Z343,Z343⟩,⟨(R u85 Z1129 85),(R (R Z4866 u8 8) u72 72),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u37 Z1971 37),(R (R Z7378 u44 44) u108 108),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z2951 57)⟩,⟨⟨Z602,Z4088,Z602,Z602⟩,⟨(R Z1330 u25 25),Z5137,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u101 Z2311 101),(R (R Z7748 u44 44) u108 108),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3204⟩,⟨⟨Z716,Z4524,Z716,Z716⟩,⟨Z1521,(R (R Z6822 u44 44) u108 108),Z1521,Z1521⟩,Z2465,Z3317⟩⟩,⟨⟨⟨Z88,Z3637,Z88,Z88⟩,⟨(R u27 Z954 27),(R (R Z4784 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z7178,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2829⟩,⟨⟨Z459,Z3859,Z459,Z459⟩,⟨(R u85 Z1177 85),(R (R Z4896 u8 8) u72 72),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u121 Z2106 121),(R (R Z7440 u52 52) u116 116),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R (R Z3074 u52 52) u59 59)⟩,⟨⟨Z647,Z4180,Z647,Z647⟩,⟨(R u91 Z1390 91),Z5180,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2353 u38 38),(R (R Z7780 u44 44) u108 108),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3257⟩,⟨⟨Z749,Z4588,Z749,Z749⟩,⟨Z1545,(R (R Z6868 u44 44) u108 108),Z1545,Z1545⟩,Z2541,Z3378⟩⟩,⟨⟨⟨Z161,Z3710,Z161,Z161⟩,⟨Z1021,(R (R Z4807 u8 8) u72 72),Z1021,Z1021⟩,⟨Z1773,(R (R Z7258 u44 44) u108 108),Z1773,Z1773⟩,Z2863⟩,⟨⟨Z501,Z3883,Z501,Z501⟩,⟨Z1205,Z5003,Z1205,Z1205⟩,⟨Z2161,Z7633,Z2161,Z2161⟩,(R u121 Z3137 121)⟩,⟨⟨Z678,Z4288,Z678,Z678⟩,⟨(R u91 Z1424 91),Z5367,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2381 u102 102),(R (R (R (R Z7829 u44 44) u52 52) u108 108) u116 116),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3275⟩,⟨⟨Z773,Z4660,Z773,Z773⟩,⟨(R u27 Z1571 27),Z6926,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2632,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3546,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z810,(R (R Z4736 u8 8) u72 72),Z810,Z810⟩,⟨Z1630,(R (R Z7002 u44 44) u108 108),Z1630,Z1630⟩,Z2753⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3762,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u18 Z1107 18),(R (R Z4848 u8 8) u72 72),(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨(R (R Z1868 u108 108) u116 116),Z7343,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u91 Z558 91),(R (R Z4032 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1242,Z5100,Z1242,Z1242⟩,⟨(R Z2222 u123 123),(R (R Z7693 u52 52) u116 116),(R Z2222 u123 123),(R Z2222 u123 123)⟩,Z3192⟩,⟨⟨Z704,Z4448,Z704,Z704⟩,⟨Z1501,Z5870,Z1501,Z1501⟩,(R Z2433 u103 103),Z3304⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3596,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u18 Z892 18),(R (R Z4766 u8 8) u72 72),(R u18 Z892 18),(R u18 Z892 18)⟩,⟨Z1651,Z7062,Z1651,Z1651⟩,(R Z2800 u102 102)⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z3824,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨Z1136,(R (R Z4873 u8 8) u72 72),Z1136,Z1136⟩,⟨(R u104 Z2054 104),(R (R Z7382 u44 44) u108 108),(R u104 Z2054 104),(R u104 Z2054 104)⟩,(R u121 Z2973 121)⟩,⟨⟨Z612,Z4108,Z612,Z612⟩,⟨(R (R Z1355 u82 82) u89 89),Z5155,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u101 Z2320 101),(R (R Z7752 u44 44) u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3208⟩,⟨⟨Z720,Z4540,Z720,Z720⟩,⟨Z1527,(R (R Z6835 u52 52) u116 116),Z1527,Z1527⟩,(R u104 Z2475 104),Z3337⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3644,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z971 91),(R (R Z4790 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1712,Z7187,Z1712,Z1712⟩,Z2837⟩,⟨⟨Z478,Z3863,Z478,Z478⟩,⟨Z1182,(R (R Z4900 u8 8) u72 72),Z1182,Z1182⟩,⟨Z2135,Z7450,Z2135,Z2135⟩,(R (R Z3100 u116 116) u123 123)⟩,⟨⟨(R Z665 u69 69),Z4220,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1396 27),Z5188,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2358,Z7794,Z2358,Z2358⟩,(R Z3262 u123 123)⟩,⟨⟨Z754,Z4608,Z754,Z754⟩,⟨Z1549,(R (R Z6879 u52 52) u116 116),Z1549,Z1549⟩,Z2573,Z3385⟩⟩,⟨⟨⟨Z165,Z3722,Z165,Z165⟩,⟨(R (R Z1038 u82 82) u116 116),(R (R Z4812 u8 8) u72 72),(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨Z1791,(R (R (R (R Z7274 u44 44) u52 52) u108 108) u116 116),Z1791,Z1791⟩,(R Z2881 u52 52)⟩,⟨⟨Z508,(R (R Z3979 u8 8) u72 72),Z508,Z508⟩,⟨Z1212,Z5065,Z1212,Z1212⟩,⟨(R Z2165 u108 108),(R (R Z7648 u52 52) u116 116),(R Z2165 u108 108),(R Z2165 u108 108)⟩,(R u121 Z3144 121)⟩,⟨⟨Z682,Z4308,Z682,Z682⟩,⟨(R u91 Z1428 91),Z5479,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2392,Z7835,Z2392,Z2392⟩,Z3279⟩,⟨⟨Z777,Z4676,Z777,Z777⟩,⟨(R u91 Z1585 91),Z6935,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R (R Z2644 u116 116) u123 123),Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3564,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z819,(R (R Z4749 u8 8) u72 72),Z819,Z819⟩,⟨Z1635,(R (R Z7019 u44 44) u108 108),Z1635,Z1635⟩,Z2768⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3786,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1111,(R (R Z4853 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u37 Z1885 37),(R (R Z7355 u44 44) u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2940 121)⟩,⟨⟨Z576,(R (R Z4044 u8 8) u72 72),Z576,Z576⟩,⟨(R Z1250 u72 72),Z5116,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u37 Z2284 37),(R (R Z7713 u44 44) u108 108),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3196⟩,⟨⟨Z708,Z4472,Z708,Z708⟩,⟨Z1510,(R (R Z6757 u44 44) u108 108),Z1510,Z1510⟩,Z2439,Z3308⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3614,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u18 Z901 18),(R (R Z4773 u8 8) u72 72),(R u18 Z901 18),(R u18 Z901 18)⟩,⟨Z1655,(R (R Z7124 u52 52) u116 116),Z1655,Z1655⟩,(R Z2805 u102 102)⟩,⟨⟨(R u1 Z415 1),Z3830,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1148,(R (R Z4881 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),Z7386,(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104)⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z616 u108 108),Z4131,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1363 27),Z5163,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2330,(R (R Z7759 u52 52) u116 116),Z2330,Z2330⟩,Z3219⟩,⟨⟨Z724,Z4556,Z724,Z724⟩,⟨Z1534,Z6850,Z1534,Z1534⟩,(R Z2484 u108 108),Z3352⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3656,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z980 91),(R (R Z4797 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1737 u38 38),Z7199,(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2847⟩,⟨⟨Z484,Z3873,Z484,Z484⟩,⟨(R u85 Z1187 85),Z4906,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R Z2139 u44 44),(R (R (R (R Z7470 u44 44) u52 52) u108 108) u116 116),(R Z2139 u44 44),(R Z2139 u44 44)⟩,Z3105⟩,⟨⟨(R Z670 u69 69),Z4244,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1400 27),Z5192,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2367,(R (R Z7821 u44 44) u108 108),Z2367,Z2367⟩,Z3266⟩,⟨⟨Z759,Z4624,Z759,Z759⟩,⟨(R u27 Z1554 27),Z6906,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R (R Z2590 u82 82) u116 116),Z3412⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3743,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u85 Z1070 85),(R (R Z4819 u8 8) u72 72),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1813 u103 103),(R (R Z7279 u52 52) u116 116),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2889⟩,⟨⟨Z512,(R (R Z3988 u8 8) u72 72),Z512,Z512⟩,⟨(R Z1222 u8 8),Z5071,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2169 u108 108),(R (R Z7668 u44 44) u108 108),(R Z2169 u108 108),(R Z2169 u108 108)⟩,Z3172⟩,⟨⟨Z687,Z4348,Z687,Z687⟩,⟨(R (R Z1469 u21 21) u25 25),Z5497,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨Z2406,(R (R Z7844 u52 52) u116 116),Z2406,Z2406⟩,Z3283⟩,⟨⟨Z787,Z4692,Z787,Z787⟩,⟨(R u91 Z1592 91),Z6971,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u37 Z2708 37),Z3463⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3473,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z799 u8 8),Z4720,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1620,Z6979,Z1620,Z1620⟩,(R u101 Z2734 101)⟩,⟨⟨(R Z193 u72 72),Z3750,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z4829 u8 8) u72 72),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R (R Z1840 u40 40) u44 44),(R (R Z7300 u44 44) u108 108),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,Z2900⟩,⟨⟨(R u91 Z544 91),(R (R Z4008 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1227 u8 8),Z5090,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2207,(R (R Z7674 u52 52) u116 116),Z2207,Z2207⟩,Z3179⟩,⟨⟨Z694,Z4400,Z694,Z694⟩,⟨(R u85 Z1481 85),Z5747,(R u85 Z1481 85),(R u85 Z1481 85)⟩,Z2414,Z3295⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3577,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z828 u72 72),(R (R Z4756 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1643,Z7026,Z1643,Z1643⟩,(R Z2778 u38 38)⟩,⟨⟨(R Z322 u8 8),Z3811,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 Z1123 85),(R (R Z4860 u8 8) u72 72),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R Z7366 u52 52) u116 116),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,(R u57 Z2948 57)⟩,⟨⟨Z592,Z4076,Z592,Z592⟩,⟨Z1323,Z5134,Z1323,Z1323⟩,⟨(R u101 Z2304 101),(R (R Z7719 u52 52) u116 116),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3201⟩,⟨⟨Z713,Z4512,Z713,Z713⟩,⟨Z1518,Z6776,Z1518,Z1518⟩,(R (R Z2461 u40 40) u44 44),Z3313⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3632,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z936,(R (R Z4781 u8 8) u72 72),Z936,Z936⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7167 u52 52) u116 116),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2819⟩,⟨⟨(R u65 Z441 65),Z3841,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1168,(R (R Z4888 u8 8) u72 72),Z1168,Z1168⟩,⟨(R u121 Z2096 121),Z7431,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2982 121)⟩,⟨⟨Z642,Z4160,Z642,Z642⟩,⟨(R u91 Z1381 91),Z5176,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2348,(R (R Z7777 u44 44) u108 108),Z2348,Z2348⟩,Z3240⟩,⟨⟨Z737,Z4576,Z737,Z737⟩,⟨Z1540,(R (R (R (R Z6865 u44 44) u52 52) u108 108) u116 116),Z1540,Z1540⟩,(R u121 Z2523 121),Z3373⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3668,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u18 Z1000 18),(R (R Z4804 u8 8) u72 72),(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨Z1762,(R (R Z7250 u44 44) u108 108),Z1762,Z1762⟩,(R Z2858 u103 103)⟩,⟨⟨Z497,Z3880,Z497,Z497⟩,⟨Z1199,Z4943,Z1199,Z1199⟩,⟨Z2150,Z7476,Z2150,Z2150⟩,(R u57 Z3118 57)⟩,⟨⟨Z675,Z4272,Z675,Z675⟩,⟨(R u91 Z1421 91),Z5204,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2377 u102 102),(R (R Z7826 u44 44) u108 108),(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3271⟩,⟨⟨Z770,Z4648,Z770,Z770⟩,⟨(R u27 Z1565 27),Z6917,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2606,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3508,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z806,(R (R Z4733 u8 8) u72 72),Z806,Z806⟩,⟨Z1627,(R (R Z6988 u52 52) u116 116),Z1627,Z1627⟩,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z247,Z3757,Z247,Z247⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z4843 u8 8) u72 72),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1848,(R (R Z7336 u44 44) u108 108),Z1848,Z1848⟩,(R u57 Z2917 57)⟩,⟨⟨(R u91 Z554 91),(R (R Z4023 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1236,Z5096,Z1236,Z1236⟩,⟨(R (R Z2219 u108 108) u123 123),Z7686,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,Z3186⟩,⟨⟨Z701,Z4432,Z701,Z701⟩,⟨(R u85 Z1493 85),Z5805,(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R Z2429 u103 103),Z3301⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3591,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z4762 u8 8) u72 72),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1648,(R (R Z7033 u52 52) u116 116),Z1648,Z1648⟩,Z2790⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3817,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u85 Z1130 85),(R (R Z4867 u8 8) u72 72),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u37 Z1972 37),(R (R (R (R Z7379 u44 44) u52 52) u108 108) u116 116),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2952 57)⟩,⟨⟨Z603,Z4092,Z603,Z603⟩,⟨Z1345,Z5139,Z1345,Z1345⟩,⟨(R u101 Z2313 101),(R (R Z7749 u44 44) u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3205⟩,⟨⟨Z717,Z4528,Z717,Z717⟩,⟨Z1524,(R (R Z6825 u52 52) u116 116),Z1524,Z1524⟩,(R u104 Z2469 104),Z3319⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3639,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z964 91),(R (R Z4786 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7181 u44 44) u108 108),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2830⟩,⟨⟨Z471,Z3860,Z471,Z471⟩,⟨(R u85 Z1178 85),(R (R Z4897 u8 8) u72 72),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2112,(R (R Z7446 u44 44) u108 108),Z2112,Z2112⟩,(R (R Z3075 u44 44) u59 59)⟩,⟨⟨Z648,Z4184,Z648,Z648⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5181,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R Z2354 u38 38),(R (R Z7781 u44 44) u108 108),(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R Z3258 u123 123)⟩,⟨⟨Z751,Z4592,Z751,Z751⟩,⟨Z1546,(R (R Z6870 u52 52) u116 116),Z1546,Z1546⟩,Z2547,Z3380⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3716,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1032,(R (R Z4809 u8 8) u72 72),Z1032,Z1032⟩,⟨Z1775,(R (R Z7261 u52 52) u116 116),Z1775,Z1775⟩,Z2868⟩,⟨⟨Z504,Z3884,Z504,Z504⟩,⟨Z1206,Z5057,Z1206,Z1206⟩,⟨Z2162,(R (R Z7636 u44 44) u108 108),Z2162,Z2162⟩,(R u121 Z3138 121)⟩,⟨⟨Z679,Z4292,Z679,Z679⟩,⟨(R u91 Z1425 91),Z5371,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2382,(R (R Z7830 u44 44) u108 108),Z2382,Z2382⟩,Z3276⟩,⟨⟨Z774,Z4664,Z774,Z774⟩,⟨(R u27 Z1572 27),Z6927,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2639,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3550,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z813,(R (R Z4738 u8 8) u72 72),Z813,Z813⟩,⟨Z1631,(R (R Z7016 u44 44) u108 108),Z1631,Z1631⟩,Z2758⟩,⟨⟨(R Z272 u38 38),Z3763,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u18 Z1108 18),(R (R Z4849 u8 8) u72 72),(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R u37 Z1879 37),(R (R Z7346 u44 44) u108 108),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2932 121)⟩,⟨⟨Z560,(R (R Z4036 u8 8) u72 72),Z560,Z560⟩,⟨Z1245,Z5101,Z1245,Z1245⟩,⟨Z2276,(R (R Z7698 u44 44) u108 108),Z2276,Z2276⟩,Z3193⟩,⟨⟨Z705,Z4456,Z705,Z705⟩,⟨Z1503,Z5871,Z1503,Z1503⟩,(R Z2434 u103 103),Z3305⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3603,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 Z894 18),(R (R Z4767 u8 8) u72 72),(R u18 Z894 18),(R u18 Z894 18)⟩,⟨Z1652,(R (R Z7075 u44 44) u108 108),Z1652,Z1652⟩,(R Z2802 u102 102)⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3825,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1137,(R (R Z4874 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u104 (R (R Z2058 u102 102) u103 103) 104),Z7383,(R u104 (R (R Z2058 u102 102) u103 103) 104),(R u104 (R (R Z2058 u102 102) u103 103) 104)⟩,(R u121 Z2974 121)⟩,⟨⟨(R Z613 u108 108),Z4112,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1356 u89 89),Z5159,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u101 Z2322 101),(R (R Z7753 u44 44) u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3209⟩,⟨⟨Z721,Z4544,Z721,Z721⟩,⟨Z1528,(R (R Z6841 u44 44) u108 108),Z1528,Z1528⟩,(R u104 Z2476 104),Z3339⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3645,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z973 91),(R (R Z4792 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1726,(R (R Z7195 u44 44) u108 108),Z1726,Z1726⟩,Z2839⟩,⟨⟨Z480,Z3864,Z480,Z480⟩,⟨Z1183,(R (R Z4901 u8 8) u72 72),Z1183,Z1183⟩,⟨Z2136,(R (R Z7454 u44 44) u108 108),Z2136,Z2136⟩,(R (R Z3101 u108 108) u123 123)⟩,⟨⟨(R Z666 u69 69),Z4224,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1397 27),Z5189,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2359,(R (R Z7818 u44 44) u108 108),Z2359,Z2359⟩,(R Z3263 u123 123)⟩,⟨⟨Z755,Z4612,Z755,Z755⟩,⟨Z1550,(R (R Z6894 u44 44) u108 108),Z1550,Z1550⟩,Z2584,Z3386⟩⟩,⟨⟨⟨Z176,Z3724,Z176,Z176⟩,⟨(R (R Z1039 u82 82) u116 116),(R (R Z4813 u8 8) u72 72),(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨Z1799,(R (R Z7275 u44 44) u108 108),Z1799,Z1799⟩,(R (R Z2884 u40 40) u52 52)⟩,⟨⟨Z509,(R (R Z3980 u8 8) u72 72),Z509,Z509⟩,⟨Z1214,Z5066,Z1214,Z1214⟩,⟨(R Z2166 u108 108),(R (R Z7653 u44 44) u108 108),(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R u121 Z3150 121)⟩,⟨⟨Z684,Z4320,Z684,Z684⟩,⟨(R u91 Z1429 91),Z5488,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2401,(R (R Z7837 u52 52) u116 116),Z2401,Z2401⟩,Z3280⟩,⟨⟨Z780,Z4680,Z780,Z780⟩,⟨(R u91 Z1586 91),(R (R Z6939 u44 44) u108 108),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R Z2646 u123 123),Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3569,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z822,(R (R Z4751 u8 8) u72 72),Z822,Z822⟩,⟨Z1636,(R (R Z7021 u44 44) u108 108),Z1636,Z1636⟩,Z2771⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3787,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u18 Z1112 18),(R (R Z4855 u8 8) u72 72),(R u18 Z1112 18),(R u18 Z1112 18)⟩,⟨(R (R u37 Z1888 37) u38 38),Z7356,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u121 Z2942 121)⟩,⟨⟨Z577,(R (R Z4048 u8 8) u72 72),Z577,Z577⟩,⟨(R Z1251 u72 72),Z5128,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u37 Z2285 37),(R (R (R (R Z7714 u44 44) u52 52) u108 108) u116 116),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3197⟩,⟨⟨Z709,Z4476,Z709,Z709⟩,⟨Z1511,(R (R Z6760 u52 52) u116 116),Z1511,Z1511⟩,Z2445,Z3309⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3615,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u18 Z904 18),(R (R Z4775 u8 8) u72 72),(R u18 Z904 18),(R u18 Z904 18)⟩,⟨Z1656,(R (R Z7133 u52 52) u116 116),Z1656,Z1656⟩,Z2806⟩,⟨⟨(R u1 Z417 1),Z3833,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1154,(R (R Z4882 u8 8) u72 72),Z1154,Z1154⟩,⟨(R u104 (R (R Z2063 u72 72) u102 102) 104),(R (R Z7388 u52 52) u116 116),(R u104 (R (R Z2063 u72 72) u102 102) 104),(R u104 (R (R Z2063 u72 72) u102 102) 104)⟩,(R u121 Z2978 121)⟩,⟨⟨(R Z617 u108 108),Z4132,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u27 Z1371 27),Z5165,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2335,(R (R Z7763 u52 52) u116 116),Z2335,Z2335⟩,Z3225⟩,⟨⟨Z726,Z4560,Z726,Z726⟩,⟨Z1536,(R (R Z6852 u52 52) u116 116),Z1536,Z1536⟩,(R u57 Z2490 57),Z3353⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3661,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z982 91),(R (R Z4798 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1752,(R (R Z7231 u44 44) u108 108),Z1752,Z1752⟩,Z2850⟩,⟨⟨Z485,Z3874,Z485,Z485⟩,⟨(R u85 Z1189 85),Z4910,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R Z2140 u44 44),(R (R Z7471 u44 44) u108 108),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u57 Z3106 57)⟩,⟨⟨Z671,Z4252,Z671,Z671⟩,⟨(R u27 Z1401 27),Z5193,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2368,(R (R Z7822 u44 44) u108 108),Z2368,Z2368⟩,Z3267⟩,⟨⟨Z764,Z4628,Z764,Z764⟩,⟨(R u27 Z1558 27),(R (R Z6910 u44 44) u108 108),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R (R Z2591 u82 82) u116 116),Z3413⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3745,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u85 Z1072 85),(R (R Z4822 u8 8) u72 72),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R Z1814 u103 103),Z7280,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u104 Z2893 104)⟩,⟨⟨(R u27 Z518 27),(R (R Z3992 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1223,Z5072,Z1223,Z1223⟩,⟨Z2170,(R (R (R (R Z7669 u44 44) u52 52) u108 108) u116 116),Z2170,Z2170⟩,Z3173⟩,⟨⟨Z688,Z4380,Z688,Z688⟩,⟨(R Z1470 u25 25),Z5507,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2407,Z7846,Z2407,Z2407⟩,Z3284⟩,⟨⟨Z789,Z4700,Z789,Z789⟩,⟨(R u91 Z1596 91),Z6972,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u37 Z2712 37),Z3465⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27510 ok27510)
