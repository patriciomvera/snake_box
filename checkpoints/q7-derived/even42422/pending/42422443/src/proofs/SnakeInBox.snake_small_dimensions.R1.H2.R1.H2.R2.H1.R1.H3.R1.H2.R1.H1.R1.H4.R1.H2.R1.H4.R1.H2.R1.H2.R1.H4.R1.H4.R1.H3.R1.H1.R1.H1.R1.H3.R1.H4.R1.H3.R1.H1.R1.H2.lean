import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s37521 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140203773386943) (lf 57349) (lf 57349)) (node (lf 123708011454617) (lf 1135030261064368224) (lf 123708011454617) (lf 123708011454617)) (node (lf 8523341855) (lf 12013649934) (lf 8523341855) (lf 8523341855)) (node (lf 16443580645) (lf 8117306060842591354894) (lf 16443580645) (lf 16443580645))) (node (node (lf 113811198828687) (lf 3211535) (lf 113811198828687) (lf 113811198828687)) (node (lf 128654538801314) (lf 9371954879332323426328) (lf 128654538801314) (lf 128654538801314)) (node (lf 1925327) (lf 1153019920428040206) (lf 1925327) (lf 1925327)) (node (lf 1941613) (lf 7305703374689027883040) (lf 1941613) (lf 1941613))) (node (node (lf 88520954929301) (lf 3359067) (lf 88520954929301) (lf 88520954929301)) (node (lf 106114751783085) (lf 7084324435803647606824) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510272537) (lf 140747018862606) (lf 6510272537) (lf 6510272537)) (lf 132507192107241)) (node (node (lf 121506572181645) (lf 954846693550620696) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953526441) (lf 9150620984139798331438) (lf 12953526441) (lf 12953526441)) (node (lf 105785658228184424664186958) (lf 122060555403356) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 8121032761))) (node (node (node (lf 1204359) (lf 70927023611969) (lf 1204359) (lf 1204359)) (node (lf 88255274414894044227608610) (lf 8264843990133075312664) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 35737953509409) (lf 11811577904) (lf 35737953509409) (lf 35737953509409)) (node (lf 131407143297191) (lf 8781695092272004923406) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1204243) (lf 3440927) (lf 1204243) (lf 1204243)) (node (lf 12685025453) (lf 9150341751067296202780) (lf 12685025453) (lf 12685025453)) (node (lf 16040845519) (lf 1044923081459916832) (lf 16040845519) (lf 16040845519)) (node (lf 139104127590573) (lf 8117414159328276348964) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 120407194837147) (lf 3260781) (lf 120407194837147) (lf 120407194837147)) (node (lf 8855301943827497320592) (lf 8855392010868080934952) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6376104027) (lf 103364428267546) (lf 6376104027) (lf 6376104027)) (lf 17248952553)) (node (node (lf 86441664369572614550765582) (lf 1116978479159509020) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819325083) (lf 8265105220901695832128) (lf 12819325083) (lf 12819325083)) (node (lf 140202699579551) (lf 5903624713299868942348) (lf 140202699579551) (lf 140202699579551)) (lf 16980598971))) (node (node (node (lf 2617368583) (lf 141304359002337) (lf 2617368583) (lf 2617368583)) (node (lf 3154452519) (lf 8486258962213521129496) (lf 3154452519) (lf 3154452519)) (node (lf 141300197695665) (lf 14898937907) (lf 141300197695665) (lf 141300197695665)) (node (lf 8121032805) (lf 8117414150532183326740) (lf 8121032805) (lf 8121032805))) (node (node (lf 86321931657363) (lf 3375413) (lf 86321931657363) (lf 86321931657363)) (node (lf 130304812884133) (lf 7896071240443822080028) (lf 130304812884133) (lf 130304812884133)) (node (lf 14698586323) (lf 1044938479656304700) (lf 14698586323) (lf 14698586323)) (node (lf 110621361578709332567834702) (lf 8781641074365243818044) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 51129237069845) (lf 3187075) (lf 51129237069845) (lf 51129237069845)) (node (lf 103916265447573) (lf 9372026945722454507560) (lf 103916265447573) (lf 103916265447573)) (node (lf 1810525) (lf 130852622024736) (lf 1810525) (lf 1810525)) (lf 2056403)) (node (node (lf 8191210140627843104918) (lf 1026913083681701928) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723570810925) (lf 8855446078252865290324) (lf 68723570810925) (lf 68723570810925)) (node (lf 70925010313249) (lf 8117288045344570212364) (lf 70925010313249) (lf 70925010313249)) (lf 141304224768221))) (node (node (node (lf 95118293082253) (lf 9482770506747171700928) (lf 95118293082253) (lf 95118293082253)) (node (lf 101716705222821) (lf 7896071238244798824472) (lf 101716705222821) (lf 101716705222821)) (node (lf 1630279) (lf 806234502648332300) (lf 1630279) (lf 1630279)) (node (lf 1080992019110461608) (lf 8707601877799440515098) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 7822230220957885309074) (lf 3326269) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16040452263) (lf 9150611967044938924060) (lf 16040452263) (lf 16040452263)) (node (lf 1098999269653364884) (lf 127552744914956) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 9372026984762366017710)) (node (node (lf 88521223397517) (lf 774711499381112872) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564839) (lf 8265105209906579554348) (lf 1564839) (lf 1564839)) (node (lf 139103322218709) (lf 129754184122416) (lf 139103322218709) (lf 139103322218709)) (lf 16980549861)) (node (node (lf 10625756967207516225564) (lf 1008908580776837178) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139101174472861) (lf 9372026976508780085344) (lf 139101174472861) (lf 139101174472861)) (node (lf 15369789603) (lf 8707908114877520871436) (lf 15369789603) (lf 15369789603)) (lf 9445872513900345131196)))) (node (node (node (node (lf 548869) (lf 9445881518900173848766) (lf 548869) (lf 548869)) (node (lf 8265006124671624773784) (lf 1135039057157390448) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 17114341567) (lf 9933086740) (lf 17114341567) (lf 17114341567)) (node (lf 15906676901) (lf 8560081961807954444302) (lf 15906676901) (lf 15906676901))) (node (node (lf 927837191354318991) (lf 3178773) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1417261) (lf 9298239960631389061144) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 806232304564568090) (lf 7449731143) (lf 7449731143)) (node (lf 13429788193594314407980) (lf 8707709967489032486944) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 828750302635278484) (lf 3277149) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 132503030849705) (lf 9150359772062875484200) (lf 132503030849705) (lf 132503030849705)) (node (lf 794709) (lf 96766955749396) (lf 794709) (lf 794709)) (lf 141303419363561)) (node (node (lf 8117288054694580748428) (lf 1080947483117223960) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 16711622825) (lf 8855301945472603127860) (lf 16711622825) (lf 16711622825)) (node (lf 105785658223678075989245982) (lf 140752253354076) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 9445854497302812360888))) (node (node (node (lf 1089541) (lf 70926889525345) (lf 1089541) (lf 1089541)) (node (lf 95119098552483) (lf 9371648634557661675544) (lf 95119098552483) (lf 95119098552483)) (node (lf 96718788228421268019740704) (lf 12616958003) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 9076870068535266164902) (lf 8117261028144852451348) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10403094675) (lf 3277089) (lf 10403094675) (lf 10403094675)) (node (lf 11611185293) (lf 9150359765465805717532) (lf 11611185293) (lf 11611185293)) (node (lf 15101190289) (lf 1112518861070893088) (lf 15101190289) (lf 15101190289)) (node (lf 1135037413930598572) (lf 8191345250811324891172) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 837756402579759250) (lf 3211631) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 483379) (lf 8855446054063609479208) (lf 483379) (lf 483379)) (node (lf 8255135771) (lf 127553684439066) (lf 8255135771) (lf 8255135771)) (lf 9445818464107210014896)) (node (node (lf 122606352326811) (lf 783713206245113886) (lf 122606352326811) (lf 122606352326811)) (node (lf 35738222026805) (lf 9150593972437638709312) (lf 35738222026805) (lf 35738222026805)) (node (lf 9371954918371161129118) (lf 8781316788803793485836) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 16846250171))) (node (node (node (lf 13355835527) (lf 141304358904001) (lf 13355835527) (lf 13355835527)) (node (lf 11745419427) (lf 7822194189957278826520) (lf 11745419427) (lf 11745419427)) (node (lf 9445602264933595545760) (lf 15570108467) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 66528037642281) (lf 8781641052375011262484) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 117110136283283) (lf 3522869) (lf 117110136283283) (lf 117110136283283)) (node (lf 1433647) (lf 9150449837458353291292) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 1112518865902731368) (lf 14698569875) (lf 14698569875)) (node (lf 110621361578709332299202606) (lf 8707908146763358076998) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 18143888187405) (lf 3359103) (lf 18143888187405) (lf 18143888187405)) (node (lf 9002857885867424759956) (lf 8486285994806401679404) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12839492374438441861204) (lf 108862657576996) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 1728691)) (node (node (lf 1318945) (lf 864785696119324716) (lf 1318945) (lf 1318945)) (node (lf 106115557187765) (lf 9372062998708729348180) (lf 106115557187765) (lf 106115557187765)) (node (lf 123710025212065) (lf 6936768482219049484300) (lf 123710025212065) (lf 123710025212065)) (lf 139105067049149))) (node (node (node (lf 94568470151309) (lf 9482761497348356702400) (lf 94568470151309) (lf 94568470151309)) (node (lf 8560118009301034123428) (lf 7896161310237346398232) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 117661570228358) (lf 1112497969007476748) (lf 117661570228358) (lf 117661570228358)) (node (lf 7449976939) (lf 8117414153830718210074) (lf 7449976939) (lf 7449976939))) (node (node (lf 1237015) (lf 3440961) (lf 1237015) (lf 1237015)) (node (lf 131403384938639) (lf 9298239962830412316700) (lf 131403384938639) (lf 131403384938639)) (node (lf 122609976631447) (lf 81373390077966) (lf 122609976631447) (lf 122609976631447)) (lf 9372022478413690945710)) (node (node (lf 103914386186389) (lf 1135030259721961539) (lf 103914386186389) (lf 103914386186389)) (node (lf 2023591) (lf 9298167914032467279916) (lf 2023591) (lf 2023591)) (node (lf 1135030266232520916) (lf 120958896275516) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 16443547829)) (node (node (lf 106113677910173) (lf 1035933477075992640) (lf 106113677910173) (lf 106113677910173)) (node (lf 139100905906333) (lf 8855473108646722584676) (lf 139100905906333) (lf 139100905906333)) (node (lf 1876069) (lf 5682263785514463297550) (lf 1876069) (lf 1876069)) (lf 9445872510601273245884)))) (node (node (node (node (lf 155659) (lf 70927023841393) (lf 155659) (lf 155659)) (node (lf 1351843) (lf 1144052853481914492) (lf 1351843) (lf 1351843)) (node (lf 12819226783) (lf 10737836064) (lf 12819226783) (lf 12819226783)) (node (lf 61029942616135) (lf 8117459183229922230286) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 9731956877) (lf 3326229) (lf 9731956877) (lf 9731956877)) (node (lf 33538393350157) (lf 8264852999531353325596) (lf 33538393350157) (lf 33538393350157)) (node (lf 7449731087) (lf 846775146571595802) (lf 7449731087) (lf 7449731087)) (node (lf 139104396091627) (lf 8707854082677108604960) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1269787) (lf 3211615) (lf 1269787) (lf 1269787)) (node (lf 132504104607917) (lf 8264952085320225423400) (lf 132504104607917) (lf 132504104607917)) (node (lf 696345) (lf 122055723565076) (lf 696345) (lf 696345)) (lf 141303419363505)) (node (node (lf 1302559) (lf 711654512695427100) (lf 1302559) (lf 1302559)) (node (lf 94905178124558541550665754) (lf 9150666023434607001652) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123710025162959) (lf 140752387571806) (lf 123710025162959) (lf 123710025162959)) (lf 2056315))) (node (node (node (lf 10000375941) (lf 70926620958785) (lf 10000375941) (lf 10000375941)) (node (lf 125905692598437) (lf 7084261376612771282968) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197744817) (lf 13288128563) (lf 141300197744817) (lf 141300197744817)) (node (lf 57731273498665) (lf 6493974571253223391252) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 14161240211) (lf 3309861) (lf 14161240211) (lf 14161240211)) (node (lf 15906218125) (lf 8855220867485170778140) (lf 15906218125) (lf 15906218125)) (node (lf 15034073232) (lf 990890335318802468) (lf 15034073232) (lf 15034073232)) (node (lf 69826572574823) (lf 8117459201921619902512) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 981886983952621714) (lf 3482023) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1466531) (lf 8486529186987256873000) (lf 1466531) (lf 1466531)) (node (lf 16846135515) (lf 90170691190816) (lf 16846135515) (lf 16846135515)) (lf 2007267)) (node (node (lf 122606352326799) (lf 963857191340261406) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723570860085) (lf 9298239982621621616704) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510338141) (lf 7305604284502109274124) (lf 6510338141) (lf 6510338141)) (lf 68727732019293))) (node (node (node (lf 106507) (lf 141304224751809) (lf 106507) (lf 106507)) (node (lf 15503515783) (lf 8855211858086892765208) (lf 15503515783) (lf 15503515783)) (node (lf 581699) (lf 15839158380) (lf 581699) (lf 581699)) (node (lf 136904835916005) (lf 8781713109969049321492) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 99516071190661) (lf 3473719) (lf 99516071190661) (lf 99516071190661)) (node (lf 12819243183) (lf 8855401011470265925660) (lf 12819243183) (lf 12819243183)) (node (lf 7852499029) (lf 84671790792716) (lf 7852499029) (lf 7852499029)) (node (lf 140203907735783) (lf 9445732885811436437596) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 51129505521677) (lf 3506559) (lf 51129505521677) (lf 51129505521677)) (node (lf 1515699) (lf 7822284272944942678060) (lf 1515699) (lf 1515699)) (node (lf 12839492372788973043740) (lf 129753378816036) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 8389566565)) (node (node (lf 35736342749209) (lf 1080958478233501740) (lf 35736342749209) (lf 35736342749209)) (node (lf 139100906021045) (lf 8855473100950141190230) (lf 139100906021045) (lf 139100906021045)) (node (lf 17248821469) (lf 8191246158425383026700) (lf 17248821469) (lf 17248821469)) (lf 141304224653533))) (node (node (node (lf 9961593097067773902854) (lf 3383707) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1044936280432255140) (lf 8265105198911463276568) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 860231) (lf 806232303759261710) (lf 860231) (lf 860231)) (node (lf 15906726115) (lf 8781650062872800903194) (lf 15906726115) (lf 15906726115))) (node (node (lf 14429659287) (lf 3424585) (lf 14429659287) (lf 14429659287)) (node (lf 35737416622125) (lf 9372080982320913285148) (lf 35737416622125) (lf 35737416622125)) (node (lf 1108003719927611542) (lf 96766553096206) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 62129856946225)) (node (node (lf 121508719730843) (lf 1144050653250650179) (lf 121508719730843) (lf 121508719730843)) (node (lf 3825639449) (lf 9372026947921477763116) (lf 3825639449) (lf 3825639449)) (node (lf 1135030266232471708) (lf 130854501072956) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 974951)) (node (node (lf 123705863954585) (lf 1144019868133081152) (lf 123705863954585) (lf 123705863954585)) (node (lf 9298023808194401632412) (lf 9298240003512342544486) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 130307766132963) (lf 8191020979543525720078) (lf 130307766132963) (lf 130307766132963)) (lf 115457138711704186634616894)))) (node (node (node (node (lf 77978150488493595035746308) (lf 70927023808609) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 6420169582758764707864) (lf 1351717) (lf 1351717)) (node (lf 35738356162593) (lf 11006271524) (lf 35738356162593) (lf 35738356162593)) (node (lf 128108608643271) (lf 8707854072781503954958) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 10805715085) (lf 3277083) (lf 10805715085) (lf 10805715085)) (node (lf 59927477723173) (lf 8264898035527627112476) (lf 59927477723173) (lf 59927477723173)) (node (lf 1695887) (lf 1112479278651703328) (lf 1695887) (lf 1695887)) (node (lf 139104127639725) (lf 9445777888822361391136) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 85232590957989897477251082) (lf 3514795) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 132504104607889) (lf 8855301938875533361192) (lf 132504104607889) (lf 132504104607889)) (node (lf 8120967193) (lf 140747421515796) (lf 8120967193) (lf 8120967193)) (lf 132507057856689)) (node (node (lf 34636831121423) (lf 954848892573876252) (lf 34636831121423) (lf 34636831121423)) (node (lf 138001528627387) (lf 9298239979323086733370) (lf 138001528627387) (lf 138001528627387)) (node (lf 140202833862815) (lf 130857722298476) (lf 140202833862815) (lf 140202833862815)) (lf 8523833403))) (node (node (node (lf 1220741) (lf 116061638510494949099438144) (lf 1220741) (lf 1220741)) (node (lf 6641602578041397330052) (lf 8855148807692109463576) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115557105825) (lf 14764703795) (lf 106115557105825) (lf 106115557105825)) (node (lf 7047274537) (lf 7305649324896429572116) (lf 7047274537) (lf 7047274537))) (node (node (lf 83418980732527781374738436) (lf 3178801) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103915728511117) (lf 8264952078723155656732) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107603027) (lf 1044933531652653104) (lf 6107603027) (lf 6107603027)) (node (lf 61030076833839) (lf 8560289146082511536176) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 33537319477275) (lf 3252619) (lf 33537319477275) (lf 33537319477275)) (node (lf 33538661720085) (lf 9150620980841263448104) (lf 33538661720085) (lf 33538661720085)) (node (lf 14967070875) (lf 120957017227296) (lf 14967070875) (lf 14967070875)) (lf 2023651)) (node (node (lf 122606218043535) (lf 1144001176435408926) (lf 122606218043535) (lf 122606218043535)) (node (lf 35738221977645) (lf 9372081002112122585152) (lf 35738221977645) (lf 35738221977645)) (node (lf 6510338081) (lf 8781343810401557757964) (lf 6510338081) (lf 6510338081)) (lf 68727329366109))) (node (node (node (lf 1206980094170578948) (lf 141303956250817) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 89464347826477860678582308) (lf 8264952076524132401176) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1736836) (lf 15972884590) (lf 1736836) (lf 1736836)) (node (lf 132506789388457) (lf 8117288053041151606810) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 117108525670533) (lf 3522875) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015240155279) (lf 9150593952646429409308) (lf 105015240155279) (lf 105015240155279)) (node (lf 14295916693) (lf 103363488743436) (lf 14295916693) (lf 14295916693)) (node (lf 140203773485287) (lf 8781695136252470034526) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 51131384569877) (lf 3309953) (lf 51131384569877) (lf 51131384569877)) (node (lf 2023609) (lf 9371810775139363586092) (lf 2023609) (lf 2023609)) (node (lf 123709890977949) (lf 108863462883376) (lf 123709890977949) (lf 123709890977949)) (lf 16980582645)) (node (node (lf 53330676293661) (lf 864786795630952494) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115557138589) (lf 9150612004428334268512) (lf 106115557138589) (lf 106115557138589)) (node (lf 1153045214564941984) (lf 8707854071681992327180) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 139104664527037))) (node (node (node (lf 87420906365063) (lf 3260685) (lf 87420906365063) (lf 87420906365063)) (node (lf 12550774947) (lf 8412724187497681911832) (lf 12550774947) (lf 12550774947)) (node (lf 876611) (lf 999897533097164814) (lf 876611) (lf 876611)) (node (lf 16846282987) (lf 6936714450018637217824) (lf 16846282987) (lf 16846282987))) (node (node (lf 14429708439) (lf 3293515) (lf 14429708439) (lf 14429708439)) (node (lf 62126769446953) (lf 9298122870339612098590) (lf 62126769446953) (lf 62126769446953)) (node (lf 8120885333) (lf 122055320911886) (lf 8120885333) (lf 8120885333)) (lf 70926084186217)) (node (node (lf 103914654638221) (lf 774702708455473176) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953526453) (lf 8265105211006091182126) (lf 12953526453) (lf 12953526453)) (node (lf 53332690001951) (lf 127556637229126) (lf 53332690001951) (lf 53332690001951)) (lf 2023639)) (node (node (lf 106113677893777) (lf 1117010364996714582) (lf 106113677893777) (lf 106113677893777)) (node (lf 4362592287) (lf 9372081028500401651824) (lf 4362592287) (lf 4362592287)) (node (lf 15369789605) (lf 8707556835206096961550) (lf 15369789605) (lf 15369789605)) (lf 141304358887647))))) (node (node (node (node (node (lf 90117) (lf 9445881521099734106334) (lf 90117) (lf 90117)) (node (lf 123708011454609) (lf 1144037460319125600) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953575611) (lf 16577052686) (lf 12953575611) (lf 12953575611)) (node (lf 15638241445) (lf 7305703364793423233038) (lf 15638241445) (lf 15638241445))) (node (node (lf 783713206245908614) (lf 3260687) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 128655344124076) (lf 8855464059666025971736) (lf 128655344124076) (lf 128655344124076)) (node (lf 1925339) (lf 806229005626982420) (lf 1925339) (lf 1925339)) (node (lf 68726792478821) (lf 8191147090228696973344) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 101715631349909) (lf 3178845) (lf 101715631349909) (lf 101715631349909)) (node (lf 97318524526737) (lf 8264916056523206393896) (lf 97318524526737) (lf 97318524526737)) (node (lf 991319) (lf 84672327663636) (lf 991319) (lf 991319)) (lf 141303419363565)) (node (node (lf 121508719730837) (lf 963853892805378072) (lf 121508719730837) (lf 121508719730837)) (node (lf 12953526425) (lf 9150666020136072118318) (lf 12953526425) (lf 12953526425)) (node (lf 105784551419033653416149022) (lf 127558113624156) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 113643749955258445950943288))) (node (node (node (lf 1335431) (lf 70926889590897) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 8855139800492854706200) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 70922862469153) (lf 12013928496) (lf 70922862469153) (lf 70922862469153)) (node (lf 9076870068535266394310) (lf 5903651739295679725588) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1812111379) (lf 3490079) (lf 1812111379) (lf 1812111379)) (node (lf 11879686285) (lf 7084324429206577840156) (lf 11879686285) (lf 11879686285)) (node (lf 14966972559) (lf 1044933530578911264) (lf 14966972559) (lf 14966972559)) (node (lf 1135039063399416036) (lf 8707709969688055742500) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 120409073885339) (lf 3309933) (lf 120409073885339) (lf 120409073885339)) (node (lf 8855301943827497287824) (lf 8855401018067335692328) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 6241869907) (lf 108861986488346) (lf 6241869907) (lf 6241869907)) (lf 141303419314353)) (node (node (lf 88521357615255) (lf 1134992877669023772) (lf 88521357615255) (lf 88521357615255)) (node (lf 16845856923) (lf 9150548936441364922432) (lf 16845856923) (lf 16845856923)) (node (lf 9371954918371161194702) (lf 6936642381429482881036) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 17114816747))) (node (node (node (lf 4764852231) (lf 141304359002305) (lf 4764852231) (lf 4764852231)) (node (lf 6912548903) (lf 9150341748868272947224) (lf 6912548903) (lf 6912548903)) (node (lf 141300197630113) (lf 14899634270) (lf 141300197630113) (lf 141300197630113)) (node (lf 66527500738601) (lf 8781496937186935144468) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 99516071190675) (lf 3391797) (lf 99516071190675) (lf 99516071190675)) (node (lf 130303739076749) (lf 8265006121918684200988) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916691) (lf 1071977669606621276) (lf 14295916691) (lf 14295916691)) (node (lf 110621361578709332567834670) (lf 8781641079862801956934) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 33537051025421) (lf 3219847) (lf 33537051025421) (lf 33537051025421)) (node (lf 101716973625493) (lf 9298275998224501112872) (lf 101716973625493) (lf 101716973625493)) (node (lf 68725718605853) (lf 140748226822176) (lf 68725718605853) (lf 68725718605853)) (lf 2056371)) (node (node (lf 8191210140627843104910) (lf 1080956279210246184) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 68723570745373) (lf 9150593983432754987092) (lf 68723570745373) (lf 68723570745373)) (node (lf 8657838113) (lf 6493992581253686394892) (lf 8657838113) (lf 8657838113)) (lf 141304224768189))) (node (node (node (lf 95118293049477) (lf 9482770506747171569856) (lf 95118293049477) (lf 95118293049477)) (node (lf 128104984289445) (lf 8265006119719660945432) (lf 128104984289445) (lf 128104984289445)) (node (lf 98531217821735768159698950) (lf 806241099718197260) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1117024664621465768) (lf 8191147086930162090010) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 7822230218758660702340) (lf 3350935) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819226767) (lf 8855473069064303984668) (lf 12819226767) (lf 12819226767)) (node (lf 1761367) (lf 129751768203276) (lf 1761367) (lf 1761367)) (lf 8855513644349823500462)) (node (node (lf 103914654638235) (lf 1080956277062393896) (lf 103914654638235) (lf 103914654638235)) (node (lf 1564823) (lf 8855401020266358947884) (lf 1564823) (lf 1564823)) (node (lf 123709890928797) (lf 130853695766576) (lf 123709890928797) (lf 123709890928797)) (lf 16980549845)) (node (node (lf 10625756967207516225560) (lf 1116994971833925690) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 103915996946589) (lf 9298276029010826690656) (lf 103915996946589) (lf 103915996946589)) (node (lf 15772475619) (lf 9445777877827245113356) (lf 15772475619) (lf 15772475619)) (lf 9445872513900345000124)))) (node (node (node (node (lf 155655) (lf 9408965512754617893054) (lf 155655) (lf 155655)) (node (lf 8265006124671624773776) (lf 1144046256412147824) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12819325103) (lf 16577101844) (lf 12819325103) (lf 12819325103)) (node (lf 16443547813) (lf 8707655914397899292686) (lf 16443547813) (lf 16443547813))) (node (node (lf 927837191354310790) (lf 3195157) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 33538393350181) (lf 9372026936926361485336) (lf 33538393350181) (lf 33538393350181)) (node (lf 5302181903) (lf 806234503587856410) (lf 5302181903) (lf 5302181903)) (node (lf 13429788191944845590572) (lf 8781496943784004911136) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 101165338640532) (lf 3293533) (lf 101165338640532) (lf 101165338640532)) (node (lf 106114751783057) (lf 9371720700947792756776) (lf 106114751783057) (lf 106114751783057)) (node (lf 8120967253) (lf 103364025614356) (lf 8120967253) (lf 8120967253)) (lf 16175194345)) (node (node (lf 8117414157133615939732) (lf 1116976280136253464) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 16711622809) (lf 8855401024664405458996) (lf 16711622809) (lf 16711622809)) (node (lf 123710025195735) (lf 127558247841886) (lf 123710025195735) (lf 123710025195735)) (lf 1153058410315284664))) (node (node (node (lf 1409392645) (lf 70926889525313) (lf 1409392645) (lf 1409392645)) (node (lf 125906229436579) (lf 6198817661073102192664) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115691421873) (lf 12617932860) (lf 106115691421873) (lf 106115691421873)) (node (lf 9076870067985174806694) (lf 8707556838504631844884) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14161191059) (lf 3326241) (lf 14161191059) (lf 14161191059)) (node (lf 15906218149) (lf 9371720694350722990108) (lf 15906218149) (lf 15906218149)) (node (lf 16174932113) (lf 1153057305031344160) (lf 16174932113) (lf 16174932113)) (node (lf 1135039063399366828) (lf 8781641061171104284708) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 981871590655615122) (lf 3260783) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 417811) (lf 9150593959243499175976) (lf 417811) (lf 417811)) (node (lf 104576584825608357357961242) (lf 129752707727386) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 111830139851395718072385586)) (node (node (lf 88521357582479) (lf 810734804009386014) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738222026781) (lf 9298167925027583557696) (lf 35738222026781) (lf 35738222026781)) (node (lf 9371954918370892693662) (lf 9445399575458545303564) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 16846119099))) (node (node (node (lf 13355901063) (lf 141304358772929) (lf 13355901063) (lf 13355901063)) (node (lf 15503515811) (lf 7895981166252251250712) (lf 15503515811) (lf 15503515811)) (node (lf 9445602264933595480224) (lf 15570722920) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7584161833) (lf 9445723839029763080212) (lf 7584161833) (lf 7584161833))) (node (node (lf 86321931657349) (lf 3359031) (lf 86321931657349) (lf 86321931657349)) (node (lf 61026184060943) (lf 9298023790048298139676) (lf 61026184060943) (lf 61026184060943)) (node (lf 981902380739747986) (lf 1153049059969204328) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 110621361574202983892762670) (lf 9445777909713082318918) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 33537319477269) (lf 3383707) (lf 33537319477269) (lf 33537319477269)) (node (lf 9002839869819446395028) (lf 9150368781461153497132) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12839366271999406669852) (lf 120957285662756) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 9224480056518695862450)) (node (node (lf 18144022470681) (lf 963864887921655852) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115557187741) (lf 8855446079352376918102) (lf 106115557187741) (lf 106115557187741)) (node (lf 17248821471) (lf 8117414146134136815628) (lf 17248821471) (lf 17248821471)) (lf 141304224719085))) (node (node (node (lf 94568470126724) (lf 3162371) (lf 94568470126724) (lf 94568470126724)) (node (lf 1044931881915957412) (lf 8265096191712208519192) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 126457663250566) (lf 999897532962947084) (lf 126457663250566) (lf 126457663250566)) (node (lf 7315742819) (lf 8781641055673546145818) (lf 7315742819) (lf 7315742819))) (node (node (lf 10268893331) (lf 3547567) (lf 10268893331) (lf 10268893331)) (node (lf 131404458745999) (lf 9372026939125384740892) (lf 131404458745999) (lf 131404458745999)) (node (lf 122609976533143) (lf 84671925010446) (lf 122609976533143) (lf 122609976533143)) (lf 1974385)) (node (node (lf 121506572230805) (lf 1144037459110920259) (lf 121506572230805) (lf 121506572230805)) (node (lf 2023575) (lf 9371954890327439704108) (lf 2023575) (lf 2023575)) (node (lf 1008927827197329564) (lf 122058407919676) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 16443416757)) (node (node (lf 123705863954589) (lf 1080969473349779520) (lf 123705863954589) (lf 123705863954589)) (node (lf 7084401006900703232156) (lf 9150621013826612281444) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 59930430972003) (lf 5903624714399380570126) (lf 59930430972003) (lf 59930430972003)) (lf 2089087)))) (node (node (node (node (lf 286739) (lf 70927023841377) (lf 286739) (lf 286739)) (node (lf 15235063971) (lf 5829873772398985314328) (lf 15235063971) (lf 15235063971)) (node (lf 17114325167) (lf 12013797408) (lf 17114325167) (lf 17114325167)) (node (lf 61029808136231) (lf 8781541969884674048014) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 97317584773263) (lf 3162395) (lf 97317584773263) (lf 97317584773263)) (node (lf 59927477755949) (lf 6346436651858344083484) (lf 59927477755949) (lf 59927477755949)) (node (lf 1695943) (lf 990890334647713818) (lf 1695943) (lf 1695943)) (node (lf 132507057873069) (lf 8781641058972081029152) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 32437673631771) (lf 3277151) (lf 32437673631771) (lf 32437673631771)) (node (lf 132503030833297) (lf 9297969753449839362088) (lf 132503030833297) (lf 132503030833297)) (node (lf 8120868889) (lf 127553281785876) (lf 8120868889) (lf 8120868889)) (lf 16175194289)) (node (node (lf 18144022454287) (lf 756690508969213980) (lf 18144022454287) (lf 18144022454287)) (node (lf 11585104750433446281242) (lf 9298239976024551850036) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 140202833862871) (lf 129757942218856) (lf 140202833862871) (lf 140202833862871)) (lf 8523849851))) (node (node (node (lf 11074117765) (lf 70926084087873) (lf 11074117765) (lf 11074117765)) (node (lf 125906229469349) (lf 7822131139562495524888) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115557171377) (lf 13289021510) (lf 106115557171377) (lf 106115557171377)) (node (lf 7584161895) (lf 6936696429023057936404) (lf 7584161895) (lf 7584161895))) (node (node (lf 7748434236364146507923) (lf 3326245) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915728511141) (lf 6862999529118679597084) (lf 103915728511141) (lf 103915728511141)) (node (lf 16107815056) (lf 1062947929356861476) (lf 16107815056) (lf 16107815056)) (node (lf 62129856897071) (lf 8191246178216592326704) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1286173) (lf 3359091) (lf 1286173) (lf 1286173)) (node (lf 1466515) (lf 8855464068462118993960) (lf 1466515) (lf 1466515)) (node (lf 14832853147) (lf 96767761055776) (lf 14832853147) (lf 14832853147)) (lf 2007251)) (node (node (lf 87421577519247) (lf 1008893187614048286) (lf 87421577519247) (lf 87421577519247)) (node (lf 33539064438813) (lf 9372026958916594040896) (lf 33539064438813) (lf 33539064438813)) (node (lf 70925010329693) (lf 8117261023746805940236) (lf 70925010329693) (lf 70925010329693)) (lf 70926889492573))) (node (node (node (lf 122891) (lf 141304224686305) (lf 122891) (lf 122891)) (node (lf 1384489) (lf 9150359763266782461976) (lf 1384489) (lf 1384489)) (node (lf 680003) (lf 16577822828) (lf 680003) (lf 680003)) (node (lf 128108608659625) (lf 9445804903823055896596) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 117108257235077) (lf 3359035) (lf 117108257235077) (lf 117108257235077)) (node (lf 11879702671) (lf 9298122869240100470812) (lf 11879702671) (lf 11879702671)) (node (lf 6241820693) (lf 87970325725196) (lf 6241820693) (lf 6241820693)) (node (lf 132507192058031) (lf 8781695135152958406748) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 51131384602653) (lf 3539327) (lf 51131384602653) (lf 51131384602653)) (node (lf 1564857) (lf 8265006130714777223212) (lf 1564857) (lf 1564857)) (node (lf 12839492374438441811996) (lf 130852890460196) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 8389566517)) (node (node (lf 53328528793625) (lf 1144008873016803372) (lf 53328528793625) (lf 53328528793625)) (node (lf 103916399599773) (lf 9150666042126304673878) (lf 103916399599773) (lf 103916399599773)) (node (lf 15101304993) (lf 8560181039900245147660) (lf 15101304993) (lf 15101304993)) (lf 141304224653501))) (node (node (node (lf 9961593105863866925062) (lf 3178765) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11745468579) (lf 8855401009271242670104) (lf 11745468579) (lf 11745468579)) (node (lf 22012559430) (lf 806234502782550030) (lf 22012559430) (lf 22012559430)) (node (lf 16846266603) (lf 9445732849527552720922) (lf 16846266603) (lf 16846266603))) (node (node (lf 10671546515) (lf 3162443) (lf 10671546515) (lf 10671546515)) (node (lf 35737416622121) (lf 9371702681051725103134) (lf 35737416622121) (lf 35737416622121)) (node (lf 1108007568553853078) (lf 103363622961166) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 70926084202601)) (node (node (lf 88521223348365) (lf 702645114417414168) (lf 88521223348365) (lf 88521223348365)) (node (lf 8120639541) (lf 9298276000423524368428) (lf 8120639541) (lf 8120639541)) (node (lf 1826911) (lf 140750105870396) (lf 1826911) (lf 1826911)) (lf 2040055)) (node (node (lf 106113677910161) (lf 1144030863249358932) (lf 106113677910161) (lf 106113677910161)) (node (lf 9298023808193998979228) (lf 9372026979807314968678) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15638241507) (lf 8781316789903305113614) (lf 15638241507) (lf 15638241507)) (lf 115457101795695841518534718)))) (node (node (node (node (lf 1106053) (lf 70927023808577) (lf 1106053) (lf 1106053)) (node (lf 55528894308389) (lf 6641530511643681980440) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738221944865) (lf 12013830180) (lf 35738221944865) (lf 35738221944865)) (node (lf 131407277777095) (lf 9445723835731228196878) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11879456909) (lf 3293467) (lf 11879456909) (lf 11879456909)) (node (lf 59926403915789) (lf 8412471988117571960860) (lf 59926403915789) (lf 59926403915789)) (node (lf 14966972615) (lf 846775146974248992) (lf 14966972615) (lf 14966972615)) (node (lf 139104396091621) (lf 8117360116132747804708) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 85232590957988797898440714) (lf 3457383) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 7084346957107568115856) (lf 9150449844055423057960) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 991257) (lf 87971265249306) (lf 991257) (lf 991257)) (lf 17248952557)) (node (node (lf 52229017165839) (lf 963856091828633628) (lf 52229017165839) (lf 52229017165839)) (node (lf 12685107355) (lf 8265096213702441074752) (lf 12685107355) (lf 12685107355)) (node (lf 140202699612375) (lf 140753327095916) (lf 140202699612375) (lf 140202699612375)) (lf 17114833147))) (node (node (node (lf 1351813) (lf 116061638501487749844697152) (lf 1351813) (lf 1351813)) (node (lf 8412490009117514285188) (lf 9150296712871999160344) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197728433) (lf 14765416540) (lf 141300197728433) (lf 141300197728433)) (node (lf 66528037642341) (lf 8117306064141126238228) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 83418980840616371656237074) (lf 3211569) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 130304812916909) (lf 9297969746852769595420) (lf 130304812916909) (lf 130304812916909)) (node (lf 6107586579) (lf 1062947930162167856) (lf 6107586579) (lf 6107586579)) (node (lf 69826438324271) (lf 8707863098672456384560) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 51129505521691) (lf 3375481) (lf 51129505521691) (lf 51129505521691)) (node (lf 93091568025198314593337380) (lf 9371981909726180720680) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14698569883) (lf 122056528871456) (lf 14698569883) (lf 14698569883)) (lf 2023635)) (node (node (lf 122608365592719) (lf 774711504548495400) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723839311925) (lf 8265105231896812109908) (lf 68723839311925) (lf 68723839311925)) (node (lf 70925010329633) (lf 9445426597056309575692) (lf 70925010329633) (lf 70925010329633)) (lf 68726792364093))) (node (node (node (lf 1206988890263601156) (lf 141303956119745) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 10920940896786848227366) (lf 8855247886883911794712) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1867908) (lf 16577839214) (lf 1867908) (lf 1867908)) (node (lf 136904835899561) (lf 6493992588950267789338) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 117110136348821) (lf 3195197) (lf 117110136348821) (lf 117110136348821)) (node (lf 131404458762415) (lf 9298167905236374257692) (lf 131404458762415) (lf 131404458762415)) (node (lf 16443482325) (lf 108861046964236) (lf 16443482325) (lf 16443482325)) (node (lf 131407411994799) (lf 8781713150650979549278) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 51131384569869) (lf 83572547936280) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564851) (lf 8265096202707324796972) (lf 1564851) (lf 1564851)) (node (lf 139103053766869) (lf 120958090969136) (lf 139103053766869) (lf 139103053766869)) (lf 16712114405)) (node (node (lf 53330676293657) (lf 864790094165835828) (lf 53330676293657) (lf 53330676293657)) (node (lf 139101174472885) (lf 9298194964217533874272) (lf 139101174472885) (lf 139101174472885)) (node (lf 6913040483) (lf 8781641047976964751372) (lf 6913040483) (lf 6913040483)) (lf 139104664395965))) (node (node (node (lf 96216999387271) (lf 3293453) (lf 96216999387271) (lf 96216999387271)) (node (lf 15772115117) (lf 8855446045267516456984) (lf 15772115117) (lf 15772115117)) (node (lf 876635) (lf 1062947927880466446) (lf 876635) (lf 876635)) (node (lf 1958123) (lf 8117306070738196004896) (lf 1958123) (lf 1958123))) (node (node (lf 14429642887) (lf 3342667) (lf 14429642887) (lf 14429642887)) (node (lf 11216124826914795126824) (lf 9150593953745941037086) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 5839167513) (lf 127552879132686) (lf 5839167513) (lf 5839167513)) (lf 62129722695729)) (node (node (lf 121506840682637) (lf 810731505474502680) (lf 121506840682637) (lf 121506840682637)) (node (lf 12416622761) (lf 8855446057362144362542) (lf 12416622761) (lf 12416622761)) (node (lf 69825498701855) (lf 129755660517446) (lf 69825498701855) (lf 69825498701855)) (lf 2039929)) (node (node (lf 123705863938193) (lf 1144031962760986710) (lf 123705863938193) (lf 123705863938193)) (node (lf 8523358271) (lf 9372081032898448162936) (lf 8523358271) (lf 8523358271)) (node (lf 134706081112293) (lf 6493974567954688507918) (lf 134706081112293) (lf 134706081112293)) (lf 141304358887615))))) (node (node (node (node (node (lf 155653) (lf 9445881521099734106302) (lf 155653) (lf 155653)) (node (lf 7084274890716363292816) (lf 1117019161089736806) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12953575599) (lf 9932529684) (lf 12953575599) (lf 12953575599)) (node (lf 16443613413) (lf 8117360104038119899150) (lf 16443613413) (lf 16443613413))) (node (node (lf 927828394321764486) (lf 3293455) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 128655344107682) (lf 9371972893730832941080) (lf 128655344107682) (lf 128655344107682)) (node (lf 15705260238) (lf 846775146168942612) (lf 15705260238) (lf 15705260238)) (node (lf 13429788193594314408036) (lf 8560081971703559094304) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 828750302635278484) (lf 3195229) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 106114751783081) (lf 8412490009113151242280) (lf 106114751783081) (lf 106114751783081)) (node (lf 712729) (lf 87970862596116) (lf 712729) (lf 712729)) (lf 16175194349)) (node (node (lf 121508719730829) (lf 1008889889079164952) (lf 121508719730829) (lf 121508719730829)) (node (lf 16711688377) (lf 8855274923874838855732) (lf 16711688377) (lf 16711688377)) (node (lf 105785658228184424664121374) (lf 129757136912476) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141303956185273))) (node (node (node (lf 1335443) (lf 70926889590881) (lf 1335443) (lf 1335443)) (node (lf 88255274414894044026257412) (lf 9150287705672744402968) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 96718788228421268288241712) (lf 11812134960) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9076870068535266394278) (lf 6493947549655459119124) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5570207763) (lf 3178785) (lf 5570207763) (lf 5570207763)) (node (lf 15906250925) (lf 7895981168451274506268) (lf 15906250925) (lf 15906250925)) (node (lf 16040714383) (lf 1044923082466983968) (lf 16040714383) (lf 16040714383)) (node (lf 1080994218402152620) (lf 8781496945983028166692) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 102815008776339) (lf 3342701) (lf 102815008776339) (lf 102815008776339)) (node (lf 8855301943827363070096) (lf 8412724196293774934056) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 6241869851) (lf 120956614574106) (lf 6241869851) (lf 6241869851)) (lf 16175145137)) (node (node (lf 88521357615247) (lf 1144000076923781148) (lf 88521357615247) (lf 88521357615247)) (node (lf 9224227824150620029082) (lf 8412724209487914467392) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8265145767599913156766) (lf 7305577262904345001996) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 17114816731))) (node (node (node (lf 10134610055) (lf 141304358969585) (lf 10134610055) (lf 10134610055)) (node (lf 11745435815) (lf 6641602569237720039448) (lf 11745435815) (lf 11745435815)) (node (lf 7121298999747529801888) (lf 14899142750) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7047258153) (lf 8560181044298291658772) (lf 7047258153) (lf 7047258153))) (node (node (lf 117108257235091) (lf 3424565) (lf 117108257235091) (lf 117108257235091)) (node (lf 130304812884109) (lf 8412580074508629049372) (lf 130304812884109) (lf 130304812884109)) (node (lf 14698602707) (lf 1153057309192093790) (lf 14698602707) (lf 14698602707)) (node (lf 110620845065368920025317422) (lf 8560289158177139441734) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 51129237069837) (lf 3375485) (lf 51129237069837) (lf 51129237069837)) (node (lf 103915996881045) (lf 9372080988917983051816) (lf 103915996881045) (lf 103915996881045)) (node (lf 68725987057693) (lf 96768029491236) (lf 68725987057693) (lf 68725987057693)) (lf 1859795)) (node (node (lf 8191210140627843072142) (lf 1116985076229275688) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 95509714830349899919622172) (lf 9150666041026793046100) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15101321437) (lf 6936714439023520940044) (lf 15101321437) (lf 15101321437)) (lf 139105067180253))) (node (node (node (lf 85771571798148) (lf 9482770506746634698944) (lf 85771571798148) (lf 85771571798148)) (node (lf 128105521225897) (lf 8855301930079440338968) (lf 128105521225897) (lf 128105521225897)) (node (lf 127008023044231) (lf 846775145632071692) (lf 127008023044231) (lf 127008023044231)) (node (lf 1117024664621449384) (lf 8560081968405024210970) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 7822230220957683957892) (lf 3375425) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040583343) (lf 9150620974244193681436) (lf 16040583343) (lf 16040583343)) (node (lf 6376054855) (lf 130851279847436) (lf 6376054855) (lf 6376054855)) (lf 9372026984762365821102)) (node (node (lf 121506840682651) (lf 1008900880973979692) (lf 121506840682651) (lf 121506840682651)) (node (lf 2023615) (lf 8855446056262632734764) (lf 2023615) (lf 2023615)) (node (lf 139103322218653) (lf 140749300564016) (lf 139103322218653) (lf 139103322218653)) (lf 16980549813)) (node (node (lf 10625756967207516209176) (lf 1135009370343440442) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139100905971885) (lf 9372063005305799114848) (lf 139100905971885) (lf 139100905971885)) (node (lf 15504007331) (lf 8781713105571002810380) (lf 15504007331) (lf 15504007331)) (lf 9445872513899808129212)))) (node (node (node (node (lf 286727) (lf 2105473) (lf 286727) (lf 286727)) (node (lf 8265006124671490523280) (lf 1135043455203901560) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12819325087) (lf 12013748250) (lf 12819325087) (lf 12819325087)) (node (lf 9003074085041039229092) (lf 8781442890692871716878) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 88520417992845) (lf 3227925) (lf 88520417992845) (lf 88520417992845)) (node (lf 26941055082509) (lf 9372062965723380514840) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 1112479278249050138) (lf 7449862223) (lf 7449862223)) (node (lf 13429788193594314358828) (lf 8560181050895361425440) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 101165808427158) (lf 3342685) (lf 101165808427158) (lf 101165808427158)) (node (lf 132504104607919) (lf 8264925063722461151272) (lf 132504104607919) (lf 132504104607919)) (node (lf 6510256153) (lf 108861583835156) (lf 6510256153) (lf 6510256153)) (lf 132507192074417)) (node (node (lf 8117414157133615939724) (lf 1134990678645768216) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1531963) (lf 9298122882434240004148) (lf 1531963) (lf 1531963)) (node (lf 140202833862875) (lf 129757271130206) (lf 140202833862875) (lf 140202833862875)) (lf 1121531563521933496))) (node (node (node (lf 2483134469) (lf 70926621089889) (lf 2483134469) (lf 2483134469)) (node (lf 99517413531813) (lf 6346391613663047041048) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115691421857) (lf 12617441340) (lf 106115691421857) (lf 106115691421857)) (node (lf 1908841) (lf 8781343814799604269076) (lf 1908841) (lf 1908841))) (node (node (lf 10403111059) (lf 3195173) (lf 10403111059) (lf 10403111059)) (node (lf 12684992653) (lf 7084333436405832597532) (lf 12684992653) (lf 12684992653)) (node (lf 16175079569) (lf 806241101328810020) (lf 16175079569) (lf 16175079569)) (node (lf 1957999) (lf 8781650068370359042084) (lf 1957999) (lf 1957999))) (node (node (lf 981886983952629915) (lf 3285391) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1482931) (lf 9298167911833444024360) (lf 1482931) (lf 1482931)) (node (lf 14967087323) (lf 130852219371546) (lf 14967087323) (lf 14967087323)) (lf 2023669)) (node (node (lf 122606352326807) (lf 837756401773658142) (lf 122606352326807) (lf 122606352326807)) (node (lf 68723839311931) (lf 9371954901322555981888) (lf 68723839311931) (lf 68723839311931)) (node (lf 9371950412022486253726) (lf 5903651734897633214476) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9372081034554964132026))) (node (node (node (lf 13356032135) (lf 141304224751857) (lf 13356032135) (lf 13356032135)) (node (lf 11745419399) (lf 8264916047727113371672) (lf 11745419399) (lf 11745419399)) (node (lf 9445602264933327044768) (lf 15570231400) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8121032745) (lf 8781650059574266019860) (lf 8121032745) (lf 8121032745))) (node (node (lf 99516339658901) (lf 3408183) (lf 99516339658901) (lf 99516339658901)) (node (lf 61027123585039) (lf 8265096193911231774748) (lf 61027123585039) (lf 61027123585039)) (node (lf 1744981) (lf 78074720927756) (lf 1744981) (lf 1744981)) (node (lf 132507192090855) (lf 9445795924111591833670) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 51129505521685) (lf 3408255) (lf 51129505521685) (lf 51129505521685)) (node (lf 9002857884217955877012) (lf 8264952087519248678956) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 105181121531399715726983196) (lf 122056797306916) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 2007157)) (node (node (lf 35736342749213) (lf 1008900884195442732) (lf 35736342749213) (lf 35736342749213)) (node (lf 139101174472891) (lf 9150593984532266614870) (lf 139101174472891) (lf 139101174472891)) (node (lf 15101321377) (lf 8707709956493916209164) (lf 15101321377) (lf 15101321377)) (lf 141304224719069))) (node (node (node (lf 1171471) (lf 3416479) (lf 1171471) (lf 1171471)) (node (lf 1044936279962468516) (lf 8855392002071987912728) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 126458200121478) (lf 1044933529236733964) (lf 126458200121478) (lf 126458200121478)) (node (lf 8255283307) (lf 9445723842328297963546) (lf 8255283307) (lf 8255283307))) (node (node (lf 10671562903) (lf 3162439) (lf 10671562903) (lf 10671562903)) (node (lf 8781505959783715618958) (lf 9298275991627431346204) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1108007568553951430) (lf 87970459942926) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 62129856946281)) (node (node (lf 103914386186381) (lf 1117024657037197379) (lf 103914386186381) (lf 103914386186381)) (node (lf 9076653869361316282518) (lf 9150666019036560490540) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1135030266232520860) (lf 127555966140476) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 991351)) (node (node (lf 88521357598865) (lf 1116998270368809024) (lf 88521357598865) (lf 88521357598865)) (node (lf 9298023808194401697964) (lf 9150666049822886068324) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 59930162520101) (lf 6493920524759159963662) (lf 59930162520101) (lf 59930162520101)) (lf 70927023726687)))) (node (node (node (node (lf 548883) (lf 70927023841345) (lf 548883) (lf 548883)) (node (lf 1368227) (lf 6198808653873847435288) (lf 1368227) (lf 1368227)) (node (lf 17114325151) (lf 10738393120) (lf 17114325151) (lf 17114325151)) (node (lf 108203214755541699262988326) (lf 8191345238716696985614) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 10805715087) (lf 3195163) (lf 10805715087) (lf 10805715087)) (node (lf 59926672416781) (lf 6420223628153316507676) (lf 59926672416781) (lf 59926672416781)) (node (lf 1827023) (lf 1112511164086730778) (lf 1827023) (lf 1827023)) (node (lf 139104127639781) (lf 8707863089876363362336) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 85231410240267290920763402) (lf 3318163) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106114751733905) (lf 9297996775047603634216) (lf 106114751733905) (lf 106114751733905)) (node (lf 991329) (lf 129752305074196) (lf 991329) (lf 991329)) (lf 141303419347177)) (node (node (lf 52229017165851) (lf 783712106733486108) (lf 52229017165851) (lf 52229017165851)) (node (lf 12819341499) (lf 9372026952319524274228) (lf 12819341499) (lf 12819341499)) (node (lf 123710025162911) (lf 130857453863016) (lf 123710025162911) (lf 123710025162911)) (lf 8389615707))) (node (node (node (lf 1155205) (lf 116061638510497148659695712) (lf 1155205) (lf 1155205)) (node (lf 125906229502117) (lf 7895918115857467949080) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115557171361) (lf 13288529990) (lf 106115557171361) (lf 106115557171361)) (node (lf 8121032807) (lf 8117288049742616723476) (lf 8121032807) (lf 8121032807))) (node (node (lf 1220629) (lf 3424553) (lf 1220629) (lf 1220629)) (node (lf 97318390243469) (lf 7084360458003596869660) (lf 97318390243469) (lf 97318390243469)) (node (lf 131956429406352) (lf 1153019921904435236) (lf 131956429406352) (lf 131956429406352)) (node (lf 69826572574767) (lf 8781541988576371720240) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 18143888236565) (lf 3424627) (lf 18143888236565) (lf 18143888236565)) (node (lf 1482805) (lf 9150611973642008690728) (lf 1482805) (lf 1482805)) (node (lf 14967070931) (lf 103364830920736) (lf 14967070931) (lf 14967070931)) (lf 2007219)) (node (node (lf 105014032031887) (lf 1116979578671136798) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570860077) (lf 9298276011418640646208) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690051105) (lf 8191048000041778364428) (lf 53332690051105) (lf 53332690051105)) (lf 70926889492541))) (node (node (node (lf 221195) (lf 141304224686273) (lf 221195) (lf 221195)) (node (lf 57727649128485) (lf 8264925054926368129048) (lf 57727649128485) (lf 57727649128485)) (node (lf 15369674885) (lf 15972810803) (lf 15369674885) (lf 15369674885)) (node (lf 136905372803303) (lf 6051252716781923729434) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 117110136316053) (lf 3391803) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040468655) (lf 8412724189696705167388) (lf 16040468655) (lf 16040468655)) (node (lf 14832804051) (lf 90169349013516) (lf 14832804051) (lf 14832804051)) (node (lf 140203907735759) (lf 9445777921807710224476) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 33537050976269) (lf 3178881) (lf 33537050976269) (lf 33537050976269)) (node (lf 1515687) (lf 8855301941074556616748) (lf 1515687) (lf 1515687)) (node (lf 123709890978005) (lf 140748495257636) (lf 123709890978005) (lf 123709890978005)) (lf 7852564533)) (node (node (lf 53330676293663) (lf 810743600102408238) (lf 53330676293663) (lf 53330676293663)) (node (lf 139100906021021) (lf 9372026971011221946454) (lf 139100906021021) (lf 139100906021021)) (node (lf 141302345474209) (lf 9445624755439914237964) (lf 141302345474209) (lf 141302345474209)) (lf 141304224522429))) (node (node (node (lf 9961593105864873598986) (lf 3195149) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12550791341) (lf 9150548914451132366872) (lf 12550791341) (lf 12550791341)) (node (lf 745551) (lf 1112485874513608718) (lf 745551) (lf 745551)) (node (lf 1941739) (lf 8781713113267584204826) (lf 1941739) (lf 1941739))) (node (node (lf 14429642899) (lf 3195211) (lf 14429642899) (lf 14429642899)) (node (lf 62125695688745) (lf 8265006123018195828766) (lf 62125695688745) (lf 62125695688745)) (node (lf 6510272597) (lf 108861181181966) (lf 6510272597) (lf 6510272597)) (lf 62129856913457)) (node (node (lf 103914654638229) (lf 711652313672171544) (lf 103914654638229) (lf 103914654638229)) (node (lf 4362543145) (lf 9372062976718496792620) (lf 4362543145) (lf 4362543145)) (node (lf 53332690034719) (lf 120959567364166) (lf 53332690034719) (lf 53332690034719)) (lf 2089207)) (node (node (lf 123705863954577) (lf 1008923973939626070) (lf 123705863954577) (lf 123705863954577)) (node (lf 4362592315) (lf 9298276037806919712880) (lf 4362592315) (lf 4362592315)) (node (lf 15906676963) (lf 6051225688587089690638) (lf 15906676963) (lf 15906676963)) (lf 141304358985967)))) (node (node (node (node (lf 1204357) (lf 70927023743073) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 7084252369413516525592) (lf 55528894341157) (lf 55528894341157)) (node (lf 70922862567473) (lf 11006828580) (lf 70922862567473) (lf 70922862567473)) (node (lf 128108608413863) (lf 8781650056275731136526) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11879587985) (lf 3326235) (lf 11879587985) (lf 11879587985)) (node (lf 59927477723149) (lf 8486258964412544385052) (lf 59927477723149) (lf 59927477723149)) (node (lf 16040714439) (lf 1112497970349654048) (lf 16040714439) (lf 16040714439)) (node (lf 132507057823917) (lf 8191147092427720228900) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 87421711769747) (lf 3178861) (lf 87421711769747) (lf 87421711769747)) (node (lf 8855301943827497320616) (lf 9298023796645367906344) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 12691900407449786155032) (lf 90170288537626) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 141303419347121)) (node (node (lf 52231030448159) (lf 1008892088102420508) (lf 52231030448159) (lf 52231030448159)) (node (lf 16845873339) (lf 8855392024062220468288) (lf 16845873339) (lf 16845873339)) (node (lf 122610245099679) (lf 140753461313646) (lf 122610245099679) (lf 122610245099679)) (lf 16980599019))) (node (node (node (lf 1105927) (lf 141304359002361) (lf 1105927) (lf 1105927)) (node (lf 8412526037914533249156) (lf 6346436649659320827928) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197728417) (lf 14764925020) (lf 141300197728417) (lf 141300197728417)) (node (lf 7584161893) (lf 8191093040436098662420) (lf 7584161893) (lf 7584161893))) (node (node (lf 83418980840616371454885892) (lf 3309873) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 130304007577741) (lf 7084387479601361141788) (lf 130304007577741) (lf 130304007577741)) (node (lf 102157552558725185994768402) (lf 1112518862144634928) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 69826438291503) (lf 8781650074967428808752) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 15944730714125) (lf 3449251) (lf 15944730714125) (lf 15944730714125)) (node (lf 93091568025198314593337364) (lf 9150666016837537234984) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16846119067) (lf 127554087092256) (lf 16846119067) (lf 16846119067)) (lf 2023603)) (node (node (lf 7010483411371519295630) (lf 864783497096069160) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723839311917) (lf 9150548947436481200212) (lf 68723839311917) (lf 68723839311917)) (node (lf 8657838173) (lf 6493974566855176880140) (lf 8657838173) (lf 8657838173)) (lf 114852675792889672658288700))) (node (node (node (lf 1206988891270258698) (lf 141303419248833) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 97318121824421) (lf 8264979098121896673304) (lf 97318121824421) (lf 97318121824421)) (node (lf 15302557828) (lf 17181335680) (lf 15302557828) (lf 15302557828)) (node (lf 136905372803241) (lf 7305649328194964455450) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 6641530511650192507012) (lf 3277117) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 131403519221903) (lf 9371954881531346681884) (lf 131403519221903) (lf 131403519221903)) (node (lf 14832803989) (lf 120955675049996) (lf 14832803989) (lf 14832803989)) (node (lf 140203773485231) (lf 9445804952201567518828) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 85837127663781805736280076) (lf 94567664214060) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1466535) (lf 8855392013067104190508) (lf 1466535) (lf 1466535)) (node (lf 121510733455517) (lf 122057602613296) (lf 121510733455517) (lf 121510733455517)) (lf 16712114389)) (node (node (lf 10625612834976808796184) (lf 1008905282241953844) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115557073053) (lf 9150666047623862812768) (lf 106115557073053) (lf 106115557073053)) (node (lf 15504023779) (lf 9445723834631716569100) (lf 15504023779) (lf 15504023779)) (lf 139104127525053))) (node (node (node (lf 96217938927759) (lf 3326221) (lf 96217938927759) (lf 96217938927759)) (node (lf 15772115119) (lf 9150593950447406153752) (lf 15772115119) (lf 15772115119)) (node (lf 12175328519692063621130) (lf 1071955127135223822) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1925347) (lf 8191093047033168429088) (lf 1925347) (lf 1925347))) (node (node (lf 1253401) (lf 3277139) (lf 1253401) (lf 1253401)) (node (lf 11216124835161333678124) (lf 9150666011339979096094) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 794711) (lf 129751902421006) (lf 794711) (lf 794711)) (lf 70926084186161)) (node (node (lf 121508719763613) (lf 837753103238774808) (lf 121508719763613) (lf 121508719763613)) (node (lf 12416622745) (lf 8486529190285791756334) (lf 12416622745) (lf 12416622745)) (node (lf 69825364451359) (lf 130855172161606) (lf 69825364451359) (lf 69825364451359)) (lf 8121131113)) (node (node (lf 106113677861009) (lf 1080987065535823968) (lf 106113677861009) (lf 106113677861009)) (node (lf 4228341791) (lf 12013633548) (lf 4228341791) (lf 4228341791)) (node (lf 15906709733) (lf 6493992582353198022670) (lf 15906709733) (lf 15906709733)) (lf 141304358756543))))) (node (node (node (node (node (lf 286725) (lf 9445881521099733975230) (lf 286725) (lf 286725)) (node (lf 8264866511433774596240) (lf 1117024658647875696) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12953575583) (lf 12013699092) (lf 12953575583) (lf 12953575583)) (node (lf 134706081079461) (lf 8191147080333092323342) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 927837190414786694) (lf 3326223) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 128655344124066) (lf 9150666008041444212760) (lf 128655344124066) (lf 128655344124066)) (node (lf 6375989319) (lf 1112519959777230868) (lf 6375989319) (lf 6375989319)) (node (lf 13429734148749317144620) (lf 8117414157129253093408) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 87971199107220) (lf 3244381) (lf 87971199107220) (lf 87971199107220)) (node (lf 97318524493969) (lf 8855211866882985787432) (lf 97318524493969) (lf 97318524493969)) (node (lf 8120885273) (lf 90169885884436) (lf 8120885273) (lf 8120885273)) (lf 132507192107185)) (node (node (lf 6936696433977169445004) (lf 1035911486843437080) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12416524441) (lf 8265006135112823734324) (lf 12416524441) (lf 12416524441)) (node (lf 105785658228184424395685918) (lf 130856648556636) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 1153058410315284712))) (node (node (node (lf 89070240841860) (lf 70926889590849) (lf 89070240841860) (lf 89070240841860)) (node (lf 88255274414894044227608580) (lf 9297861658262689251352) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 96718788228421268288241696) (lf 16577331248) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9076843046387410583718) (lf 6936669407425293664276) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10134659219) (lf 3211553) (lf 10134659219) (lf 10134659219)) (node (lf 12684992677) (lf 8855211860285916020764) (lf 12684992677) (lf 12684992677)) (node (lf 16175079631) (lf 1062947929088426016) (lf 16175079631) (lf 16175079631)) (node (lf 1135039063399415980) (lf 9445624768634053771300) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 120409073901723) (lf 3162479) (lf 120409073901723) (lf 120409073901723)) (node (lf 434227) (lf 8486511172588747358248) (lf 434227) (lf 434227)) (node (lf 6376087579) (lf 122056126218266) (lf 6376087579) (lf 6376087579)) (lf 17248952497)) (node (node (lf 105014166282395) (lf 774706006990356510) (lf 105014166282395) (lf 105014166282395)) (node (lf 1548349) (lf 8855446067257749012544) (lf 1548349) (lf 1548349)) (node (lf 9371954918371161194654) (lf 8117234002149041668108) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 17114816699))) (node (node (node (lf 11208351879) (lf 141304358969569) (lf 11208351879) (lf 11208351879)) (node (lf 15503532199) (lf 7084324427007554584600) (lf 15503532199) (lf 15503532199)) (node (lf 9445602264933595545776) (lf 16577708126) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8121098345) (lf 8781541973183208931348) (lf 8121098345) (lf 8121098345))) (node (node (lf 117108525670547) (lf 3473717) (lf 117108525670547) (lf 117108525670547)) (node (lf 8707709976289488437388) (lf 8855301932278463594524) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430134419) (lf 1062977067421630568) (lf 14430134419) (lf 14430134419)) (node (lf 110621361578709332567638062) (lf 8781650087062056714310) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 51131384569883) (lf 3416479) (lf 51131384569883) (lf 51131384569883)) (node (lf 9002857885867424759972) (lf 7084333445201925619756) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 68725718556701) (lf 103365099356196) (lf 68725718556701) (lf 68725718556701)) (lf 1859763)) (node (node (lf 8191210140077751713934) (lf 1144006673993547816) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 95509714830349899516968988) (lf 9298239993616737894484) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 141302345490653) (lf 8707601870102859120652) (lf 141302345490653) (lf 141302345490653)) (lf 139105067180221))) (node (node (node (lf 94567664820356) (lf 9482770504547611443392) (lf 94567664820356) (lf 94567664820356)) (node (lf 828759099802173604) (lf 9298023787849274884120) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 126458200178887) (lf 891811141905858572) (lf 126458200178887) (lf 126458200178887)) (node (lf 1925227) (lf 8781442897289941483546) (lf 1925227) (lf 1925227))) (node (node (lf 7822230220957885309060) (lf 3408193) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040452239) (lf 9150666010240467468316) (lf 16040452239) (lf 16040452239)) (node (lf 122609976631495) (lf 140746884644876) (lf 122609976631495) (lf 122609976631495)) (lf 9372026984762097385646)) (node (node (lf 86322065875085) (lf 1080987063388209219) (lf 86322065875085) (lf 86322065875085)) (node (lf 1368215) (lf 9150593961442522431532) (lf 1368215) (lf 1368215)) (node (lf 139103053717661) (lf 108864268189756) (lf 139103053717661) (lf 139103053717661)) (lf 16443547861)) (node (node (lf 88521357631633) (lf 1008911879311720512) (lf 88521357631633) (lf 88521357631633)) (node (lf 139100905971869) (lf 9372081019704308629600) (lf 139100905971869) (lf 139100905971869)) (node (lf 1053968771944571042) (lf 9445804899425009385484) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 9335178535360133824700)))) (node (node (node (node (lf 548871) (lf 70927023841401) (lf 548871) (lf 548871)) (node (lf 1335331) (lf 1144050654458658936) (lf 1335331) (lf 1335331)) (node (lf 17114325179) (lf 16577151002) (lf 17114325179) (lf 17114325179)) (node (lf 1892455) (lf 8117414147233648443406) (lf 1892455) (lf 1892455))) (node (node (lf 97316511015053) (lf 3277077) (lf 97316511015053) (lf 97316511015053)) (node (lf 59926672416805) (lf 7084261378811794538524) (lf 59926672416805) (lf 59926672416805)) (node (lf 6375989263) (lf 1112485875318915098) (lf 6375989263) (lf 6375989263)) (node (lf 132507057873125) (lf 8707755003485306273824) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 101165808427156) (lf 3162463) (lf 101165808427156) (lf 101165808427156)) (node (lf 97318390276241) (lf 6862999535715749363752) (lf 97318390276241) (lf 97318390276241)) (node (lf 991317) (lf 120956211920916) (lf 991317) (lf 991317)) (lf 17248952559)) (node (node (lf 8117414157133615890572) (lf 1143997877900525592) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11585104751533025091634) (lf 9298167918430513791028) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 123710025195679) (lf 130856782774366) (lf 123710025195679) (lf 123710025195679)) (lf 1153058410315186360))) (node (node (node (lf 2483200005) (lf 70926621089857) (lf 2483200005) (lf 2483200005)) (node (lf 95119098552453) (lf 6641539518842936737816) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115691323553) (lf 16577429564) (lf 106115691323553) (lf 106115691323553)) (node (lf 7047274597) (lf 6051252713483388846100) (lf 7047274597) (lf 7047274597))) (node (node (lf 14161207443) (lf 3227941) (lf 14161207443) (lf 14161207443)) (node (lf 15906349229) (lf 8264925057125391384604) (lf 15906349229) (lf 15906349229)) (node (lf 16107962574) (lf 846775147242684452) (lf 16107962574) (lf 16107962574)) (node (lf 69826572574827) (lf 8707709976285125509168) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 981886983818403986) (lf 3309935) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1532083) (lf 9371954888128416448552) (lf 1532083) (lf 1532083)) (node (lf 14832853203) (lf 140747824168986) (lf 14832853203) (lf 14832853203)) (lf 2056437)) (node (node (lf 105014166282383) (lf 954849992085504030) (lf 105014166282383) (lf 105014166282383)) (node (lf 33539064504349) (lf 9150666030031676768320) (lf 33539064504349) (lf 33539064504349)) (node (lf 1843297) (lf 6936669403027247153164) (lf 1843297) (lf 1843297)) (lf 2072701))) (node (node (node (lf 891803995751956615) (lf 141304224751841) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 15503581351) (lf 8486276976612030644248) (lf 15503581351) (lf 15503581351)) (node (lf 9445602263833815416992) (lf 16577790056) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 132506789404901) (lf 8781695095570539806740) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 117108525703317) (lf 3424567) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702695) (lf 8265105201110486532124) (lf 11879702695) (lf 11879702695)) (node (lf 6241820755) (lf 81373255860236) (lf 6241820755) (lf 6241820755)) (node (lf 140203907735787) (lf 8781650099156684619868) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 33537319477261) (lf 3441023) (lf 33537319477261) (lf 33537319477261)) (node (lf 93696104730989123072213014) (lf 8486313016404165951532) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12839492374438441861148) (lf 127554355527716) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 8121131109)) (node (node (lf 53328528793629) (lf 1035922481959714860) (lf 53328528793629) (lf 53328528793629)) (node (lf 103916399665325) (lf 9371954913417183887446) (lf 103916399665325) (lf 103916399665325)) (node (lf 141302345490593) (lf 8117459182130410602508) (lf 141302345490593) (lf 141302345490593)) (lf 141304224719037))) (node (node (node (lf 9961448981879698046982) (lf 3547567) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1044936280432255142) (lf 9150539907251877609496) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1035945575865442438) (lf 1062947927746248716) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16040960235) (lf 8707863086577828479002) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268893319) (lf 3211591) (lf 10268893319) (lf 10268893319)) (node (lf 1450033) (lf 9372062967922403770396) (lf 1450033) (lf 1450033)) (node (lf 1108007568553951382) (lf 90169483231246) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 70926084202605)) (node (node (lf 121506572230797) (lf 1144046255204073539) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362543157) (lf 9298239971626505338924) (lf 4362543157) (lf 4362543157)) (node (lf 1135028616763703452) (lf 129754989428796) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 1040503)) (node (node (lf 106113677910169) (lf 1135012668878323776) (lf 106113677910169) (lf 106113677910169)) (node (lf 9298023808194401697948) (lf 9150666050922397696102) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 59930430971941) (lf 8117234003248553295886) (lf 59930430971941) (lf 59930430971941)) (lf 115457138711704186634747966)))) (node (node (node (node (lf 548899) (lf 70927023808625) (lf 548899) (lf 548899)) (node (lf 1859747) (lf 6346382606463792283672) (lf 1859747) (lf 1859747)) (node (lf 1581121) (lf 16577200160) (lf 1581121) (lf 1581121)) (node (lf 131407277777123) (lf 8560280120191559106574) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 11879456911) (lf 3244315) (lf 11879456911) (lf 11879456911)) (node (lf 33538124849165) (lf 7084306414808068325404) (lf 33538124849165) (lf 33538124849165)) (node (lf 1958095) (lf 806234503990509600) (lf 1958095) (lf 1958095)) (node (lf 130307900350637) (lf 8707908125872637149216) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 85232590831888008332066826) (lf 3342687) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 132503030800529) (lf 8265006128515753967656) (lf 132503030800529) (lf 132503030800529)) (node (lf 794649) (lf 130851816718356) (lf 794649) (lf 794649)) (lf 16175177961)) (node (node (lf 18144022421519) (lf 864776900026302492) (lf 18144022421519) (lf 18144022421519)) (node (lf 105016045559963) (lf 8855301948771138011194) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202833862863) (lf 140753058660456) (lf 140202833862863) (lf 140202833862863)) (lf 8389615675))) (node (node (node (lf 11074183301) (lf 116061638510497148122693696) (lf 11074183301) (lf 11074183301)) (node (lf 125906229436549) (lf 8264852997332330070040) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197728441) (lf 16577511494) (lf 141300197728441) (lf 141300197728441)) (node (lf 66527500754985) (lf 8707583860102396117012) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 83417800140907063963435012) (lf 3457321) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 130304007577765) (lf 7896017197248293535772) (lf 130304007577765) (lf 130304007577765)) (node (lf 16107962512) (lf 1112511165563125808) (lf 16107962512) (lf 16107962512)) (node (lf 69826438324327) (lf 8781641067768174051376) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 18143888236557) (lf 3539315) (lf 18143888236557) (lf 18143888236557)) (node (lf 31339638464533) (lf 8855473075661373751336) (lf 31339638464533) (lf 31339638464533)) (node (lf 16846151899) (lf 108862389141536) (lf 16846151899) (lf 16846151899)) (lf 2056439)) (node (node (lf 122606218076303) (lf 1134993977180651550) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723570860061) (lf 9372062987713613070400) (lf 68723570860061) (lf 68723570860061)) (node (lf 8657838175) (lf 8559982881516640485388) (lf 8657838175) (lf 8657838175)) (lf 70926889361469))) (node (node (node (lf 1155085) (lf 141304224555201) (lf 1155085) (lf 1155085)) (node (lf 57728186064937) (lf 7896017195049270280216) (lf 57728186064937) (lf 57728186064937)) (node (lf 1867988) (lf 15973376110) (lf 1867988) (lf 1867988)) (node (lf 136905372803301) (lf 6936696432321592819738) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 99516339626117) (lf 3506491) (lf 99516339626117) (lf 99516339626117)) (node (lf 97318524477583) (lf 8855446047466539712540) (lf 97318524477583) (lf 97318524477583)) (node (lf 121510330785941) (lf 96766418878476) (lf 121510330785941) (lf 121510330785941)) (node (lf 140203907735727) (lf 8781713149551467921500) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 51129237020685) (lf 3211649) (lf 51129237020685) (lf 51129237020685)) (node (lf 1515671) (lf 9298023798844391161900) (lf 1515671) (lf 1515671)) (node (lf 139103322218715) (lf 103365904662576) (lf 139103322218715) (lf 139103322218715)) (lf 7852433461)) (node (node (lf 35736342732825) (lf 837765197866680366) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557138605) (lf 9372062999808240975958) (lf 106115557138605) (lf 106115557138605)) (node (lf 17248821409) (lf 8560280119092047478796) (lf 17248821409) (lf 17248821409)) (lf 139104664527069))) (node (node (node (lf 81605370723245044522893318) (lf 3244301) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 15772016813) (lf 9371909843336049639448) (lf 15772016813) (lf 15772016813)) (node (lf 876623) (lf 990890333842407438) (lf 876623) (lf 876623)) (node (lf 16040943843) (lf 9445804907121590779930) (lf 16040943843) (lf 16040943843))) (node (node (lf 10671546503) (lf 3260747) (lf 10671546503) (lf 10671546503)) (node (lf 62126769446959) (lf 8265105202209998159902) (lf 62126769446959) (lf 62126769446959)) (node (lf 712789) (lf 120955809267726) (lf 712789) (lf 712789)) (lf 70926084202545)) (node (node (lf 121506840682645) (lf 756688309945958424) (lf 121506840682645) (lf 121506840682645)) (node (lf 8120639529) (lf 9298023799943902789678) (lf 8120639529) (lf 8120639529)) (node (lf 69825498701911) (lf 122059079008326) (lf 69825498701911) (lf 69825498701911)) (lf 2023655)) (node (node (lf 106113677893785) (lf 1035945571703898198) (lf 106113677893785) (lf 106113677893785)) (node (lf 4362592303) (lf 9372063014101892137072) (lf 4362592303) (lf 4362592303)) (node (lf 130307497681061) (lf 6493947546356924235790) (lf 130307497681061) (lf 130307497681061)) (lf 141304358985951)))) (node (node (node (node (lf 1335429) (lf 70927023743041) (lf 1335429) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 7895909108658213191704) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 70922862567457) (lf 16577232932) (lf 70922862567457) (lf 70922862567457)) (node (lf 131407143526599) (lf 9445732842930482954254) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 792721505079378060) (lf 3490077) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 11879686309) (lf 8855193845887406506012) (lf 11879686309) (lf 11879686309)) (node (lf 13893165199) (lf 990890335050367008) (lf 13893165199) (lf 13893165199)) (node (lf 139104396091565) (lf 8707655926492527198244) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 102815008792731) (lf 3195245) (lf 102815008792731) (lf 102815008792731)) (node (lf 8855234388183685070992) (lf 9371810772940340330536) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1794139) (lf 96767358402586) (lf 1794139) (lf 1794139)) (lf 16175177905)) (node (node (lf 52228882915343) (lf 1080949682140479516) (lf 52228882915343) (lf 52228882915343)) (node (lf 138001394393243) (lf 9150539929242110165056) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202699612319) (lf 5682263784414951669772) (lf 140202699612319) (lf 140202699612319)) (lf 16980599003))) (node (node (node (lf 1543626759) (lf 141304359002353) (lf 1543626759) (lf 1543626759)) (node (lf 8412526040113556504708) (lf 8264898033328603856920) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115288670369) (lf 16577691740) (lf 106115288670369) (lf 106115288670369)) (node (lf 62129454227497) (lf 8707601874500905631764) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 83418980840616371656237060) (lf 3326257) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 103915460010125) (lf 9297996768450533867548) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430150867) (lf 990895284127760444) (lf 14430150867) (lf 14430150867)) (node (lf 69826438094895) (lf 8707854098070271393852) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 33537051025429) (lf 3473785) (lf 33537051025429) (lf 33537051025429)) (node (lf 103916265447589) (lf 9298239969427482083368) (lf 103916265447589) (lf 103916265447589)) (node (lf 9224371956933029675162) (lf 129753110380576) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2056419)) (node (node (lf 8191075032088930599054) (lf 1008898685172187176) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 68723839311901) (lf 9371909876321398472788) (lf 68723839311901) (lf 68723839311901)) (node (lf 6510321697) (lf 6936696424625011425292) (lf 6510321697) (lf 6510321697)) (lf 141304224768237))) (node (node (node (lf 9887652997285959254020) (lf 9482770506747171700960) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 128104984289447) (lf 8855274908481676066840) (lf 128104984289447) (lf 128104984289447)) (node (lf 15302557828) (lf 17181892736) (lf 15302557828) (lf 15302557828)) (node (lf 1117024664621465828) (lf 8117306067439661121562) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 7822122132367603810436) (lf 3309885) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11745419407) (lf 8855464061865049227292) (lf 11745419407) (lf 11745419407)) (node (lf 16443416725) (lf 122055186694156) (lf 16443416725) (lf 16443416725)) (lf 9372026984762366017742)) (node (node (lf 88521223397525) (lf 1080947480969371672) (lf 88521223397525) (lf 88521223397525)) (node (lf 1466519) (lf 9150539918246993887276) (lf 1466519) (lf 1466519)) (node (lf 139103053766813) (lf 127555160834096) (lf 139103053766813) (lf 139103053766813)) (lf 16712114357)) (node (node (lf 10625756950164884652056) (lf 864793392700719162) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139101174472877) (lf 9298240000213807661152) (lf 139101174472877) (lf 139101174472877)) (node (lf 15772459235) (lf 8781650055176219508748) (lf 15772459235) (lf 15772459235)) (lf 9445872513900345131228))) (node (node (node (lf 96217938911367) (lf 3162383) (lf 96217938911367) (lf 96217938911367)) (node (lf 102266259734690) (lf 9298167903037351002136) (lf 102266259734690) (lf 102266259734690)) (node (lf 1794255) (lf 1112519959374577678) (lf 1794255) (lf 1794255)) (node (lf 2056427) (lf 9445471644047699640352) (lf 2056427) (lf 2056427))) (node (node (lf 2214797333) (lf 3227993) (lf 2214797333) (lf 2214797333)) (node (lf 11216124835161333661736) (lf 6641602578033813061672) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 8120967255) (lf 130851414065166) (lf 8120967255) (lf 8120967255)) (lf 70926084153393)) (node (node (lf 103914386137229) (lf 864774701003046936) (lf 103914386137229) (lf 103914386137229)) (node (lf 16711622837) (lf 9150611976940543574062) (lf 16711622837) (lf 16711622837)) (node (lf 69825364418591) (lf 140750776959046) (lf 69825364418591) (lf 69825364418591)) (lf 8658034793)) (node (node (lf 123705863905425) (lf 1117015862554853472) (lf 123705863905425) (lf 123705863905425)) (node (lf 8523341883) (lf 16577036300) (lf 8523341883) (lf 8523341883)) (node (lf 130307766132901) (lf 6936714440123032567822) (lf 130307766132901) (lf 130307766132901)) (lf 140204578824415))))))
set_option maxRecDepth 524288 in
private def p37521 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2442594ff7836e3fda840c70f0965222e4a1888aa0ff0d8c222507d806a01942b18458a0db41b42b4507b89b61354828507989ba41ba804c039201141de01d845aa0eb03fc43c88a903c941ce04a903ca0e31c3c257506f8072117a836c4db20d71354829506981fe02e2478c93d11e1419e38584aea0cb168c3bc80f909e1418e05e888d92722232830c67d0909417e33f905aa0bb121482dc67d0e95416639084aea0af0774449c8931282229282ac2e720153ece2968fb29157238c4555053a0a212127cfc7791f3d414633c86770e95413e20d81e0a09b0a1c011808aa0970bf40f082c90322022a824c5370cf21212823c5bd0a91411629c812ca087085c14350418bae40fe38784b6a07b174c258503b8e1e40e63fc86e4a06f1d643f350358a661212809c033202540ce2969006a063084413f502f842208e2816c5cb095d2c560b0806491b7250c46d4b13962a0ea4589502b8b66153a814c0231ff1409e2e684b0a04b00740974f5185523d42811c4cd0aa140160198211200940860488f50a03f172c25a501d92420f1446ec92d11b9406e301823c90fb238c43e45c98b9214b47af50198a5a121280bc33501fa037280ac42303c1404e154806a8e131c243fa86e4915324b4454501191760bf2807c67b1fc70a1c7f18282a01b250c482500b8cf61b92804c5e908bd401e33d8484a00b0aa411c50038a5a16a2800c2e70cf63dc27ffc7630fc13ff60a9854e9ff702a43f44ff98cf60a1a7fbc0a91feb14e40954b5796ae01844f74ff38ef21dd42d64ff18ef21dd42d14fef86ba1d1c3124fed82fa08327f5c0931fd30b740434fe7873604b27f2c1371f8a028c7d14899925a22627f1c211058d3f8638886e49fbf084414347cf8f861f3c3a54f3784aa3cda7eec03b054e084411d4fdb852a3f667e6805a9faf17a4266845c9fab1eec14e815b0d123bd402e4fd38d123f46491890a9f9f0ccc19880269f9b3bd43444fcb85ce021a45ec91511793f2623a854a9f8f00e426e84589f8b0144015814900b13f0e0d581af06d93f06015805f1dea1a1a491c91512453efe01d845c8b570e1c08645a78b5611fc2d34fbd8902120c2d246cf8daa1b3c2424fbb81ea13ba7c0c775081e3e02403c775100d3ee638784b49f6f05f40ba84e09f6b0d5c1a981c69f6717242b648fb91f611f23c7c7730f1d25262668568926324c44a44fb19286247a788c7731e210e46194811307213ebe19483909f5b0d5c1a981bc9f0723944a58948884b3e0c2124fab8ee60e243c44fa98a4e067c08b4fa786c611327d2c7dd0ad93e8e08b8fa19df221ca7cfc4bf09e13e761b381bc918b24f446248d39296234a7cdc1451a353e666d481371c593e5e2f8874a9f2b1dcc1c487590cba1e227c9c4130dc5070e3b081c2919305646d9486f90de232219ec32706793e463ba879b100524ee3bb864f1f0924c64a5893a90db21b446a838e916f24c445b4f8f8d3e1f927c6c7610fc50d36196834c927f22dc498893e83871a6c3f041bf837e0d8c0e14f8b828236b27c4c1df1f0f21d4713c943114d24ce71381451c81246e498891a90e321c4499872a9f0b17743134f8391ce230e4a388c29f031e9c40348b591d224f445a4f7f849e1b4c3144e2382a2388a7bec74306d93dee3b4834a9ef3051409b8e34868f0cb41a3434b865a0d2a7bbc797071f0ca41c74f758f3620127b9c6751ee308441404a4994a6142c524488f925a223a3f4c53302551f963f4872f0fc93dbe3bc80f1097e13ba7b6c7730eb63cf27b5c7610fce3da639f860c9ecf1d8c3f34f3f8ee63cfa227c77704961794312410f8e5e1d042704107821e0d5c083444b889e0d4c2254b1b963e2c5c40c8b1a9ecb2eb45f0882f17c93d8e1a9836104d93d865d78bf5102a2fda7afc17709ba15aa7aec1a91eb702a40954f5982f63d5e01a80649eab0e1c137417382e61106018806488631104218836c9ea70b0c7a8c03300cd3d3e018818100c93d361c2878e9e9700d422d4f478ee63d1a7a4c03500cd3d1e1c4878e9e873d0c1b188089e8b1de43678485098a166c3d284ef06c6201a15ac2b500cd3d0e3ba84ef0e82200a138c2470c5109ae135835504e13cf61c4878c94df3cf45378a7509ea29f27a0c38b0f1d3cfe1c5878c9e7b29a453884f914d529a627f850b14d13cee12785dd0c493ce63ad87869e6f00b4146805b1e6b0bec799c875128622ea798c2d50dc53cbe2a78f2d90f2242649689089e5713043a54f298cea1212793c66f09093c9615886a49e471c7c25a48b1922a22c2790c5350e950e5e1cb81a702513c7e382866f0d493c7616580729e3712642594f198a721212779c02d1de6016a78bc4970e1612ca02dc05100b53c5604d8f0c9e271c5c3524f118eb21e2a787c2b100cd01ce02980729e1b0a8c0334f0b85a6021a784c383089923b64a088ec9e0f1bc434348cb869e23044a588ca9e0b186c2354f03803e116a780c04300e53bfe3828efd892e12ca77dc87310ff250443f4ef99282224a77bc8951286220277ac923122a21ea779c223115f21dc49c88ae9de3126404340cb890212c2060c0c10196009a777c4a10dcd3bb63bb824706d93bae20787a707493ba6252808a9dcf0e0c0fe810c9dcb093c3154ee3848e1892770c0f109dd097e132825f06d93b7e1b783a90849) (ReplayFast.packedGroup 6 0x461e15286a4a2ef123c8bb40e786fe1e2a070c0e7003a03828c2c2ab0475460e33a82a50501460629d874a887f024c7e082dd05d206bc0d58fc304be10fc191517f8d4645f63eb90d3090945ee0d29112a2f304f48985177833e01c28bac675054a44f28b9c6750d4945c615586a4a2df24442c1516d9df63c028b5c87500bd45a63e886a2a2cf0ac47a45165898a166c277516386f60d228b0c37b0ed60d2215ec2bd1e91457e439805ea2bb00ec304845ea2b721a443391598f36202a8abc40f0f4e202a7cbc5fb1f2d45562ee8624a2a720f43f1491b89021a921a7c91b069d454616482faa29f0214022836ca29b12fc277514b8cde1c0435251498a4a046a8a3c5210a95447e290911ea28b21f402c51438816427a8a0c7630fc544fe01d860908b544f638c85fd0d4944ee26180b2a2731fe42d151378146050408b51358f560e9207bc0f301ee009a899c899110601c2898c0a3022d44be3d986fd0d1944b630d8466a25717a47a55129841e3fe2893c4a11e3144962f4845aa2471164890c7670c19447e2d8854aa23b1ecc37e868894af139452b511b81be1da411a837d068d4466481854aa22f2244492511585463d22889c15f1eb5239e307846a91ab109c46a88e6a22313643a5495391b2254a887c1570056017a886c61f0bcd442e344910988f6153a7d1c15f1f45441e2fc860b0e95441626f80dea2071d6c32885dd0c1944063078392a18324bc362503b9df2149481d8116a14f148447950558072116a81dc015119d4046051811a9fdf149c49b4fe58202040c1b64fc181260b7425280889f73127c0248fca9f53127c024808a9f4702a406f4f79893a11a27a2c52f0a6217e43a54f43894240ca782c2cb1e013b7e0cf891914d3002c03849598cd20b2c363494b893e01240424947871a250e25290108dab1b547a249418e6e429a49ec0551fc924e60288fc0926f00ac7d14935853e4402496c4a11f711c2633c8708924f128481d491980aa3ea248ac13d1ef11fce3ba8f428f07146453446158ee218523b6c76d0f051fc63b787f08fdf1dbc3f944638ede1fba1c9c45108c50ca61948392822b015408a411b80aa046a08cc0550231045e02a811680eb014c03a433b864e0cea037c05300dd01de029807680e3014c038490f87ea3b7a02cc05100b10176028805c80bf014402f4901894a415247ac4a3218123ae24e8f0491b323ac46c48e3927a23d2466c93d1199238647188e09167238c459489d91c62272448c8e31121221e471888691e7250c47948ad928622b244fc919113d23564a388d48a57252c29548ff922a256246fc91511bd12f649684bc91fb24e447f48cf9282233a00cc941003123e64a0892691ef2504487472b926e1caa47ac9350e5514ae480852a897b23f425e447d91ee11f2479c8f508f9234647c847c919f23cc23e434f91a20d3a466c8cf069d21ae466834e803321ac00c4f018916014c7804fbb898e3eea7bac7751ee93dfe3bb8f7e9f0b1ddc7c24f418ee63d0279cc7731e713d363b98f4c9e7b1dcc79e4f3b8eee3cea138c77704e1200e3ba880290171dd440548058eea20123c6c7730f191e263b987888f0f1dcc3c348098eea2022059c33301651e2e3b9878a86930cb41a446278eee189a772c7771dc918ae3bb862a8c471ddc3114ee38eee3b8a312c7770c4918a63bb86289dc31de477044ed8ef213b2277c77909dd13ce3bc84f285d312941744f958e7a3fba7b9c84d1f293db61558f728cb7196c7b6510181260b4c0d2808909023dc287fc09321fb012424f8f0aa1f71b1c2c2892b9256244e49689129f47014409e80a31f46017a13cc02504f204ba87cc29f1ee143de14f823aa1eb00ec26d90f38c16117a878c49d0909434e29890d2a1df1dfc50350ed899a1162875c5e1004d0b5e16b836c925f245449750e98be618043a550e7853e0b4c108827f1ee2120433f83a5011143963f686c69fd312947f450e38f420a12870c6690d8d437e0b287e8a1bb1d843f050db8cf60b5414050d98ba212d286bc7bb0a9d0ba602382e9010d4356260853e836706cc1b650d38a5e1d2a868cfd10d1540de432903710cd22564a18894a08719f48214e2783ca24167138904a19f199433185dd0c5543362de854ea18314e40db90c09caf395c6df8daf0276372a72bce57026e05447344e579d0e051472b4875928621d2118c23104d5432e21187b313dd43262e284b0a18f108c6b94eeb865e3baa862c52d0ad5430e2668b44a18304ac85fc021010942f63d28806a1771eec34450b9812a42de2eb84b6968b00a422c4b4396862cb440c8b44a16b3ccc17e50b385c60db2858c5cd096d42be3bc804509e5426e203909b03890e96197840d074942b62568bb09b5b36b40a7813902a636ca855c2e71dd136b6855815b028e36b2855cdc102863962854c7bb13dd3ee62e58fb8a14f1cfc33c86270dd142964f889e7103227b2851c5c10a9d428629b8484a13f0cbc1d2509d85ce19ec140509b86ae111270dc7b50f76386a278c77909e1426645481dca12f106c17e50958cfe1d2a849c27b09094246154908f84220a12846c67b050522fe47188bea11712fc3a550898cf63f7a5abcb571595421e018816701520392808c2e70cf64132451c91911452b062838ac0923f247c4a19010a10b077428b81e0a107)) (q (ReplayFast.packedGroup 6 0x3be01a845881d703bc0758026a60717cc30b91ae9b9b0a546e64edf9df221fc2478edea603095419c8226a5ff1c0c94c45f18be2434a97ed1a914de2204002916aa5f7010c66d4eaf81ea009a751c331042e434a74fc89910f2017a6e4c7770eea1ba26e1cdc31b9137366e68eaf052e3a7a6e6c291051a3a8a6e3cdc51b9a0a2c6e352f984e6009a1fbc411081a3fe212dc3f705e6090412d4a75a5f24bec538851514e94bee28d851717994be627e85030a0a29f2437c86f0e554bde1a8878c80ef010c2458076a5eb09546a84dc5852a0a3c1498dc4a5e7120c38186a2a5e3234c4a252ef8c66191c3258b38a5db120c23f92eb8eee1dd436f52e980863562973c48300d6007c14252e5828601726e1c2991b854b8e025846aa5c300dc06e52df814e037296ec35f25b7013c7e752d9814629ba5dec0a3027e29ba5ddc2fd249a3c02537d1a90f073bdc48c450194de1e0c5dd850109f62f0a5ddcbbd0a1a2f323c1c5130f06141c5dd4b3396664b64325863d16694b665998b3d0c8a2fb2599c6470c9a19045995071892e41c296bc4d325a13f863fc8fe0a5ab0a543788688a5a729a408b52d182ae4abc967cf2d0a954b360488064a59704dc14a805ca593120c0938286a58f126425852c58fda1612961c185057201a27e6cfcd00bd4b0621c8320a57f14e40d485a4a26f149489b52bd85624aee33a8284a573134c88f52b791c2243295ac1a501094ace09792b1804a0a12957c02b02ae016212dc37504b54ab605488b5873604ba3cfc80910060d4c397878a88531b4c12786248493009c7e7824906d9096e12d88b508511e763ce879f09090e2e1c5810ca557006c011823e835f0bac0d78088a553219c43287591e79496601685ef24b14a9e33d90f8a54b174c25a52a38f323eba201c403213d4a86024849f010d4a7e3c98462a53b1d943d0909f06a6102c7b68346884f20541fd8426a5371b3c40252998cde1a9a94bc79b100d4a5604d8068a527124c22b84590c9e4a4600d846aa51f1c5c257502b8a4240aa946c52d251712842425289805a0a6c02d50e78bde3bca777c7f91ddd24d649a90e6a50f0a7c10884830a6614c47b8828505a2427a942c41510154a0e3d78568a503199c3d786a6a4ff15ac2b8851f0f5e4896467891d0d110ad601982b4918f12047de85a3082a201245bc21b0676096445b88c69eb748947ad443f8e1a10fa93ec4830d4949ee0b285330ad549e6241856a88630114218527780620604035511189be444293ac53902ce3d6a939c15100b149c63d7856ca273128489c526f828a14942a5447d88fa49b648485489ebb057c7ae519f8d561a943ce919ea29717f48a5526ba23e148490c52698fa217542b684830d45499e01d860308bd49961648088a4c719cc33884db09aa1d2a930c4430649497e0c885a8a4bb064c03848b39166249292dc4a30b49496634392579dea016a92ac52511e5494e015805aa4a344143a5524f85f601d4926c87f117111b62f085dd004e11b4235849b1f75492e24d846aa49321fc88d52478a720712922c66f0dc9490e44388faa48313542775087806a421a11ac7690469464633d9190a1834304468523f806246ea91ec7a1213d06e60dc8084a47717743a5516f8a6e45ba91cc5370a6a486a91bc92311a1446e021848b00e1421e0549087223601aa11ac235068d48d62c184e308d148ce24e9052a4630b2c03a4f1d89223c72917c7b30b82154a916c7ed145148ae2b6856b0ec61e743a55229814647aa913c7a7081e2012912c40d025d488e7e89146a44312fc270521f833616d48ef521d8a7a14ec90d408f806a023a90dc5f50c0a1d2a90cc90908f9485e8a391d3110e243290ad0d30e9645be33f84849e1b22548b7408f811e3c32909c4e50b05484643e805ea1db43b48a3520f81f213ca783c6691e0d446629291eb0b6a3be488c520d8ec21832905c52d1e51482624688ce85af021416b8086a40f0df41a4520581722246448890ca4070094050823d066a02da8c2c211230942ce16f90b2a40313ec0ef51ff837206ec1b642d788220b5a8fec4c709e1451e2da9146a3f706442d651f982d647de054812ea3eb14b42b444e989d2132a8f9c0ab23e3139c26551ef8f3a1f82115c22b004d47b68c4874aa3d706548f4c527022d06d6022804706d906ce0da81b2a3cf468424248938a4a064c08b889303bd44ce29281932266045a8f2d051224d478e372864f0dd141a62699068a3c3066c2dc91dfa3a647760ef91db9152220a8ecc04d06d9474e24791d2a3af041c4b951d5814602e28e9c19b00e14746021848b032604dc8e7c0711df601628e6c6690d661a1a87bc21121ed472e3379126a393126c24251c78c1241e28e2c37d0219470e33d9126a3830a04142824508160bb28dfc5b30a9146f601a91bb856201aa8dcc5fd1e9546de161803300d5223e4478878a36b187423651b3911a225a8d8c28d00b546be10b85e681cf1d7c07351ad833e24da8d5c2cf050146a6247819f00e9469e3d083a49f9712947e551a58baa15b28d1c215004d3fae2528feaa34319cc8cfc6710e95467606e80df0ed60d1a8cdc76906994666051813d1231465e3d78548a32b434c3a586730909464e1b18f74a3230b9c143518f91e624428c6c74509dd462e379877f1069462629e83a3025d) (q (ReplayFast.packedGroup 6 0x3e828d6c5272359373609e8dcca4b30a6c92c5087a10e2d6a88cc13b2231256637889589fab01447ea53d38ea24f82972c29d25c94b761ae92dc926b175483844bd812624d2229c45309794f3e157942a962b023458a43fb87f64f4a9a4c3ff279d176e31885daa66f125499b5303854e4d2294ec67d26050f461e8929c871703c41c552a387fe4a8a0d7c4a5035d4f7e1ed93dea6ab19d49aa51af8cfa46baa30c0f11f3d3eee3bc8fbaa8bf12043534a11941e27c44138a10864b10e4192545d8a664a52a2dc49326ad516607681c4a8af12542e68f22a8ab126c90554538a6605942b6545188460bf2a27c40505d951363ee9430a8971bc436254498a42160aa23c191026151161cd92b10251068e05483970872057c956839b0542120c9f4828507d60a0c0d18023003e0d0412454438b664b12a20c2d526b13e4e7c986dea87f12548b7543d8bba194c771543b81524ea29b5c03726d5418e8318876a87300d40354ffb82d63feaa1bc5d1095d50d6298921aa8671bec34354318a6605c42b7439782c60e5aa16c1a9285950be150839505a209faa16c53902c604aaa15c675072a0a0aa14d2391e51509e00588a7111602e2a12c71f096529be1658a6ea84704ac23f8084a843030c01345578aae1212a0fc5210a9d507604b90fca83721c43dec9450f79419e24b9066a45304d4914541985861aa28eac13523a9505e24984b2a82b1d743c35413a01a3ec42a5847b0d0d504626a855520a5503e2f49076a81b17a4783540b8c0641daa04c4510a42121c46754078bd2115a7aec5391eb9501604d82bca80714b4a00c4951e514ffe2fe845aa7fb133496853fb8cea0a0291ac48f24694a562498f28a26b17f422b4127824e44d2151c2a325294de60cd848f0b6a14849bc53f9806201aa9fbc0991eb14fd62e284aea7e716041c986b18d621a1a9f8c4bf09d948262909208a7df19a43768686a7db1c4c77e53eb851a017a8efc19b23bd254e4a0909e8dcf0ffc3cc838f08c7254c23146e18dce120437053e9815204a29f3c5d7013212d29f2c15702aa35a29f1c8091f0210241f852a785aa4a9a72bc7970f7936b66d68e56a40f1dac06a92068e9f1d3c32183770ed94f861e0821d06753dde4698f769e8f1d4c19e465d8cba3d1a9efc37927bb1d941a353db90a20e1478853d982fa4f429ebc7590f0d4f562098808a7a720543f8c7930fe14e0e09d806ea6cb12449c148af915e08927d0c52526ca3e8402e53d18faa15b29e7c7990fe14f263af93c8a79b028c05e53cb86fe0d229e4c37f0f194f1e1bf875f068d4f1638992a4a7871c749e0c7d30d4d4efe3ee86a69f4b05f47d24f3385fa3ccc02f492b85fe3ccc02e46c98d9224ac2c05379a6f2160a9dec887122d4eee1ee844aa77301d492682fc906f10743db8836a427148490953b782a201729dac2fb06ea0bf29d9c2ad24954ec60c29392a75f05bc03551b1805a46c245ac53311694eb63ed874aa74b14b424a93a49fcf14cc0b88fe6a7570db4859839504fd4ea61cd81288eaf0cf43ab87530aa14ab60b492aca74f012401353a58b8a16a29d1c095258d4e860b38440a6eb4dd47fc5027892a409a9cfd24d05f54e7604c939b855a01a29c9c03327254e660c28031055a01aa032c09900c94e5e04c8172a72b02447a85393857e01aa9b7c41d26dd4e4624f8049129611a40c884e30b054e3e024849f01f211a29c6c67b0dd14e2e0a4938981fe077a9c1d38300e54e1e16e92a0a70b00fc0cb8070a707221449786c6a703008c227846aa6ff1fb45f246238c4618a439f904320c20d8429c909ea6fb124c81e537b8bba188a9bcc917110e01c29bbc27f004a04ba9bacf810dd14dce098802504fd4dc679a805ca6df1edc1e24fed88723fb2037c19303c2229c452889510fe01d403784750016045a9b6c0ad034604aa9b5c34504713dc61538f70a6d305a47fb536782ea10f41f95365828a045a9b1cf2d00b94d861608675269143ee042808703220b2487d535f811607d4043535d8f7619a47e6461586fa035408545db8486176c30a535b894a012430f846aa6b30e6c14153578e2e12ca9aac2ab211d4d4e337928d217a12129a8c2c500d10ad604d82b4a69f149409d8116a69b054c2da852121ad4d2e0c89264a46b148447b887f0b6a474c0cd803d24694d26108839b05094d1e14a805aa633108c98c53458bea18148698568a68703e427753418bfe1aaa99fc64f1e754cf604c8f50a677153c8a2d14512194ce604e84b6899702c426553378b961c6c25752cfa59e017a99ac76309c14cce2c584b0a66306c44a5532f9f420162996c7d30d554cae219826106494ca60a89327a59e01728dac04d2369476602591d8a64b3b7c4395323836e04c25cdcb9b173f143c2848ba897372e6c28a8b9ea643041c280531f8e4a199298ec1431dbd2d6e01a845e8a272d9c2898b5aa637084411f53198b86079250dc339143547ee3f591faa62f012424f8468a25b1274896531581e213c24cdc36306a604324ccc9a1133213e44cd5313852e017a988c50313e903860c180e0a61f15843b187de8b33166420a8808a497061403540d389e2492c27740c581a60314013530d89de1402985d1071f7d3a7e04e90409b9b028c0158e9f0235371e6e68dc6a61305f41f853079dd61b92982c0ed038d) (ReplayFast.packedGroup 6 0x19d4a4355959f3634e2ac9c71912354b162488527033e4b12ac8c19b2235563e20681c4ab1b052402f558b8b9612da331c7770ee6198aac4c32d066208e2798c67b1e61561e0a4814f1a1522d60b888b4ab0b1c9c86c558382a205246875581829e05446b4557f892e1b92abcc5d110c953f61509578a6574cac16c836ca3b30844a1794c704ba084401b94c704c20db48ec94fcaafb16bc25b5513865a544aabdc2d51ff14fd624a93f4a0170b548055579a55a120c9ac5575aaea436a18ec43b063955de3da841f078d42963f590a5103620844ff54d78e5a1cdc3ba94d6aaeb0b747fc890105421e9c1d252a9865e0cc4143515ba2b64aa479e872f101555ce2218727064153763da94dca1f30b4c87c557186c218aaab7c4e5179d0c6e04984bd08720b4c18d556d8c3644b497186df1f2613bc3a08806a8571bbca15556b9f0204c2ab4c7b329b9495e92b868caacf0a8486d556592121542ab1cfbb08d155863f69364aabf18648d7555d859201daaadcc4f18960db2aacc25d059e0c6a9e2c09d2789555e33486ef0d0955562e9856ca78b125c9e25553804a007c0725551865a0cbc1f54e4b82aa056c725554f88fe12caaa6c5211ad5552e37786692a931ed4aa3c1551f99537637794dc834f069c889554582aa017aaa1c2c9063555063b9877510cd54fe10680ed04155246393953c8ff70acca4842db8e46127430d87fb25c60b6c12f553d813a42da3fdc7230ff554eea368130a6bb056c9ae47fb893a186c475866325c601343c2836d05b70b6c3fd86e0aa730a7c18e55378ba241c2a9ac151214552b609b81952959428e3d990a2aa671c8486c47718ede1dc436055318a6605c42b652e1868a4b82a88c5d120b142561439043212947d62e291f4aa1b543427749439dd6250aa66c13d2a22457a900c5b9299913d627a9200aa5f04dc0ef541f8b6a507aa96c16b1fed54ae21e8163041154a60bb8570aa4f055c3d98fcca907121ca415525924a21f49a3552383663ea2997c137265e47aaa90c42303c9547e1098026a8a30e6c1634adf8dfa5142321c64315bd54761278628aa3714cc09851eb826e47aa357c6af0b01546679a9346aa2f40046a2551582fa15c2a89c37906d9508e19783311ff12c56a118b14aa231234a4150c18cd24302a87cfd10d19543625f80deaa17138c0c89448a847006c00e808d034a0584a114205810a008406e8379040954263bc87750b4d541e14987bb0d1954163dd81470a9d210e4218f74aa070fcc13a83eeaa031f5443454ff880a111aa7ec0a7004d53ee3349208a9f31eeca5d4e278b6a4d340a98e2690db17a411f486b90da21aa82bc19520ae48a2a7bc38d023553d63348489119d53ce334848911e5251e0c8894690bb217422554a981fe52a2a78c9eb141653be2048808a9db4adc1e354eb808a0702a74c1950a4e1612a73d1af0e95539610985e6a9c7225408c501d883a4072a70c1910231537e1c683c4a9bb19a434454dba5ce340a885c2930f76054c88554d9830215ba8fbc16723ed0cfe10882a7067e08faa6bc7e710c14e3625287750eee0b9c9c654d5880e0f7422254d3865a0cc411e54d1800a4d3aa67c169025d53362728582a99703b41b650978526425aa63c211298d42ce01380a72165532604384810946009c1438083024b03cc09254c7854e4daaa62c195297d530e0c1856aa9830a9c800531b854e4c6aa5fc139209d3a1e24f8e86a97b1fe448050bb852642ea85fc4a3036e42fc0985131826a44c2a58c525296152ee0f289050aa552e64858923225d489633486f12449407614986fd0f6a407434448e191c22492894c38d225152dea52868ca96b0d141f654b382de404aa58c13b0a9552be07680ad0fd152b621185bb03c1529e10894a6a95702b409854a982960792a53c39b054e09fa2c1c1950a4e160aa52d4a505fd3f4e9a687bb1fa54b9e1569025873605b4973902500d552967d888baa9471fb45d952e1815205a4970412d8a6604b2a41c0552905453e29c914e87e30e6c1f854a1a4561212a4fc407088904962068125038152760b393e8a937108c17f549982a616d49a68905209d525e47c88b8a3f323e448e4e59829e0782711c53323f1245620f81e085b30b640448407064108de48a82370292055c72c4237922a388c714422b846e08aaa4ac18f229e06320dcc0450371524e29281450a9d52461a2817508720fcaa47c4830d4d0b5e02382d69d270b640444e878eee1de4024846e9c6b38d40ad81571c6538d674381551c693a2e745815b1d2552360a181551a05522e29285211a4d522615d87dd0d55461e33a9186a90f0aec9df548582a2451aa41c527119d52062938195023151fe33a82d3050551f6199832f025d395673d81451ca951ee33a86a2a8f3133499349498b5e2522a3bc533255951d60b281a5217e1fa2a39c211228551c647b8580a8df02a40b48037068a0392a36c53d2301450e142914305010f4611f83d10d51511633a9444a8d70094094546989061aa298dc037068a4c6a8a7c0a902610d1e3b483469f873f0c8a754678ef203e41b654658fa64a5aa31c7dd02fa3eca08ac13d0229439624690e4a8571fb45b853e389324d5a9aec29d26b94c06017930088db1ce42365133827644ca449c13b112540ee02a903aa7c33e449f14fa1828a)))) (q (q (ReplayFast.packedGroup 6 0x5a861589298ad3f187c890569d830a5a6e1569438ad331c142575495a92a41128e4c53923915a5e162924aad2b21fc78e5693a4c61212a61c5c529855a4600d804d22aa116ab47c6752d1b19f4306539b830a4e6ab45c179273511060bf8440ad1319a437890baa19312548645687836e16a2b42c713282d5a0e00d8458ad0319bc250966c9e7f3cfc431523b8bd257ca381c5350a6e120c25087f90e064bfc35286df0f9648ea83dd07b251959fe1568f48acfb0a549db887b10f2248c484911d08f654d2b3dc099204d59e6257858d0dc959de2e59070aceb026c9f65331812a4cc2b39c94b258e165498b5671a4361a8ab37c705096959b691c8484acd71264a12c097284959a638d9667893250dab32c4991e51598e22589c8acc321e4454965f8b72531234cc4990b8a14b434c856c8bcb05b49c9424b84961794313565d8326446ab2dc05d10f621e449189092cb3442434550b3842242cab2bc75d2441216642c86570f11216e1c2875b10b61e2a419c6550f0e1e3c39883550c4920b632b8f38875f288452e83af14b12076416881d1752207c5f2481d903a20cc5db482d905e20b440b8bacacab00dc1a2823e9b5f372c6d181411b5d44ee40789ee823b0d9c1aa810a818f03cc08e80c72275594e3d98fd8ab0b1264ac24597810e1044042458d8b2e163424256518c1200ec11d564f828a0162b26c1430522017aa90c5c12a41592e24c84b4ac931d743c55647899a3efab22c331065e0a7c13f56438fbe0fb2131c03b04c6406ab20c049093e11aab1fc32f066606940af8128a073128481c563d8fba54520b9c08d02e54d460bc9350a74f0cc419993a6ac770594b0556398cde4a32b1bc25505f558d634e92baac670cc41968609047958c633a92a8a8470b24a114aff86722bfab17c03b047d58b6177835d06a20cc41968289051e318401d823f0472180c137562b86620cbc8c848c5918a253ab14d60b1915589e1ae835b06a20d7caad4cbf8bfa1a8a648c32f02a2052409b8cbf190a388c648562582420632b11c2892575588615792bb86620cbc95d561b8552074a4efc16d248d074e1ae835b06620cbc13f82850cf60bb20e7c1cf03a6072c56141cf94c6073c50e49db865e0cb44ed89df076227ba926d24d212d4af6198832f25792e161dd83ad17090b0e01a82c32c35587e23d8550ac3b00d47e7551b865e0ccca8d4225805e0892abdc2b9031551f6198832f2af5491e1ad835f065e0ccc094924728f949269248872ac370cc41968609047d566e198832f054a4aea80dc331065a406a64fd59b026132260998157027a327cb058c88ac331ebc2a75617829a4ae2b0ac16f2c1542fe29c90be957b2b2c1d88abcac2705c4b0556118ac6582a474c7531cad23963a9879711d2239446288d3067a3ebc05a81110311583e08680dcac1b0b14035560b8a6651f2b04c0df06fa0392aa6d54d1ad1581e3bf883aa99f22940ef439f81520e7ca6755e982a657a23c2c86910ca1e143fe836ca96b0acca5a54dd853a5372941c923250558162f18624ac0723dc452537785424ddab00cf2d0aa517ee25184848be317ec2f8427184e24dec227823aabff02ac07255fd836e022a92dc539036e496aafdc71d2bf54a0e87a803b08be17a42fc868521a64a0aa80c43b2a0150d62979434abf71f4435547238e4617f499655f987360fb2afbc2d305420e6c13f55cf832a48a429395ce86ef052c19c82990f6a0ddaafac1b72b6557ce2668456abe30a8452855ef8946482a7f7c1951fdd453e0db914eabdb02a4a6755b98a4a04ec8515211a4222492abbc7b52b71555e3d9955691c30a849ac4377aaee2384346425986ee0962af5c1592bd31eec2a955e7812e4b1a9bbc53302e24ddaaf2c6ef0fda2a2a18dc29f06355636015958cabc722cc3434917922e48a2786c5271e1a45e2af0c157221e577e79692b8abbb12243f685b709ca161aa3fc2a528fd576e0a19313805a4c4a9bfc1911fdd261e3bf937e922f160c44ec89d122d141e2838986abb340ec48155d78e821f82ae2c5ef2b895756017814b067202da078c0f109e5089619c8224915f055419c88af00bd574e48492b88373128c0dc518385a6460aae8c7ed17a9573e44a89110b0939a609e8e68ab9b04dc7354e2981da467234cc699090924ce499814302b638a2ae5c4c509dd57267bd83ec822b028c08a55c78fba54c2ae2c29b0cd21bb449c55c38faa54c29d6c7c9275957060b894aeab7f0a841404f7d8e6e3df2adec383021156ee0ba834507d556d6ac395b51a095656aca8151026e3492a46d48d1a4204f468555b9883e0f129a7d247025d497e1f180e29d7f1fac92f4e9184c209741b64a69832629a49a74e899d12053c0ad8e909d133a240a88ebeab6f0d9c1aa810884930924126836cab6b561c0aa8d34a6ef0e6c9bb55b3873604c2984c1911fcd416e299817d07364c2409787c90fb60094058905b050955760c8955cab63051476f50e3a1c6450aad7c7590fc556b6054815f025d56ae15286a6ab53174c99c55a785761aac3ec919ea30f1c7c8c3420d82ea10e410655a58f6e40aaad1c4e5179f16dc3f68bcea65b0aec99655a1890615baacfc7b70aa543162e290c4a8af0274a2b5251842e03b49284325813a0c92acec5392559566e2418284ab331f7435455978e32) (ReplayFast.packedGroup 6 0x279441289e0934326cc41289b6911f26844f1811313690ff60ab92af111e02fa1c8c3fd0721395e3cb8faf1cad39a610091c495cb19043228b2a902720944098aee953b2a74572457f804a0a1a2bdc5330ad115e66928cdd028635a22bbc57f0af226e42bb89b08af315e42bd89fa9b5f07bc20381c095e3206457849f595b22b6c4078adc92671c9cb5748c9919227d449981571cd127d64648dae8aff280c4fa857f13652fae14f903096732ce497786350c9a2cda54ec6350c9a2a725f4c7750812544a59cd2ef17de18e459e4b35825206f2572caa10c722b92464cb351192367c0a38da6919304fc4644b3582aa24ca598c80f165d18f631e862f0c8a190459c463d8c7a18d431c8b348c7b2cc43268bea8c6718f43198be90c8e2faa319c6350c662fb231ec62f0c7a19045f74129a69e04a2082c215008e5322066c37d019a0412bb2c29d0f76596a903d2072eca034422c576980564d72bb3c47f09615d961be810aaec708ac1a3542181a25082bb0c135299f064c76f94ceaebf3be4452921eaebb162c7944fbda9ea247236ec4830b5a3ef436e84130b962012b54d6a912195d6e2e58728aeb3172c82c56a38f6640aa878c46708d21774128874b22aa14f433c90f0a9b314b40c0907909ba5a8c2b594d90b8e1e7486e542783364784a13921ea54b126404a92a49df73bec8e94f5381323d4ababcf93252d5d56299973caea71e1c79c87590d453c8e04b84991e455d460cd9230ae2b0b54846422d845a5c52ba7c72526715d363d18802ae9709141765749a20e4c2c3a5876b047d3c9e2528f26ae8f17543e88570ae8b19f491550af929642bc04242278aca0f843f242218cea0a0a003c227000e0882ba1c7ab22855d066a58f159b0609546ad4e6f80623c526fcce6f033637e2a75cf6329d53da63978f688e8b1d1439f853eacb340347d89658ae7f5594490573d89261212b9dcfbb004e119407d84f2ae73191410d8d4ea7f305fc9fc573786c20d4c1335735856249dab99c0911e1d58662d79618a3cf48e48f3573182ce404ab8bc4d909be467ab4dc17f2d351a463488484a5e3027c86441b1892a17340d880950372022425a92f12e2e13c2945c66f25155cbe37286df049e189a3b0c52d20f2137424a94c323ea12143b0879d0d2a1f82b96c90d10fa593ab64c5dd2d914ad604a92b4ae5700e490d845aae5300e49ff558f9ff6388c0b587e92b1d5c9e0cf8f0c8da701247789641282e1b4c22b5725832256cab91d23512055c860cd921eae3f1254257571d81fe4752a39c67528e53ba61758ee8ae3714f429d90e8ae33130c260812ea7f30b149fc57178e8214d436b85a8a5e316942d385370dad3ebe9788faeae2b0dec9ee57138ca24552b88c32d06f60db28acc41322b15c3e42286d6ae1b080c222570b893212ba7b0c5d3095d2fe64088f6117f22ecab84c35506ce04328cac5f523295ace6b682551a8d39060a881491c8120463f58810acdf206cb5948e9876223a2ab9c4972cdd556614f9558a9ab0274ab9548388a2520a0f4c1e929a951161579444a10f059c843495989222562b63c497200d21661c288589eb702a47ad4c91829e3242644c1491911406e01d901aac6700ecb195585812e56128f9c53523e54cb638e932ca88319eca2051fd81f25b1a07ac0f523f943ee24690fa8d9312343645203803a480a915c48324555c1e3d1848496f72dec9ea8be0ae0b4dec83b570382c20192b80c5bf264d5bfe26c90e89f4721fcb2e41f18a6600e426e8ffb1ebe07c47d156fd891e014c43f88cf001e474ab7dc2e9035e3f0ab7cc5cb1ad54e4647b9390adef19a4246944aa9eb1144a7a56f5828a12440c9903b10e649cc000800522653f862508fe0a0d3053483456f385621aa2b78c0ab220d5b5e25296d688633fa41748430addf1eac91952378cd248dc78356ed8e8a1832b75c28f04455ba636f8f9321795b9e00d96c908b15b962eb9070a81b248ca069076a5ab19a496a56e38dea0b2c79b56e189021a8aa4dc6ff29355b7e01a8f14adbb1d1439884e0adb70a6c37786692ca55b6679c941520dd5b5e7e5867b05ce008c2428089024e3fe2b6ac21121c548c62489230ada700e422c5099a132220ab68c499267f3d5c258856301dd1b4e369933ead9f025c77856cd8bbe1a6c906404b8036012c9208458ad9703e409847e9809602b423480f90fd15b262338383a5c64532103c20704160e0c085547589320254a3a56c78b2a4532a20c2a128815b1639090b6978b29b428d8bc4a11f0a9c8474f2f82ae3cbc88756c382b64c4ab60c02d00b55afe37686110cd212243624bcd8a1213dc2878bcc8daf1b5cb5ec41310095aee2089304ad73055cae256b78e9213c2b5acbf91ec22ed65fc96b6902320447b08bf92d69204640b881f10222ed2b5bc82b17f52fe6417881b17f15ad640b880f17612fe64138bf8ad67203c40c8baaa73f0d7c3a484eea7134e7c039521f8b724e2289bc14d243d3bde0cf91371dee446aaefd2af02ae577a8c6d3170092126423584b312963bc407c918d085141ce24c9072ad630214044801b049a3f941028fc2ad5f025c25a56ad8a6605ac2b546db8db6093cb0256aba90a054490b890d00025aa643e9272873f14f41cf56a788364ee28d2c7d123495a962f48b5aad472d6ca1c86a10add)) (q (ReplayFast.packedGroup 6 0x18341a887270f121c4c7ca828906620cbc216426998da0a6c663407f8e4a018c1448269062e01fc2bb8d4e84d31c7c031828906620cbc186826919650c36393871f0e861cd41ed830d0fbd01fe39283510e6a1c9c3c487131f2a1c7c03182890e8e0c5c2bb807e861b018c144871f0e4e0f6c1eb83c90e4a0d4439a878906b61d0c389880506620d7c197832d2c2609fc184830d05a615dc1f58c73037a32d464b8c8b0aca064c85289b887b7018c1448331065e09a41ed457786620cb401d823887b7111c031828906620cbc19683db07da0c3413f44478e4a0d4439a87270f121c4c7ca871f0e8e0d7415a826d0c1a111c31e8d4e888f111c04d87270e3e1c9403182890e861cd4198832f065a0a642bb8cc104fe4b0c18696428aef1c9415a871f0e6a1d1c306835d06a209b439387890e263e5431e44478e4a1c7c39a8747056a18341ae835104da1c9c3c487131f2a18f4663442d84fe0c2431e43db87b60a6c14e8cae87b7318414c8c64879310e41e443d78e861cd438f87270fc10f263a18735065e0cb41f683eb02fa1f7a134c03b07ad018e134803b00c60cc419783c907af5624184827e87930a7c031426986ba018c392835104da1c7c39a87470c1a1c9c3c4835b07923e541af863d2ab5098e1318c1a80ff183431e406386b61d0c1e480630e36201438b8c2306ba0d4403f844d04d212b413783d7085a58cc1ed43d786a20d74031871704de1c6c39a878907923e54b1a863c84d30d44031871b0e2e1cd43c483c91f2a308c1ae832f26aa4aecb1082690d3a1a7c31e83d6885b0d4439a87891946332c2118b1a80ff018c2168499012a01fc042801b257607a634e845a80ff126404a9027207a1d0c3a481a50a7e3ca2031cc5100c601fc0f48c1300fe175c22341e997fa0f240f48c570e4219a4375835d06a209bc61d891f0d0e24947e3887d2b1a301a0f4cc2307921c841ae8351276e21ec491826f18ae247c783407f984610b41e481e90aee18bc2568c5d06a20d6c2268743100a1d1c1ae8c13084659f44f889b310f622f456f82c9254218ac03f8c568c5f0d441ad8577089a07a41e48c230dd63174609967d136621ec3178c5693674b2cb60805d02663244aa882a72c5232c2317d67d08460cc41978923117a4b54a6e8f0715be0bfc3d782c9255209fc61d8c2b090615b42b49613054e060c09984cd181a306c603805d005a086c05190628b4f16d4a24457798ba10b40f483c91846111c2e685d318764e7c98b80510f66315c96a891d0aee53d461945778a42310a223d3a308590df687291f92ad107a60318bfc80ff1af44f44063885a0244b3f842d01223d2421680911eae10b41a880911ea212643a1835b0e920d7c03193a700fe022413b848503d211142238b150bae05ec424853f09e2169a0f4c1e906fa30ac216809113b50df60f4835d085a308c1a88267012230ac4d983db0e420df20f4c7430e6a157c3f3407f885a308c0488f512c3a0d741a882670e861cd403f81e90c5e1c843f089c113aa26cc6b9857703d64e8a4eac32f065a0bcc4ea8c2a9383276c615462f8e8e1cd43068c5107b6247c4e0442d98460d741ad83c905da10b4317963118f518be21689d7169618b41ae835b07920bb439a835118ae3144165871b0f1218ba216cb4b0c5a326c1e486eb085a300462b891f17fa19a4343891d124a21fc43e8f1d0002016a216cb4b2c361a04316842c93af30041e48f950e2e1c84327835d06b60bb43758c5718ba314416589d716923d2c5fe4b4b86ba0d6c1a8835f16961c84aad4b7782f24e725a4c6691b662d225a5c35b06ba0d441af955b079230045a582cb18ad2d2e197833106ba0d6c1e482ed050e199c0e987170dd6315c62e8c5113ae0ab41538bfd1693306c0168fd92d8221ec45e892f05fa20544ac49d798a231743a1873506b60d4461584470fc22dda4eac9d50752275a317cb490c5e18d45a5869d16fd2d265a48b810d3a19045be4c9b99360d441ae826e9b670a9c0e94b77883a1ed45bb4c9ba816326a6cfc2cb09224e2264dc35d06a2099a589c41d05f92c3e021969493670cbc1968b13065e0cb41d683bb161d0f261e492bd28fa0f24385835106ba09bc1969005085915de20e842319350df662e837d185510b63a387350c1a3d2a1ebc2ef06a20d6c2238ccb06fa33021e4c70f0e261c2c37583d7085a0d441ae826f06b60d7c48f955b17fa3174a118f370792306c61582a70aed247e2f4835d06b60d441af955b0bde306c01d94d28aef58ac0e9442d8e0a31421edc35d06b60d441af955b04aa306a1ebc71318450f263da841d123e1a321bec41d13b507be475801b225a19e422c845b097e43a2068c60523cd030e1be810d240e10f421681ef1cd20f5c1ec83c907b60df408580d101864fa44d98576998b356c66b81571a11191e3238aa10c962b9a323c64d0c8e2a7a64ac68f2d191016b47828286171014185844c97d3102440349e380d6027a11bc23713c636cc6d381351b811cee39d84e0911321fc44449e58f6617045b449e393c63e2c6d049e3829a04ec6cf43fd80560ff24d9d1a3042a093413f457797d215dca8949a3abda0e7c8c049a18cca3bb432f488fae6e1132412c483211d15dea8487730ef215dc64a8cc5104a223a16bc36905ad20964d089b30226267441289a29367) (q (ReplayFast.packedGroup 6 0x20142968495218a51842d150e3981e30349e284971a3e0a549a386fd10f6248c803868d21a617a48d786170c3e436669484711a45261e86c8149027a346c2e980b5026652346948d2b0fba518caaa95151a4e11fc29884af0e361c146979415100634b42db8986a1b3052409e8d1b016a04cc606948d181e34ac3ee87172aaa120c2f886a29eff4e8c67542518c523dfc1288ef0a16719d478950a58cea0abc9df508f89aa41b686994a08eef1de43bb846687a30aac1e8506ba86a51a2831c52f0a6259c281bc2af0cea3ca42f89598a05b1c5c3f045e78a5e14c4874845709b611fc24190d30c32179c011846a97cf2f945f3882717591c1e3839298a047187ca72501ba1a641aa7ffc35706a6071234ac6950909037e92f80de9f931f4c15792fe82ff05fc9c94faf8a421ecc8df4fab842a0b7c9fd4f8b82da0ae4a1c4f1b8f3a3ffa786c59d2685096612082f504b13bb626a8456880f101c0e24eaf8a42123423e4e7f8cde1c14ba94e7d8a5a4f6273dd00d11e64a042a74e7988e2353a151c16f054539a604d90c89cab1ecca8796a29c5f1c942164db3892a40b25a4c6691691332e14a8f07123a249443f887d1e3a00049a34cc78a424cea660d6e31aad32ee334925899730a3c6ab4cb58072444cb8d845a9963438c3534caf82ce48fa215c49509090e661ee8448814f0d1401c955301ca59549b580ab014e441c748842b07320faa310c2450c4209ba656d11108b1016614a80591a7d326633f839d211d016602c828d0c1234c264bc4950a6a1212649c4e70bb1016614486750d520a241468291192632b473d8c97257619d43d787c70fb21f4c73f805927f64d6468d8cb1196a38ba02cccad051a0a241488c93192e1f4c73f87d90f8e1ebc73d8c99257619d402c8e2f1966346c72a8525196a0a141c68caf0a4a001401491491df2117c4819022996b326400f82170e96136422f4cb387360a1410b89a280b31f4c73f92bb19321f643d7867505de00ac0ab8cb11a360e6c1428025042e0854a9d841100b221e4484902b1cfa06dc78f82ec9963055c0158525195f16f499d4cad85120a341488c9719374d841e84c97a27e39e2649c6750d5256643eb8e79007641e4108965122c608fa1e8c67526aa0844304803b07a1324638790d89907083c7794c7b89aa4652639c09f096531be79c877f167918861a982ec809b0134310846a98db1c143724c65894a2e02631c7210cc131863b184c109c12fce290912f0f6616cc5dfd26d12412ee621d88609703158c2ae856720d92dfe3378707290d2df67a4957b1ead2d2e26d941096931bb492c4b1b88b2006c2344a358072117c8f980d0940b1eec99d431f8c124c6a16cc087008a0c7c16c8e9093d359cc8c648cb806e42ca1fcc32707f2232c4eb475f8ebe00dc9e349db8822532a4ebc75307760cea3afc75f279527563af837f069503ee07d8eae93830f5491e49b9ae9a3e4435349b3a36e18248ae92630ace506248fc4cd2d49224e06f80e3068a063231cc62d0d5a203437987ed1f222fcc31a863917ee3eac5a047e1892612ba2bbc7af2675111e051889284c719a424888fa838f308c0e382630aee589a0e3c57718460f6c031802d088e589c60081c700723f1c9ff845918763144266829b123e027402d8c1310f21f84b558909188648bc24a902d18b9247e031835d06be505c96d41c7980e0f6c03187350e92071c24a93f5096612bc61d84e1013a172c0ab84d3255e115c6098c5d10f217f4484922f18a1071e1af83510216301c60083db06b6310c9cf848f136630cc272891f038e30340cf8f0d0a2e28d24d9c3db00c6124ca0b84af08d202742d7803d1826322407f91de923f310c6038c0107b6010c272891f1826322407f91e0923f4e7c6218c070e861cd41ad8749013a5244b1d8f1718ba201c61d84e118ae134c3f68bbe8fc304cc0a88c89026e491c6498fc719051a7e19783330a724c8a32cc0bd0a2202da31ec7f9206d15de61185770c5a18f4a3e8f948c7b1cd41a8862d0f1a018c1ae863d282e2ce4183964504d918f639a83510c5a1e3496e862d00c60d741a8803b04da2ce2317cf951671183604b93ec8a0f281428389f68aef308c223c063085b025c78d43dbadbe2ff21ebc8a7114a403443f8fc900e10cc63f695ce862f0b4cb22430d8932025425941d390225ad45dc407f8e6a4bda031c063051201fc186833119720f5c65d8317195a0a6c14c8c6303a6355a198c06305124aec1988317061a01fc0318289085a0a3c1498c611a9e32bc0e9c1d300fe018c14487430e6a0d6c1a8832f065a1c841ed442d86620c5c186807f00c60a243a1873506b60d44197832d198e32cc6378721051635bc0e983db812201a40c281790fbe11341f64331862e018c14a828d2c4632ca18bc31700c60a24198832d07b61964b1743dba0360c5e03f806305120d741a883da861b018c14492bb061a18b403f806305120d741a8831719760a6c1ed8cac862f0c34316807f00c60a241ae8351052a0a341ed8cb2861b18b403f806305120d741a88317061a31841edc26f0aed0c36031807f05120c321ebd62300c50c5e031828925760c5a1e4c09926a10c5e03f806305120c5c1868c6e862f01fc0318289051e318c186c1d304d302447a4407f80c61c9438f844700fe09a439a87470432) (ReplayFast.packedGroup 6 0x431424a90b8879f0a1c1e78280888b0f7c2224cb9853232e28b1c15122c54a06272804326f141fe1ab907ea4db05b4b0650cf86aa0d84b86437b86aa0dec86751538f361d648a94f8f87d23e3a92fc2931a7d481e1ac8365088923566c98d6d0f76360a3cbc3f511aa1e5a7edc35706ce09ba498c40b26a91e5e3cb83f5075a0e3a3b6c9310ed922be01788ae918f120c4634e7d853a481a4d9c6751fb5261e0be898684b3192412c493385764f0a2e3c5c71cf90b0e16189b285bf1264499410585be04125dac81f176948062439200a3cf479c0e352578a5a530a8e2c02b2389326e24a97588acb0b0464d41fd87d21592061c1fd01853c3624c92b490af125cb4c422790ae089a421c4c51e19013624e804c881310244214f0f803e3c3a472c3b111c91e16aa08784a47f1274ab642058206081291ec02b299922be14b88aea0b758ec82d5207805655228fcc02b2a4d433e33190ce976b1bac5da51e7852a58b28e2c29d2a9546fe3b994d6a0af04d482b51b788a253ca8d1c28b260146560cf8d1a8b2b16540e0518d840611327bac4151ee9275e1b789d6a2c7066c8e7488f9f2e1a8a123c2470c550e061c0888ea0931dac1a6421f8026087a0bcc17900c93e9e2519048957f0d5c7d34abd957a0ea41dd8abea1c7055498950b98a5a136c26a8952a0bb1cccaeb420d85aa0832827c163034a51127edc39b055e4aca636c66f092e31b27ded1db209d369e38d90b896e713bc8e484f08a3314645b9814f02a6052c6d34e41892e093e1278f850dbd38d63e9818e81c75a0422d40df81c6037c9e3457f8afe04ba6e5c0ef1e9613342f4950f0aa1370625282e7036936fe37882951b3e0b2c000951885cb0b9433d828705020e541634da19df63f125afd47b058d29262b391408a3338d45b98da102b23702286ca490a1a14645af4b739b7e39045b98dca9b7f38d46df4fb58a72128cb434fb3a31e1612429c0ef2dba44822b2c56510a63e3a7bfc5671ecd36be075810a87cb047c20689c0845b0f9411648598eb6216246bc52d0ad9227e44f88d697b32f646d74f47ae0e4a6a0dac1b501153c2628d8ad89b5f0dc47a34da3870a592265dc1fd1e112f667bb88c0818704040614889acba22248ea4bc19f5a527a127c6df049e1b92352c6090d492dce0a681531b45276e016829700b5254e8b7905c925719bc38086de8a8f1704acf454581da36ba2a1c60326350c9638d86a4848b106c0a7892a841b19ec7fc95bf1dd6254a0f4c5f11e4d029e099813d1a062f647e38d2502b6348401c80a703d234ac7d9820d048a34bc2eb83251a3a00b42a1953d1a3e4d1c5b9887b124644943464543864a04cc09e8d0317b23f1c692815b1a42029c0f48d2b1f6608341228d2f087a175c3d785450a86151c43289db1fb62dce37d86f11a52419c69649db9a3a00b42eb831f19d634ac02889671782136499c8d1f268e21f41318d2d0ff21fd43e1c53f2d8d0c965ec80a7027a340c0998fc71a4a056c69081e91a560a9c106431f812a592a122c245054e3472122cd251a5600e4028802d08b617a41228d1f013a4fb485894171a5a522c6918fbd2ad108367d980391f8e349418f8d1d005a0834697845b0bd2091468f809d27da42c469693e12856349a122d525225d083618f8fb30072303c60685d7041a347c3e18d2920ce116c7bf8d2c841b10f42eb809d041a0c94a6a820b020609144ed47c38c5a347468f826b0df60954583431f9f6600e47e38d25181e30341a2940b1a520c7c5b98d2f0f863ed25b9c80d0efe1be4b6c8b6c863f34a49b38d2f2db21ecc3bf8b7283d304f468180a71f8e34940ad8d210072303c606845908b6137c26c91a124361f1c15786a6814f04f468180391f8e34940ad8d21014e1c7c38b871b1a3e34a469796d90efe0c7c68e826b051a09540f48b08814f04f4681803902662f647e38d2502b6348465d8d1d08b2029c68f940b1a5234ac7e38d25099a137c87191631a5a125c3878d2f2db21ecc2de877f17c646063ce87dea2c74c6c7bfc5e919963dfa053cfc70e4e029a871cd2b1f6600e47e38d250bae173469780a71a4e116c68f85e917e532ee69586eb027a340c7e38d2521c61ecc69787210e1e34a465d8d2ca1c704f4681802d02663f1c692815b1a4234ac7d9803908b634ac37585e924ad3f6e99c8d1e9ebf1c7c99c4f45a0f23d7c87a8f4497b304f45ec95948ff71c5c69440a7981e303421c82b30ff656ec05387a109be1f7a7dad31b220e1364aff4fb3981e303414482950536347c68e931b1932441c26c80a697b33f1c6814ae597ba2f7c4138ba6930f17549e84683a34a1c5434146d18da2218a4b2cf39282a117a341c5f124d115c615793fa827b055c2b8813d1a4915c64c38149027a346c05a8133291a15c48398cea8ae3174c01580b500a201b47ed8fb32aaa15c4693851f091e3ed468f8295268e21ec4398923222634b449a8d2f0b6e259426d89351a5e347c14a8c0f181a174c86990e3253a1a0c69487870efe2d9c5ec82a70462347412a8b2a92cb347c69786fd119e1a1c4b389650e160a9c26d8d290f0e09ac572511390fe19a4467800f1e393ed62e9809d08723fb4105953f1f6a042a7edc06d0ba61ebc3ed87d50f9234bc8718d2d0cd21bbc7ed8d1f013a10e47f6820b2a7e042c9be83531f6a))))) (q (q (q (ReplayFast.packedGroup 6 0x2a6eb598d568c772a7c54d863b154102ce01384c901655496a928ceeaa7b1fe42e585a8aa4f0d441ae826f2b1154961458cf2aa3f0d847c28f92aa3319bc16086a4a85f342c0ad8d0ea55702a417781c700760acc1a2946f2a3e17e49554579814e05142bc4fc3853a0a546ab431b828a029a124c43904220b4ca17831b2ab256fc13084811f8506d612481b4847b035411e550f829e543aa8ac15102923922a89c155027a3f9c6b7546f873e4444a37550f8292390aa84c151029e3b021b6c10506d9541607a85008f3700ec3cd54ff85825662a79c21119324c6cb78802684af095c21082fea9db1494a8254e589aa4572a6bc52d2d25428633990a0a8ff131427653598cea4d627cec0231f394d6615793589f83024c7e04ee9882a3ba27f5d06b0add3f067e08feb035e0ba425281a500460832a2fc0a3027e02f2041c2a50105506e68a92ad1add4b068d68d1ca34f0a94383518385764b0221fc3b10ea6506a190d38d087d020e049947f23060b4c0118321010e020c21c945f034a469a9ecc01d116945ce9ec9172a9a714cc4c354cd8672055405d54cb85360a5c6b74943928624023cbc3ad0f2d53263dd961f1fa9530e26d85f3203552a60ad95a4a943158465f549f82de46f2111c5e90445525e0588130900320043724f779ac217f46af49458a4a372a30bc675277e185a474c8e91eee251231eca3f0c7951ae25090070cf6205a3b4c76916b551a612a8d0684b3023412c96d6a8cf084430b478380861e0a658c2b10cea3c3c6585461a54e33faa1ad69b1aad50aeb4d8cf2a8471eec6b95419894657f2777c7111ddd504633d9302923f247caf453e1873642fa9efc5391e513fce28f8f28837b0dac1b281bd1fe54f662f88f28a7a314cc7944701a76635aa0f4c66f0e0207a425292eaa4970a249258cb8a797106ca5453c79fc6359420f8d568bf714b42fd429985321eec0a99658a6e70a841cd9372a78703d4098534188f61a2293bc4d9073e43a207bc0f7287149c633d8f21894245bc7904f2b8942401c8b78f2a844b004c11252558f7600d4077845b099a17a486895e8a48714849219590a49b33ac9738cf29ffb1eec7fe5133820e03fc51150d7899a57a2863c5a928ce168a847cf05059649322a3c1530a8d422e017971c9e4b19d47924fe38836431a7cec2e705013c8625092eb1e4212127b9c15329da507a714c28b06721edc1e34be982a604ec6904ba380aa495251fc4a122dd24fe1ce828292570e541718282916f0b049a047838f0645da23cc4db0c022d6a111c6670d0d005e00b84792bc6088a3d3c2930f4d227e2088f9d05d9205eba182848f5b1d547a443bf8bde09541df47a78f76372a38ac71522d11e8616e84a501123fa401183f70cf60a1c022870d04be402caba83230f4e06dc2188be88f3743d4252845b08b217e46328b4b211d1e467f480232ace5b5a3c2c907111a02ea3aac2ad2dad185e33a8cb083d319bc7938701094a58e40f485f10c2e1a8c8b4975712551d3e29784d509951d0e20e82fe8e7f182435543c382b6435a0f4c66f094a07a48bf43bf8d1a001c1dd82fe876f02a401c802687675bdca4b82fa875f057c9f443ab8cea0a1a1c8c19f091e05148e741d58ce212120e7c4bf08b600e427041cd839e07540e881cd14410dd629e923286231d9c84543018a4a24f213cc18124ee14cc07b4259811a5a2a07bc0a9006204ac7ad81c504f203da120c241175213f45d142418a2a140c5d04235902a206c50640bf8ac615841f940bb817e001405d422d8e42172c3c2415d8086122c899800523a1044e7ff8e290389039e51080e70226057452e87a1046a29fa089c53104b208b40898a7b0a6209043e4856c848314c46b98d570dfa35bc3e2856c845b044c53d8531048215b43cd87c90f820e445408d73045a29f2120c0e71442057452e87a1048229fa12cc7c10ad909061e183bf149a0c045314235878609d45264113a7862612073c5310ada096411a8a550e821cdc39f8743245628842a087910f421f243e287c11ee6297451f815d01ce355c08982f314c5039e52a8259046a3dcc51f82410f4229740ae87c105de0eac531837501ce2964188882d14f10c463aa8645116d096611a87410e6e1cfc3a1922b144215043c88a7d06221e6c3d087c90f8a1f045408a5d02ba35cc40d8a630756044e52e844b03923f8c02b811304b228da1d5c31913090c46298856c846b08d453d8a7d07220c4453f43918f361e843e487c11502297440b815d1ae50c462989270846b14c41888a81046a29743d0856c862314c43cd856c84b307cc4c2423594f605741c687410e6e1cfc3a1922b0a621fac3d687c90f8235cc116c81f27b6298a0aec38d0e821cdc39f8743245628841d383ab076e0ecc1d78a6314fe29349ef822d06f208d43cd87c1043228fc53c8a8102ba0c041888a5514f609649ed8a7c84b3205c12c893f0e9d0576a7f8fde8227044c0ae889f07214f0e39f872f0e861d0439b84ab20d94e7626a856aa6cf0d84026880aa6c32ce479d8b32a17b42f4b838806a69f128c85c534396663e1459c5323805604f402f53019f8e344a97fcd9525ef09546a952ef88e2356296dc4950b8a12148308ff124551b463688868a57721cc94452b58736058ca358286a567167c85e52a9892611a4b488466a537) (ReplayFast.packedGroup 6 0x4f962288262a60f19ec983900e9c8b577c7224bd18c2213945e853cb805a4faa5c3cb87230929be051813f14dd2b8e3088ae2a493492402e53bd89ca245a9d3c90329614dbe14d95e0a6c711fc4c3536181fe342201fc8bd125e21fc01f5351852a494a972d31d10e64b929a1cced032a33aa998d19500e14b6e2dc923ea5a71bec17f523f891e149c09c92d3297d142637d827689fb2d9428b84fd0a1229445b18f6f16b92fe623392e317f11cee7fe8fd12a0d098e1318f04898f1314263812e82e705cc449457d9a2a03fc69f43bfa5ea364a13bc293077d09ce396873a83571554121417392b215f491840b399f617bc677408d8092127c01a808d162a05cc7a492a1129609dc0d58273016612128f8c2550bde5baa8cfca7b0a362f724c4ccd3020e333c07f8988a2e707bc91f513ba62e542c7d450afa41e42ba892c02b1a1903de0b3946d01ed444e13589baa1ff4f2c015916b114d43ce01d94f2a1cf5b2489043c382b64d8c1e150378e665bb2818c2952bc1408e2818a869faf066ca4c4fc1807611627b3c5e704852b8629085b10f7615221d1c3a315c1286e0a58a1a9ecb1484ac44e8b8f5e514a123c65f048e19924b6d3bd2891257e4af851b12d92f4e539851b17a539b69f884589c9741448114ddda24a332a6e0c193297d36ee14a825521cd36ae1498d6a97f33eeca8648b3aa0e22cc00343838c3612741c1912c8bb700d49d38f4b01de4c5c2f9834f821e0c42025c8eb009644b2121d05f090900fe14a86f10cd20b2c2488ccb1b7e3c744ac8f0524624ed436282430bb600fc200834e97cf02f44488550910f00acb8e4263910e098a5f0d5071fae53223f3c7e71ece43ca5ecc2ef038e0adc87a8bd8976f1fb45db4bd98c1253948cf4bb78b6e20a25dad729266a44d25d9c6050d452e9e30483469733505479c8456905320345f094ef1f221e244144b97805a4cea5c9d74d10061e942424b8f88964f1c5d34b89a01a255a4edc2a522e520c68ab93d5044120764ed8f2d2951144e9de92c48a1b143428948198ce218aa31fc81d0c7e2064418882117ed206631f881d176620645d74aeb95ce2bac563473f856e1cfa5c3cf6d126324c4ba54801899a45723c4c80910060d4c397878885d712941758800970b3a1ca914b69894a5bea5a9c47f2dd12d0e148936e8af3015c2bc4b31a7ca50ba578c2ab28cd2bb68e1946a95cb18b49a14ac98c5a4d823d0c52d25b50dfe9c687a086f70dfc1bd4ac1826e533a506d5091d150cbe1978a0c80d34d440344abda1fe3f02188c7790621205e2418816952b58ac54a42d786ba0b5a55dc53523e102be29a80ae956700ecba4489380a6444a373c037112518e62b986388c4754743114245852209121fcc36f07f10ed61da86e6952b4e346e043b187622f6236ed621206d098e029826285af0d9c16b4405a0621012274c4810db906c699881b0815f02bc274426f86b20da41374a0d8f5613243a5482f83f2080c2b6482b891e5c9a289c5131499208e54a8823105620bc506482393da208c4f74ab1940e282c4078a08952b2824503882713d50eee1dd8d7287530ea45cb8b8907622ec2508ca1d15822b2217bc2f7158e2a7c1798ab085ef284417b82f5152d284654a82f9155920a6572882917c620bc5d54829905620a44118ba8875b2af45598abb075a2ad24c9c2f3132508d65088235227627b24facb4316622caa20ac41521790ee65a683b8902727d44098af115d92d365f3966f17c620545d443b9877235ca570c0a928da04ba1d4cb8517260ea45cc481b84220aac11f4649882a1044372463b8c9218ec6ee464982b6050c7364643a8da04aa31fc81d1eca2f7440d8ba68c77051c6dd43bd8c760ef43248642877b2b9c31f8ae08777392c6d581591bb9074e40881d317f22ed44118bb687730eec1de8b8f07722eaa1dec3c1077a2e1a1ddcb4d16d20eec5a9538388364e0ab22d645162d588eaa58f4aa0d70a24b11906aac8b2cb440a8b2eac87348c8d68d0c922b066c0a78914ac6b46b468c5633851a58c612a82af13754e3e9c781c0ac5f34149568d34ac5b44448f95629aa961a8ab13c255293538e60158e38ac3b1494ac4560f8672134c07f83fc8b4f21e448488a910e623dc0a8819b091e169ca4252d3914e229444a887f25a5473e00591cea037136c80d560d8b7e03fc22355fd88363962ab6c19b27714efe27a94488b4f13d42d3475b8eb61e320b0c33902aa058296fc297051a355a967c037068a05d408092dea56f55b467048e382b64c4c796911e89a3134426788e2a0534fc4276852f0add32c62928145259d2bae40d8aea956f2adc17389011f963bac814421f8a663c9a0b0c21f017901a61588cb102c201a27cec159083a1edc81592b71c5124562dd89148f071e0c76f800522bd2ade3378fcb055e3e72199c4e5156d0cb6199832d06be0d44b0751bb858a4efa30bc2b12376007c30b519583364652aa2c02b2a8957b609e8aceabc703ec27955d7834a0eba9b7c15b26dd56fe21185c103c156ee99a8b5aab4b00b48e8559f807232b2accc4230b822e9a825c42320955646266958982a25c02abdc335078d5526aa4887aaaeb11c4670556d84aa3352aadc7ff0fea1762aa9c0a9004d26ce0b1921d1365552e90e8484aa9322f4a4d554181221eb23a1c6ff0e85)) (q (ReplayFast.packedGroup 6 0x1a423e0c4711d011a462498f4b006a4aa422c87670ef24e0426a80fb09de171480c93f50d1e32542ef80630e524ec4883922b0fee1f040b793a51f5a2f043c688628767026c6eb41e7a7ee3f1c0f343af89ca27e20f3d727199a33842e9847119ae336c1658493095e079c38d869119ce3344a2a974883cf174c24984af26fa1ab49548cd705962ff45ff8ce30e52079c66f83af19aa43d401d907708b217e418890d30f82261ca2996a4875f1bd41658255051e367c1d783b283cf2ffc0f348298fda20a2ba4ccdf0a2716dc28941e780c6174cba481e725355d260319003217220fc8fa5727ae4e3382ba1c09d26f95c9e04e8471207a124c66d48ad9b3e0bec00688ad11754b1624885b725895c5e5c98be489af431426b87a0a033126c80c515ba82e018c758cf4b255200d422c834fadba0d3a6ebc493267d1a46299869128a5373e7ba85a2857b375c75882bd1b9d375e8b384711bad3d8e7b1915a835b14b42e284951fe245bc94d90b9090a231c0be91f520ba13c41b181ad1e8e4e9238ec71d24c15c562999714a58b149c96248ad915a47c2af5c4d32bd5371619c8be78a4a028c5f34dc39b8a370ab8ac16f0ad91346268894eae2308441548aecaa5f064ca97570d83263e82b80c1492e415bee15083952e295bce47f883a8f0b134c19c80ff0f095bc6a2983a89c7300b471c51cf82e2473ab76c44f23564552b75d50d06215ba60dd82e31f515b2e43a9350ad9300e40678458ad83311467c8c412a123442b4ac14502ae5a5405356b58a4e029a13bcd6b1a9a09dc6c5417390fe05cab59cd6d0bde351a9d5c5331a514e76277884327393bb6776833f89b63d9a082c211020a0a9c19f93aaa6eb19ec9ba56b189be0edc10b946cad4b5a9466f489782ca225ab4cd40b0c4132ee4cd8cbaa2f75a646b348e7a38633421d7c03d11cd057e0d283af22f6057c1d0847f2d610816042801b04095abe9738d24ad5b04dc05346c98c1e1b22b52cccf19b23344aa292d8a30b19d4b794fab9e76590240dc2ab26aa3db48c2881b1f56102cb8846af91ee1abab4cd2e71a455a567ae8d0ca58b014c334918f258908361fb820ca3b7476c03846af8a421abc9044be997d235a469c81391a492fa69a18be91a6954a69538ce48287050c053527982ee54a493c96d4aa8b5234668813f199d232e9738d1e868700dc7b6881b0686232a896d39b2dad443687a849d0cf6084480385310a5e434c883910c9d473a8c40b506ba0d65a4c2b7507b89aa3d9e3bb8f66897b23ac896801b0ef2116483d838284930a6c6a440938126092425e489d853a551208bc0a3033e045c44e92c4aabf2d2469851ed853a351a44bceed08ae557c22d84db003a47b232cc0a3005e0ce409f8919112e223432c5117947e45cc7254769869a136c3b44df9a22e02ea522c1931bf1276e19c8a448e331c644ed56918fa21c74ad5505b8872416a1f6d15707d93fae15d87dd02fa3faab47c1711add5a367dd96cb09dd5a1e7f890b8acdf126c3bb8abb893642e48b7845908ae007455d90e89d4b0a6c14e8ea481e73f9c45a82d101e53a2e7458fd8a0b70a8482d40f381e60712b2ac4dd2d595946a7694349c974c2c88384df1c964442a68c64f08b54d0e0a981471a3504ae7dd84ef0a7604aa310c03b1eda182415582110c4208ea958c875112a5344939490f8a4a4b5a3b2c5412b06055c68243f1a32a4d0a1f5c16308720a841cd83f107d61d943ef867f25612396472890eac971dfc5f2562d83260c02b10d5df1b19587e3d795ab8cea56aa5d3c7771ed52d1e01c906f2c122e9c07247a98f522d1a7b5c6051ed528d689a85fd2cae19920ead0a1146a075488851a189b213ba8b9c4d923e51a961528675007618247b686a5061243da1f8c16307e1214e4298f4a9ed74684aa547ff899a5b4a386c29d2a150b6e3ce8f7f1ed62d6a12fc01d08b507be0f7849d0eee0b6a0f7c70d094244b430d877709d6139c0f786df1f261ffc12f90e90cc10b6e38682db22e5585e14e83c2a3ab45743049716912352c444891d4ab9317e4b169106a92b3d2c2f980ef225a0e0c51f83108f0b05343c295e8a89f136426f91e4a607240cb0b50978a425bf2847d30309064ab25a3c7ab09092ab6b1082af0cea4d641cd8285004a085410b82ed289e0d941a984112a761f64ae486a893b32d1c556806113b122fe37896890596249445f90969f7b054c2da8fbc96df1bc48474aa78a725252113cb65154e2d541138b6ea96f09542f794b69f7b066c7de9750aacb11442908262aa471ecc797551d9e920a246e5550d893645ba5f0c15b0522017443d8879124624245f0550b9faa11ec1e151a38bde468a85dc7bb10f621e449189092c3e42ea5f0c15b17c1542601f9350a3d304fc0cf80a3258a22748f45471a8e2240aa79c291052a35baa72c4bf0ad153264888875279552fe19c8155016d4ac69589188977f1eec5df90ba9c37386c70751a9852a00fc02d48b385260ce412a85ef1165144e28991a8807f21ec01f8872a16b0a4485a805c9e670a4401581551e6551ae2de854aa8cf19d415791c0a047183c27b839297a72f4c2829022a89317bc897542f82ae1ecc88791f910f211ecab251cf8a663f9c0c8839b00ea0b242bf4fa1828a3e8400291ce875321944348eeb27920ea29f5d0b908b1) (q (ReplayFast.packedGroup 6 0x3fc01788892e7a359a50dc03527660d3426a85e91436319c1458c8d08e6322c7154c8d88360b2c24881931d224ee407f86f11a29322e478806113b5319e01a93b3149e018468489db19723dda527c8f11a11286e6a289d91d22322c7308c8d16de434c82f973d1cb9276607f8d06929f03bc01a845b1bae432463348f181fe286a45cc16f039203fc0a58a1913b252bcade447388360b2c24886f105262dbc17e93b9117622e40cd81991f6223e434689590f6a1fc44a788f108e500ce71d82c319f644fc74d86ad056a07241618691276200cc80982a9030209c40838e8119ea33cc67e86110526293a74dc2b5058633c2748c41b032604e484c9230858707243568e91056a1a4474d93b1189e35b46bc82c316de364a74dc2b51abd3a460e486ad1d220bbc34886f5059612449d88471186e0b0ca598d7b1a46359c14981932d4d3a460e486ad056a1a4415a92ee9cbf16e4a674e3badbe38ec72f4e8181fe33a272fccfb0d5a0724348847119e938eeb6f81c90d5a38ec3488e5f1abe353c01a9697039235b47e3828b020e1da468982b113b5397e70c92ef08e200d4b4b81c92e6a359c68682b1020e1da414589da9c7700d40e486ad0d2238ec6af8d791a9e010c16584911b26492c3788b6f27662a6c9c44e3b9c324bbc4568e1b88e235ea70cc4711a9128be07f8339145d276e07f89da9c1f027c9ab4409881233726e7c1330a3236b40548039231232b2289c4932dce11aa204c1e70a26502c2048dcf0392027c8648e0e9c2306449d24dcfa816373c2048e0f8d5a3816249907700764aa422c85f9097e13bc700c3670c4a4b8a6e7c40905de1ab4a05907700764aa422c81c71b3f17e4b754409a8162f2a1f2d3c90cb640ba066c0eb021902be2e284950a5a3fc401d90f5053e08444a990b9253602bc7df91f507ca0b441678e91009e40bc01393c9019a54121f2c49522de17142968ff117d60f941ea900321ba1ff420487271d2254e25ddc5d12b852a160cd8d9e8a27079c6668a850392027c5dd85131b6b1c5c9ab84b70bfa44d42b096e08a27335c1658cd504d6338423882550dea336c4e1849328aa3ca438d8cdf0a66144c6734bbb83922a1404f8bbb19990cfea0b806309260cfa5ddc49119c6335c66a828f0de20b2c4568ce11776124ca9990c919ce337c211956c9777338c4568ce105961bc41478cdb17763f1c21190c91b9e1c846734d9f832636d2542ca851b3e124c5fe8bff0e32367ca2a84930e3e0724702969119c2337c3568ce70de61dfc3f68e0113363d044048bf69c0b03fc6e8cfc7199d367e8ba8bca950b33346cf8dd109262a1439295110d5a338c66f8ce70dde1fb47e381c9020e333c07f8e0197262a2a542cdd11b3e33846718cd50bde124c0e486ad1f8e4aa40838ccf01fe2a146eac727286d2a1666f8ce10d5a339c3f9877f0fda2a3479c8a849ba3367c5e587251f8e373e0e4810719c6336c66f8ccf09ca066c2dc80ff1b861bbc67385d1146e483c5384dc394e6483c51c4d9f9b3e17147e3971f0e4e33540e4810719c2338c6738ccf0bde170c3bf80ff14fa3ce453c4d9f8e4a4fd263bd22727852f2eaba8cda971b33843768ce297171c842e88bca8be3186433a8f290be245fa456c2550dea0a3c45680011b3d29be25885d10e5122b612a82cb0dea0a3c45649f98b8a235a3d1c71f21490af67f3955d26ed079e3418d3903ce1a0c3d1809913f23d4415e8e051c024e5c6f78c77013246e401a8f5708b61164b45967b1c3217cc8cd810f1efe383c70a86f106220ce464a8e1109ca2e2c5c687211c350af604c8f51272e026401a968b2cf65c0c5378099006a11649cb84cd1eae04ccb81967b2d16360415e8d0e992b124ca0b864f08cd0af60178d691a4a0ce405182bc94df3a6c71d8ea91d4229bc72f49f9930e1e8e66e868383ce1a0c66989f90f4531a62e290c51e36235a4fcc49308f203bc26a8c131ecd1e8e66989f919da1e8c8dc940b1e9617a46998d3705963c1444088851a7634fc6988fb1117a24bc33486f112b20a3c17e90e50fd61a3420b8d430f5e1c84abc47a39f8e041c9fa8063092a544429684850b8a3fc40778f4b09aa20b48748a750f463e7c07c93a498cf41f49f884b70e4220b453a49f999a61c56392809b20fa12da341d3f703ce1ab42e98ccd13f21c5c94793f52672120424985fd197e115c38a85671f224fc466b8cdf05961a0c2728bcf19cd27e60f385d313f2124c2578063067f4a4c26a833e93f3502c3568cd519c619a44fc809d035a337c66b82cb0de20a3c27e8cdb0086558467344fd8ba61c84a889363058e13f20d6c5d32e3e326c03181ac93f3174c8649767096e1c943908cdf18ce05f42b593f119b6174cbb384e513f1319e67182c719be370c66d86ad09ca339c3f685b716d61fcc5b04bc19a9a3524ad18d5496f735946ab8d1f1a1235742db91e88d071ab46e88c6918ce1a0c6ea86f70fda16dc5bd45a59b9e1692289c51319a127e62e986ad19ce2f3c48cc5d32aaa3dd4204820a857b517c8d9891883cf079c69c81e71b06079c66e939701321ab48ad81e719ba59ec4fc82bd05964e5c04c80352d165c0c6878d811ad22ef469242bd83ce33749cb8099057a356c15a885293f311c47084987813244521d9c6f321dd079e0f38cd31a7a1ab42388d370766) (ReplayFast.packedGroup 6 0x36248e2829b0fda1dfc6b482a116e930166c18bbd88e235d24b8c971177a1c7c04e8039282e4ffc5e5471d8e3e0274a2b86ad0bae110c7b182a50e392ef65de84089783148448e892111ee24242c084f71f5d2ef604e8039177a505c22c8725204e116c89085dd0a252ef601c8b7b177a33843929339292211642d784cd19be14845e04ab99572555a5e0c49100a6338c66d8ce70cd21ecc228847c977b027424880531eba42c439387251bc637846e98db70b7a19a43d984510a4a234423e8923099a4024aab4971821625c438f809d282e2f2c2fe9135172b52449ab96e12b262e2e08782bb228125c62048971013a014c6708725282e4ce4858949119c616bc3348ccf19b6337c67384d308a22d3a2d4d2bf18ee16a24b8c4090c5a027402986ad16f6124ca0b92a90e4e409c25887f30b5e144c4198ccf19c6339c66f84d30cd21dfc3d987ed12e23aba5bdc62d17952d3e3d98eae95733f447d74a938072116422d950d2dfd293e26c845888bb444422e49c39ab235ec61a8c312351253e6528ca11d2e46a474246b396923a3a341cd3d0ad711c469b44fda5de357a263c4711afd042e7e3810a82e74d1c43d8873125e05ca085c4c70216150434184fd0d5a341c6828c09180a342401685d32352345438b85fd226a4a3cb7093f509aa124c3e88f911a2213b468695a31a3113f62a086830056131c085894f09fa34cc04f8c15182236d48d48d3e89fb174c27e86b30ad61c5c2fe928f0fba5b822b5c17d0ba635846288c531386293c6bd84930bce55542b587db20f5293e6c6828d02fa00ac3568f0509ca220443a805f027a14cc9b6945329a63f9c9ce8f91179e366a4e1c17d25351ace35686b313861c5c2fe9135251e5b849fa84db09aa124c2b387d11f220d342768a4f1ad6359cad18d72949f055419c85750a2e2ae24e1c02b1ade438c439887710fe223478e800b01791ace3168d611eee355c38b9135251e055419c96e127ea136c26a84930ace35741a684ed0666356227ec5d309220a6c944887b10e624bc43f88ed02e6308c61384fd02fa4a6c6ae91ad1a3e49ec8e784d52e8905ce43f849112b205cc91887eb1c225b0227ec6810ba612446ab91c51aca326c82c84fd1aba124c6ac92e909ca3c043598392929f1ab469884650ba61c5c2fe91352e3e12bcb7084d509261f442768f911781131e08585410d061c94ad484c71a091d7e05893ac8aeb0a5c871887b10ee22c44468224898f1c94ad48d31098e45d469f44c78e4a4fd4ad48d3b09220a6c8d68d1b251221ec439892310fe131c8e782bd116a120469b80212ac5131e476887f1a7612440298d352b6a47146a185d120b2124c69b804324921394a7a8f01072615d48e686b30bd22e2c9f88456844b089491d94cc844b089464640bd82aa0ce464685110179042e2a086830216131c6a78d13005a34f46268c491abe174c165828d2352364c3af8d6d28c6571c6c5813d25fa34a23afc02d189a31248d48d930596438c439887f0cea500c7808d8b1af22ef49d5973c898f042c2a08683098e341cb718d08898f1504341810b098e09ac3af894f1a66027c37a847104aa01644e18d3713761a742498f2908ae1554258494f84d6174c4a7817d0fba518cae39555027a11fc28f8a4f04aa0a341578a92949f308c6138d5d1a3e067c8358936929f3304238894f25be438c43d88bd149e0b2c37a9636949f124ca018f29095e14cc38d8b7a929f4b7c6ac8d6705961bd412a8f3521c51d7e6a28d3105961bd42e9875f28c6571c6a6813d25b234723afc5d31a8e3ccc20b841d1aaa1f4438d96f0898f00ac24884651692358416586f504aa0a3492782fb032222eca89916a88cb35146a88c1d183246a2085c10b08ca319c6824465821611946338d3c88cb042c52785410d06319c3d1871f0d5a34d419c84c72552124c9fa8fbb2702375469d85131a861fcc3f684650de61dfc0138b950ebe2fda263cd35052e1ab469b8611054a461c9bd919b169d042e527810b1a26150434184c7169238da263d74308e23432085ca4f0a821a0c2638d3d013a322c9be84390ba602740be953f1fda042c1ac8d931af20a6c4a7905b2645253e439887f0542253a645cd931ada4714a488d96898f293c2a08683191638ec17781c70d5a305c69f95c5026604f429984711a6e0e6c94d92a9098e5a3271dcd3f2b6a5712645c09d0ba65d0c71d817d08723fb4a9f810b06b2322c70d4e3b9c3657140aa8e2b88e2359a646c02d297d322eae2905b0279319e2e98f5e949f34c4ba18a1b9cf235224a7c09d0ba605f421c8fed041654fc0858191070e550c03b48f1a3da354245cc09b2585227e0f3840901ce00ca38ad5111ac911e607d84ee825b07240c981351426227c50c40e7839200d47e38107129e58540b793af051204b438a80ef09aa00d422d85e91f8e46e423c84910c5a4ecc3d0834d11720b2c4788d6f1ad61bc40cd85b9185e342c9dc90e901fe3f8c2e880e691e323c42398d149173293c6ab412d806a253c7e3871501de13548dc89d9275e05bcb0a81c9020e4ecc3d08d451a8e0b2c1448491083604b471f8e3d0de255b2096c28902de07240a588b9143a09d484d812c929f07247e38107129e1c54077803508b617cc8dc84790c5a135426680352766286c6a38c2b1a4230bc68590d320be)))) (q (q (ReplayFast.packedGroup 6 0x3ec8d04ad1adc6362a52ac6ad13724aa424993811a96353423295df1e52341c262803908f126e650d91b12dc621cc5878d789367129c242491b8216045c00581ed0d5a356c27e849327024aa46ae891b0926577c68480391e5203ecae5491b9abe26cc6a248c98072116425f84788d9311c46af42638e3642da0f6c40919aa1b2466b826327fe44d438b801b007207b42a6c49308d611a430e914d146a0df61ab826683db1024131913527fe00e408787170d5a4bec66f93f10a4216c40f6880319b6339c27286f72ba107b689a93ff007209ccb6e84cd003a1c5c2fe82cb0bae25c485b96e112361ebc3e587d3266a3c743a48881201a153409988c92e32190c13a81ed16f2141452a42638596098c249897119be338c6738669051e1bc41be426399be336c290845104c6338a4b8c5d720b120261478bf28d933354204826b0d5a337c66b8ce10a4216c416582550dea202467189710bae339c3f6847119b64aa428984e30d9125c666f86ad16522c3438d93d519ce1fb459748098dea09542488053051e17bc362d237002f002400b400b822e042c2e684950016326c94784af101225c44dc811b805a1bac2488ab9059646c443d8873125e21fc78e8f05007a270c235860f0c9e1b1422d847b0cd200e46cd811b1a292ae60168d612db635924dcc5cd092a4a3c2324971901212542e6928f193633542488cd719c6339c334828f223a247443f88f9112648c44ac851f1d7d20262e68495251e0804204400b822e042c40489711372002c55c411b8b7a4b5a005c4950b9a1ab456896e32362312c62788730cea3ca48b7887f1df2325c28f853924723c74782831b1a5200f40058d790236115c1c684af27025cac23583ab2dba10a2568c02d092a071c6138f290a3e14e491c8d1f0636593c43c890908ae4cdc266946b1ac92ae64dc84950d5a286c60d8c1f25524cdc2738f2922de355428f972b0b7a4b5c68349b988ca26e4b7191b11b263134624803e9373357c4d9cb491ac111966a284651aa200a46ee497184d625c466a84950b9a335c67082cb04aa4cdc2578ce70b7a1dfc5958b0d27ae3d34850970f2c8925c666a8cd719c622b46704809821610246a5847d9ab65b8c6c142019a96069e0168d5b1b0a30f461c91a8822f25c417781c7013a042c08b8039034e0804392941727fe116c858949108b217a4266847d0d5f35ec6bf8ab91aed11f639293390b5e02748589417007211649f8954f2922114401c8459099a116c2f493ff00a61ab440489b3005a1abc23e89b909ca1fb43cf8bd48d5f1144266849100a61bbc6298d8d09ca20743578d6f120649dc18d911e9373114401c845908b64ffc356847d09ca1fb45ea8bd322ae5b24ad6831b15a111f6266849100a6363462386690f664d7423e8d6b24ee522a4d9cd4d169e3542404c04308a212440298d9b1aaa3644334829b0a421394a0488f3123a23bc48893f28403069c04e86ad0e3a080438f941707662024b6c89b31af21c7c3568d7f1a9235dc3bf86f30fda20745fb8d67057626e24d9c71f08e2353c228849100a6365c6278d8b0b7a148427287ed103a16046b68911057623cc73d866719660c6a404c71f054a2e221d9c60509be41ba100c71d007202741008bc12db21fcc5fd83b31a9e3b2c76486ef13650ece1d9880897f700e43f986eb17f6353c4d9c02d136520264048ea697f75b6401c86ad08b2116c26f91211ed2177440187df0a26131c6bd8d770efe1ecc3f68bfa9783027402986ad0bae1c9c5c49417051235e46bd8d491aee19a42f786ed27de16c448e89672411219e433915910d1080638e80390d5a11845e094912db211c46cb845908b64ce426f93f11ed2200c3ef81d3040232345e94bc188a21c7401c80530e4e116426684711b2e16f45bacd931b162d3e3348b4e93673b2c6508ec890132d2476641a7807202744d98725282e4ffc858949108b2553c9f886ad1aea36046c28d8908a213943f686ef258a2f5469281a7101126ce04e871d16ea26ca5c4c09d0bae110c7b19260936700e460287f389261164873845a8e3b02748134117813a1fcc38e8725282e42c4a489339096612045c589b30b5e124408b8d151782346208bc15709a62e2429095e105360a5c6cd8d6f07d6045c6954b899b1a364414d86ef285d26ce0298d071a9a35446a48d5502ae1484b5194f512051c7617781c70fe602745c4871f282e286c38e9457013a1c7ca0b8c1d189e344c6c58c771dee0a5c6948d6d1366461a38ecb89013a1c7ca2b94170d5a1c742388d7f1aee461cad5860526f618e25c4c09d2922409c5c48c0918313286334829b2ca5302624886ad08e2302424992a90962138c2d78ca1194a34545e0cd1105361fb45e09568994b055c26995c51b1a14843f69471223d328668c96b91b3530266bf86f318112e266a78d551aa2341c6a685bd0efe1bcc3d981570fda5a8c5c488349833365c60c8c8d8dde364a645ca0727ae282263bcd132bc2362a60ece451d89306660c8d96981335ec6048d0c9833364c6898c098cd20a6c8fc47f3813a1fcc39294172162524425984811716343c6ba8d851b02362422892c5238a34941f58d6897171c9489a913d171632fa3f9c09d0fe62dd638f941718091fce04e86ad180a505c9548727204e1fcc28988331a96360c6878d851b02) (ReplayFast.packedGroup 6 0x4cc14480c308b603bc2f48601099a138425f8c952d8a19a424880530aa249ac22886ae8187200c04c8f57026600d4b81968b00da072402b81e70a824e5c356915b156e030c27e4ab7930e200a51ac6ad176d270e26988b28aa335ac3dd868b124224242a985510b7a1494739491b8cea0ac4787914291c359ec40148b3ad121eecb9f40c38186224e7158d6c8187014cb4487bb123a248448480c30a4a4362433c4711a51030ea7a80c30aa1109e16586690de2256434493b505fa109c7c183fa9007072403680c08fcf1c5c2ff867522e115be33a916f1e3215ba3a0c66928951cde24a8c688e5f5ca451a472d851e52da38cc1c9171d1ace01d87e687471cdc1d14161852e0582318c02d2db51886247933082bf58fc0af4619ab361c6230ac6fb11651756243921286eb10741ba425d8e8209722d4c49726a515be155947281270c5c049450185de371a265c48316a5110e3828ab686ff58ac1bf40cb8e6a032a21cc7052a3110be24b924485af0d5416b440d8a76132a201c77721e10ee643183b882c300ac0b0437582b238a212ec73706e905de24888928183002c35685a9281603040bb825d0c421ab4a058e0508063f1c2068d8b1af2364cab28d82881b0b2c248805308e21bd46bb8d751af6270c2908ccb1b7e002431890c088071ab4a058e0509f909760bb940b0d5a18842e6940b00761ab430c85c9092a502c01d916f25ba0974201907708b217a42fc8ccb19924442201c471186230d46ba96951af60a5401f805c84bb502c27e4177a8161ab40bb862104b90edeaef8d7684bb1ab4a058e0504ba0c16356940b1c0a41dc2f48ccb0416364a12ecd5f041711c40f84177a8161ab40bb8541093618840f886c903ef010c78e84711102344cb658d9283e344944e14177892a17340bb8063095d05de24a916f0b9a502c01d86ad20ee11642fc831102064aa460241038a5a5a1a080ce1b1b25030600582ef038e0302075d31113fd032e39687330e5e137c98540c5a82a3ce47df40c389a63432060c0c3281600ec356829f018a41dc38e83e51c0a110c06085af08b217a435284cd00a6032a062c0c300761c7422c803b04221ab4a058e052bc60a7c3528541013a014c266810f04e65b7455984c3004e41dc2f483e5088603142d780cb8d5e11442388b751b2d03160658a75235603ac02740c38c2a502c01d86ad053e084483b860b07ca1c7470295e302ee3012060c2110076578ca05829f20ee0f9404e80c50a02040c08080c1087210bc06181f701ca40bc054825d060a3df42018bea818304041089559009e0edc060820b260a5aec2068bea818b02740658a752356040402780c482ef1a9404e85d309ba05dc0f88f450ade14041b284390ba91ac60218d0c847f3e4440187a50ad108ee11d9161047d1856108829f281600ec356907707ca1c7470295e308b21ac40758daf0c2a098481746b194ea174c60244438bae110c393886729a91756982820a8adf05dc14f928724f215bc2ea91ef2da916a6005940b0d5a042c2e685a9281600ec3568cdb0c334aa422c90772e3e17e403196ea8b53502caba449ba81600ec954845920ee139c30584e0878706a429c85a8821738145e5400fa2e6126ca86930b20c24442005c47d12361acc005810b1a6234e400787170bfa4ffc89a8039099a45d433a8b0f197e3c4c29085b111c61ebc14482af1e5e38ca007c10b00161acc48d847d1a721ac4249800f013e505c25887210bb1003e3588d310a26186469d95df1a7e148424884930e4a12bc2d782ef038e1ddc029866905364a241e1887310fe56c49048d1b001e01c403981910592238401c845b08b2133493b8dcf264d238671988e109064dca358c6b11a612c3e5878e828d6334ec69f85b10a420a6caf086690922014c69b8d05008613948db94f5007223bc488891d08b60e4c2c085e90d612ed6481911e92371acc005847d123634c469e96e31a661ab42b58b898a262de633a9187054a5bb2556d21d2e79246e698891b1a791ace359849500162ab4085800b0d6611f46988c9b1a7200b469f96db1a852d3e93b8d56955b45d470746b388fa1254005810b0d5a34c469c8aad013e1acc34192a92eba12c2359c4950d5a15343598ad1a82e5d6c2584aad892a1ab4556871f0a9a2b44954975d2e3d2b4617781c7092a3274a149186955b00b448d8e972db607b474c491b969234fa359c6b31d1915362388d3c88fb002c66941ed8e4e36ca08bcf971e25002e08b810b0922014c00581ed08fa246c5688b0f0a9a14842d895df236221cc43c887f2b62224c4848f1d2462003c0c892090cce225489a8717099a465c65f48959a2a34ac6298c511969153658781a727fe44d438b801b00721534146802d0d5a35d46878f05110221d444a90e300be46646b48aad014d2c3e8d888731882311443f803f1e3a3c146c6803d1aee44d438b8675092611a465f84bf17692b466a68d4b2bbe11949ff8ab98072341a52ac5fd1e25246e23e810b022e002c0f686ad1a8a35746ad891b092625c46b2881d1aae2ae42fe93ff0e2e5ca4781801b08d2519c51a491b92364ffc01c86ad1ab23424af08ef725be2ab468f491b8a42014c6ac8d6129ea4aea464d72918c232fa23ec10b022e002c0f686ad123626e4249938125522954568847d2bbe5b8c4648d12961b)) (q (ReplayFast.packedGroup 6 0x3442166c02d08aa4fd416644559af6474469542cd805a19a4944887310fe0b340cd96fd2236149c691434d83363b7c90f8d02859b35dc8e88d26854b0c641668675054a1c7c3d195ab0fae0d34b9e8c4f0a663a8a1a6c2cd0f46500cb488319001e2c3c2488d791b2e362c6b680430336476c48a42cd8182003c5878319022a0b3402b806d189a31246c9928905363f1c6898107029203fc2ba80410d6a35b46948171142d0b36016806d059a14cc1a694771ff602a40b58f5b2c16135ca2c8fff007246721a6c02d059a344c6bc8d9301fe4a24439887f057a15d46b6431d81fe15d2166cd2923a235e208ac3191a9e45d435683191a9e1c94587800f018201b408a8d51059a124c9fa8dd51726563c6a68d55020e2764af242cd9a9e1c947e38d071a92010c6d093f51a9904566a78fc7022a306c68e8d072cde00ac051932f1a9904566a48d1d1a0e02de01591d080830524248887310fe4e1443c88a910ee223477c802d0326028c92e913100ea077408a95d5016e010429482cd06de21aa18cc3190c5a2c3c00782ef01821ab40e3834d09264aa4478831d0072116422d84d903aa144c277836722a9075601c845b0eee48e40ea431d8e3e124c257862d25520bbc0e38057069e560c00d846b08aa115c302943d22aa3cec1aa878d0c8e063c0c482bb174e0c7464948f186321c7c1a6862d0d5a4fd45c443b789261ddc22b92630aaa5cf21a6c34d001e2c3c18c871f05de071c33a91872b5638643d7802d08e230dc6ba880302a216fc6638d76869b3f1c0078319069a0bbc0e38675230e11c461b8d0d1aea200c1db478f801e2c3c2388d0d1a4658b46ba434d81820c64083871f0c5a003c58786ad054a461c5bc94032d221e8cad58605069a38643c784710c7235fa3c7cd111ad60a5c4ed44498efe2bea18cc78f0c5a003c58786ad007211242498fc72552116422d876709b23da489085dd0bbe4b8c277973d0b16166cbb384af0e4e0c64b6c88f10fbe170c5a644558c5a1154b6e96571dc62cca50cc98b14fa12b4543478f85de071c316800f161e015c060806d0d5a112424992a9020e4e045c68a190f1e294cac1834f003611ac51e84af04fe0e6c0c48a451446172c37988f084ff0a1436d827e948b01b40c481bf1446284c3768a44947b1ab439388f10b861dfc51e434f88b20d3c22d4a538c5a1ab4249938125520bbc0e38dd516ea23c400d85c30de61dfc2358a3d17322a1a51ec833131612b453e48f19b362d246aa478f8c5a124c9c0810725520bbc0e380572b0e23c450b818f030e37545ba85330036418423586251dc60d5451e878f0c9a294a478d4cb11e12866083862d00ae0a84ac386b5031e25cc1878313142a192c51146b585421ab424993810eee4aa417781c71baa2dd400e801b08d61ad45c381868d6b0bbc0e386ad253625cc5c98313060628a451186b514312e364ec8b490af92e1e2999061090a189413d836706c204c40e290c906264fd25bac4930eee116407d90b92481112600784711af62d246a442b78e7e18248ae82b717b25224afd856106b20d943b987751956112431f4b53a81600ec2498e0508b21ddc85c4b0f8182003c02b806d0016502c69e8c17161e0bbc0e386ad08e234dc702950d2b9241da587c6ad001e015c036800b16a6150423e8b0e96a7030469c80c1182e003c02b806d0016502c01d82ef038e1ab45a9849327d638125a9c00f00ae01b40058b0f81822bc6a058682956f466c1a6876b16b52ab6883907693674aac970836b06b20432498d05f16e523862a0818f0a321f945118a270dde508a10ec14d01fe12440298669043a49ac67385cb19bd0936b7c8d72801f0934a05800e865f0adc8ea400f849a0ad41978bff07b61ab414f821111c238148ec800f0a72205a470c24d056a2f2a126c32f049a23840368e6f0016124401c83db08b611649ff84cd09b2338c3348bff21d218042df905f287e337c4988cdb2e7a5c6c84b93a719a124c6228805324852386197824d00da39bc0058e6f19c22ffc1ed86ad0c0e338c33a918716f2200c238851319b5200e24a966c8c0f33845ff80390b7e1244356866908e2336c24992a908b24e0407d84cd09b2137c82f8b730bef33442a8c13b03265764a58440b9746220492e432f8d5a0cbc2058541056a502c5e5847da816126c702440b80da0ad4204432f849a5b7c66a8ccf065e45d4670871f0182334c0a684d30b7e2ffc1ed8675230e56ac3d78553120e2234238908b19b62ab4668432f8182334c667814d01fe134c66a802f020e1504248805319c619a410e8ce70e4e0cbc64d8cdf24d6447c00a9204865f338c66a8b8d19c229b42f796dd22422a0a10ec14d0cd21bbc3d9922f1216241c491888d2ad21a1410e80ba849b01b4b6f840884731fb468c40c9a28a447a060c1c900da154406040c3806e19d415593551eda08445c3840b126217dc2ff860707ca0bb4a63823906ce0da41aa824d28425d8caa980ab01920cbc57889b32619030623e80c3039201b47a980c088fb030c0e4806d08fa1abe04c91668aa3015c06040c3818601b40e4880300ae079c2a093970132238401a97030d5e116c077860109c212fc64a85508d5f1504356915b0aa335ec6958d8d1dee3452061c06d0392200c02b81e70a824e5c04c88e1006a5a2c7ab8f492e06) (q (ReplayFast.packedGroup 6 0x1a960188c2308b603bc92a8b4e82d705ac345c00f0d1505ae0078cd702d6003c356806d0d4a030e33a82ab018608448e0849526d615ba3ebc4951e311e3e43c88a910e623dc0a885bf03364efcb5546a580724ffc0078c2309221ab46a28d5f005a49cc439887f1df229a42388d1f0c6f0d246ac416b801e18dc3454113a8ee3fec71180a902d60e8426b81128d173f1c6ad4637801e335c00786371ac219a4b7a8d1e8c6f18dc0078d61281619a46af86ed211e3f546ab4637801e18dc01c845b08b2133426c96ab0d1650fc6b08c230cd25bd46478e5b21d22d24732468b9d76398c33496f48c6f16fc0078151184600e422d84590bd21d9c26684d92d5618dc24a853912a64ab465e97651aad18de2f48c231d3a3aec65b8b492eca2d3c75c4635806a4ffc7a5849308b24aa49c084d901f6034427743e59aae32e43dd8159067237e4345433f892a4f7a189c01b069d0c260368541113d0986a05913f129d08ae2499417067e29ba08ac7212b1503ae39086570bb212c424993f101d616e42e185bf1da102be0a48fc5033621e4454921e801f02bc115811505de071c00786ad0d4a2d4c70d422b822a502c0078c4f015e18d46c940af801e150405740cd9932084401d82ef038e531c98d90f304c217e401080cd22221b9a007c115227e18dc238862d00760bbc0e386ad001e314c6bd834908fa4764189400f822a41dc2f4863708e20bbc0e3800f161e1ab433480af2dea05442df97650456348c6908c0f23b211f2115c115007611642668b0f001e02bcb5585bf20ee17a40a897650dda18b414f83e50bf211c417781c701821ab41a48d77186e359ca1f92ab294e0c44083822b06122f4a34ac5e92ec918de08a803b05de071c0078b0f0d5a44fca059077189e360c6c985e902a216fc33497652dea35b469492ab294e0d2468982c91af245b495746358e3e2f6230cc4e71559179e2ba8d6a85a30a841cd92ad02d2120c9238285003e0b42079c171116a03cc283c0b10f4103ce079937684ff124c9c0834904fe4a42261c4c3003a007c64f44c388b611642f9860104e61384261953a86270bbc0e38493255211643bb938108b603ec25f876720be13bcb9e858b102e5d9c189971e8693124c95484590eee4e0422d80fb097e1d9c49842d1854202a495694fd073e05a41cd84830a760b4409493e9050a0dac92842cf854224fa05fc4931dda115a057c1152816003c34082ef038e2c3c060806d0d5a0af405f8d831af202bc0218d8b1b424c0215ed40b1c0a2d4c954943f09ce30fc55640bf822a502c05f82339f8e301205fc2bd177a030408a821100760984066829f0d5a502c138868105de071c587806d21ea02bc79e95e3059e0c541a4907708b229d411980be86930454108829f069221b42f342cf8a0e184468680ff0c6a262a15ec1150076003c58790f70bd208aca638fc72b0235a414e84548457045401d90f70c160a7c81786ad2816084434082ef038e2c3c060806d057a03d407d95e3045602bc027878f06aa0b3ca538348857b041ca05829f007643dc1f286ad04e20af453a84ad1671179e0078b0f2b0e115414e8e2a88ab017418ccef527dd0af628386111a1a03fc4bb86371315045608a8319001e2c3c0608491057a11542df815105de071c2f391751aa2314c016927310e621fc77c8a691a560cd401c845b08b217cc26691112d5650fc6c64335805a49cc43c8909115216fc0a88d150afa134cb0783fd03ca154c6b78335082e1ebc15095f88bcf0bbc0e38d4f189e364c01686750e3e461cad588030f5e331c6c544559b0645d46c2434da30e1a54ad542bd801e2c3c33486192dea16fc2f3872505de071c35a9289053618c44398879212e242415e803908b21334ac495e90a3e0d34956824d2e3e35aa1a6c7d71a4d0af60078b0f251221e44548877111a19a443990970c6200b4b7a85bf02a21c9402b80c1069a0af468880ff2c1e4b5c83481df08aa35aa15ec1070b7e1a0464d85391a3203fc83481df057a23821a6c34d0faf326c69746b5983e1ad4683803908b611642f984cd22225aaca1f8d4c8d6b054495784d32bbe21e46a68909193648bc6aa4619801e2c3c08a8d4b251221cc43f8c3b187e179c33486190072116c22c85f30c021364888905f287e36040cd96fd2236147cb9e8d748c3304542f3800f161e352c9448879115221dc446887b11620a6c39280c12b06343c08380ff044a35a41508a510dde362464d97211b01179e0078669022a0c645878d4f1b064a2431888731b2e425c3938db31b1514a6393958a88ab028428f9724857b0284b9242a591525c0211cc879115254ba08ac115054a0af43928493095e16bc3bb86192a224fd43568b93001e2c3c17780c1038e3f1c2f38485020e199c22a852904724a246cd8d150afa1fb40a490e32d1e28a211ccb0f0336003c248887310f221fc47b88a923a601d401e82c908d24ddc27195870b0e487c11c45299b1a34446c8829b01fe471437795f11ad51156587800f09220d346c68d9b1a2a0cc4695434da51221cc43c88a908aa5bf4b5a834c88ab349c68880ff2a5d0af68ba8fc705790b3677d9288857b003c587872527ea0304166831d057a4a2218ecd7b1a2a15f46c680430292478215ec87310f221fc45482bd1a1a5c046bb42bd80860af48e98d6b063a) (ReplayFast.packedGroup 6 0x1d2427040e7807e0104356806d01ce046c019820b1809046e01f80410236039c0d386ad0a82082c08085bf01fe111c269803f008222fc7a585e9032e11c48bd420b806a3d2c758847d08b207de3a39120834f003c06086ad00da344c603847102e63432073c0c1007e041c08d8041006a1ab4036862d2816116c07380ef0bd21d9c27084cd097e069c6c28d4b1a1e1bc4239802f01fe35a40fb8d7511125aba0fbc493236a119cb89864f17a5069e01f804101de00d422d876700da502c07384e1098212fc26685e90c5a046c2df81a701fe05340fb81971af6010c78291df110636344548c9b2a42366a0cbc5bf01fe111c0a682cb092219a4378847322f6010c782936511022214441876f201a222ca09892f1152154c05d828f0e82077c0f28613032e0fe20fbc2cb09221ab424991b508ce5cf423497130c1e193c333803d1e3a22044428883201a24bc45485530e821b2c0f295210f5e1fac20b88611b35069e2df803f0922345433484730aa2536c685411b801e308c02080c10d5a01b46b08d090236357c97781738d223ac208dc0ff0cd200d4007849100da502c22d80e71a8a03bc2f48d5b099a16fc1f28551119501060b9806d034e10242a080410182003c08d84951c1e1ab404f810719c2333c5e580ff08fa09ac66a825512ed069e0d3806d00820304007811b092a383c0fb82019a1a11c468941f7820e027c24a80ff029225cca018f290a7206220b9c1a700da0104060800f023612547078172834f01b402080c1001e046c35684951c1e4aa404f80d10961046e020800f01821ab403680fb034e2f2c03680fb013e046a0f8c0ff284d069e03686ad0182003c02080fb013e046c0b983a32ea2220443a91b1227e286a0b9c00f09f9046e24992a90eee505c258939f0e3617641db86050bea1a3c869973c81f71c5c70791350bfa027c24996e11b6a12dcb6e85d9109e091a020c041001e0304036809f01f6046c2048173034e07dc0f841a78d5a432423e820082e7502c23290c9034d046e07d80c1020e003c036809f00821ab42df811b19c6333c37880ff09a626244ad89850b960874394940b19a9046e24a800f0d5a046c0fb8ad103e1046e24a800f2816326c232811b096503ee007806d0182027c02086ad01f610241828465040200b40b9822b063903ee0608107001e01b404f849100a603ec6718ccf19be19a407f814d09a6256c93540fb80da03ecb608d8c81d743246ad404180da082c20480eb001e308c06086ad013e357c0208471057a07c2105c0eb0586150400780c10d5a01b466b809f1abe010424d820a8587003c0b5ccd71a12577c6ae40eb801e0304036809f2816010600780c119ae35846108c251a8a041c6849289053603fc0a4804112f225cc68f82c707d20f8c1ee83d302e226344bd897f12fa356c3d9833707ea2392037d5b705da0d8c1a98108807f05ac01f806f05861ab431b83bf01d608ca31bc3b327f200c400786ad00da17dc96e86070c5f125485086750c46325c40194e68c0f313c2388c368bef125485080311e96116495486090bea4cdc188826b2db2018c3178c4a81d74fe435683bf0b7e0e8c7de80eb09ca359a1dfc49325521ddc9cf86348747362c184c4711aed0b0eb94803e80df05ac037803e81f705442df819b2ea25aac0758883115213d2075c491033625b4ba840d18b164a52037c00f0d5a01b4061803927fe003c06086ad00da027c03780d108e23524b718cda81a326e4670406f80724ffc24984592552505c9c0877708b6136407d806301a2453201fc03f02d60b2c03680eb02fe502c16183091b0a35bc2df841b02a601bcb988d2a861301b4a0582c302fe0b2c24886ad0de20c246b4841b16de0a4c9dc8d750322064c70292751a490c2645f940b02fe00c43568c2b1ada11c46b38f4b08b24aa46cf8e0481d700fc02b816b061203ac6c2816b007e03ac02b83090062352c456845b0bd211ccb4d8d6881d716fc075803105961ab462883a31b2611c46bd83492d3634ac9c18d6e8747314c628803108b617cc07791112d3650fc6b78fbd1b1903ae45f8669092203acb4d8d47115a35b2075c03108b603bc30085f3099a13642a8969b185630bc690874b02ce0e8a01fc16b00da00fc20480eb077e41da075c06d007e102400780eb077f17a46658fc71b0903ae83c8200807f03aca058541001e030401f80ab8072423c15394c726363264a938fdb04de17e488385ab222202ac373403f859600fc6718d931ade054437a841b216900fe45f8cd9185230b414a803f276d04a605481690736491c4d1836b06ca04a2075c0eb077e338c6a896e31b250efe007806d0182027c07583bf0cd217dc3038ccb08ca5bd42f78d288c0f2ff430345f7807203043568169255a0cb428f834927ca26e466d43bf84d6140416389bb153622fc1df40eb80da003c060809f0b7e150401c849108b611642f484cd0c6e03ac2fb8ce31aa234ac146970c8bef12443348ccb0bed03ae956853901d6553a31bc06d013e1404163863719b2332c6b74637883622fc7de89c91b1a326c225416b82d618dc01893ff001e308c3568c271abe18d400792ee8c6f1a2c0b585bf001e12446b086690c6e347c09d81932076240cb2846378cd2003c61385bf0062308c06086ad00da4e840b389e305121a946af84710c6d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x134c07f8fc51442349c43c85cb121248bc69741ef9f8e033411581ef254e356c02b806d013e071c24b815d1ab2309ca0b9117049312c438785d883df07bc6ad81370b7e14946a284092da507be01c8249038e07bc22d8459206e05dc21241ef83de10966a595a51ae9092609b8039038e16fc0ae8525084a116c22c9037099a05dc1249588884b07bc6a4845908130a6ca3c422b819a03d468f92a71a4a1c4c01c81c7092e116c22c84af099a1d9c26c96ab02ee349c11591210cee1634720422b9a4e070e2f9927082ef1d9c24b8713095e071c10e8777224241442ee86df0a26164c23340cd81ea071c00580cd02ee0c140e182610812070c18e84950016119409b81931aa60a6c1a485c31baa36720e1c00b0b7202bc5608e2c82ef3f1c066c057001609840668107060a06246c3800b2a2a16fc0e180c1144205dc19b8e2d10f20c7426989090b961092066c00b0922361c02b800b0456316c0664491801605dc43c89091b0e16fc23284738ffe52c2232c00b1a5910969178e7687f316fc06041999c9e11c472340f5833203d4212847308ca02bc1fc44738432030c232d2a71a11109e29996c6884b002c0e381c31a2e361c05784099b1e0b3624a8c5b00764faa0e1c2190016030c68b40f58332071c07a81c3084a02bc24b8d0f1a0e0b3429984bd090a344ca9b866708123462166cd070d620b32212c1c307f1102637c925887f35b1c8e185331b010fd668785c51a21070e02b81c3238605aa0e1c33703850d4e6838d131a2217bcb3b965b0f66346219bc48f2bbe1e3c9448d06838751042df96c72386147cb0b8d6a81eb071c0cc800b1ac6002c182806d01ea0cdc0e142c38016345a0e1c00b2a1e3a940e185b903360d220e1c3070a66002c161827f0e4e12542e2916f020615a40e1845686933e2402e433781e60c1e0058d868587002ca878ea500ba21e4454811b27ea09fcb908d1684ff39342f38eac8237392475585751d8103d60058305020e16fc0a8817710f2169c454890903be064408d82c3063a09fc24a87d70a720e6c8b79373026203d4274427f87360a8413f42c382a2150402b8ea5031e25cc5108a17095212b418782c31446285400e864b1fea3b6208dc00b0a8205dc43c89090b4e0c1c08d431d8016363a183c39b0542130a182c0ff1a2d046e0a885bf0236133426984570d2a390a165c4df0be604a20ccc19905960c1402b806d013e308c78b825d09f90c16165819900da308c0898d5b00ae01b404f8f17092e16fc0a88d451abe0a6c2f7965b0f6642046b242cb833209860058d628333066495382608587054422c84af099a5aac91795e90499097606584972da609743bb84d91c9509860e389b3006e502c1158349046508ae00585bf02a235c414e9765276e17a443c8fbf1212435a0ccc19904560b0c0e382610465044e01c8112858708ac0cc81c70e26098401c8541092e3bf4257845908b6133426f84d922425aac39c86770bba479412786e31b16176442383071671098601c84972da61ddc22d84df09b24794b4f851284570664115849700723f1c0e3845b08b2180426c8c3f2e36414a115c1510b7e1c4c01c81c708b6116483385e9099a5d94b55822b121a21f494486b4845700e422c84cd08b648bc2a9824d0f5e49dc3b987751772317a10ec1c703dd0666005806d0072071c0cc821d0226361a10ec0390016116422d84cd22425aac2ef87d71b1d06660058fc702ee21e44848d870b7e0544036803908b21334b5582d1023505de9448d52823748bcaf48d73193635aa061c1510b7e03fc7e284d307fa21e4454890903ca077caf5922f0aa60dbc4eb8199084903060c992b1114e54ba03bcf2d276d00fe83480a1001f15042df818f03be0f4ca23400b807e01b403b81e700ae002c89f803f00da01dc0f380570016003c0608d331a7e503c6654077818200fc03b817701861504356811b23721a0a03bc077018200fc06185410d5a11f45784077818200fc69f800f1a660b2c60981770186150424880531a620a3c01a821d1a6e11442388d3d08b603bc2f485f3021e3c1c91b8311123a147c290887f11f234ec03b8959092a47ea10ec0351e96124c1a785e908ce3c1c307891d11f21d020bbc06d0d5a003c01f800b2d3200fc06080c302ee334c6088c151a7e542468241778182003c01f8dbd018601b40058e3100561504356847d0f820982061c0c302ee4af4060803f182e1ab431a97290d0505de061821d007e030416584911826305c69f86f12d3634d492f96890f76247443f88f90e82183c0bb8d1b268625120bbd69b0062059c054908723123c74888803d21d646ba061c03f00da002c00786ad0186030401f821d00da002c1158d1b19a6149416586ad00b2051402e92fd10e621fc0bb8f05194e32a474a8e8f281650fc123c619255108ae060803f043a01b40058211006e423caa9803d19a61504248805300b23c74440888510ea3ec445e892f00ba016c0ad8e890012109c33490a6843b00fc00780c11a65082e09b81491c49069e29c8495212647da073c5cb0895010653584ad14d900fe01f80e7008200d49ff86ad00da069c0198d8302362ef20d3c041006a4ffc3568541034e046c0cb83a3092a3d2c01a806d25ba181ca14419789a6053407f9137000207c208dc03527fe3d2c75884590c0a) (ReplayFast.packedGroup 6 0x343c68692811a210be601f80af05de01b4083809f05f25b1c213852f037e340c2768193136214144ba42f985de01b404f8107092e1ddca0b840b0962018cbaa81bf1a06064c4ba8b4b0a2226ba069c5a7276d00fe057806d01fe130c2c382f9007e16fc0a684d3006a03bc13996dd2cee034c96e8f4b0ece3caa069c4a11e961d9c2708749098212fc64b949508ce3de442986d9007a16b40c883d701a500fe01f84c31b090be601f8587098603fc05782ef00da0cd40a682f8866b0bbc0368dd902920be6083809f0c0d00fe2c384c301fe02bc036803f006a28fc08381e325ba18642df814d09a6111c151967701de5b740628d73066a1c2c22d971f062234bc0b68a23143e140c512885b0cb6287417c8a14866b5b7419a8d730bca34ba30cc1e300da00d496e8c0508b617cc077876704e63caa0f1c03509423d2c3bb84590ece5b7427087491e55034e0ef81e302664e4c7f1403f8b0e128426180ff015e0bbc0368107013e3c5c069814d12e6062429c87d706262f2c0159351052a21dc43c803f12f10c4ea0b80630d9a119c189846a81a70bbc036809f1e2e03fc0698c048c0f25cc8e1818881a7041c2509417096216bc66e8149052a0d244b98979032206240c783d30a721f5ca5581310d9e1b3401080b101a616b22f3cf872631161e26180af020e161c180c0351e960c0422c458781fe0bbc036809f1e2e092460285bf0b0d092624b8249282d161e4c285518bb21c3c77e43018ece0c02261c497098640cc21380ff1b1a34ac2dc976089d3018c9fa44c3892e041c2619033015e109c03681bf006a03fc17785870aa20614274845d0326349a2c3c06d037e03fc0a58701276611722a8c491142513a64ba82ef030a018422e8dab1459130e24b9033015e0bbc036809f020e03fc21381bf12ea12460c9819b1a4d102ea0b86cd0a2510262e2852d20ca4e92151c41b29f1031621187b3297502be0578261081203147e380af05460314205969d00da06fc08393611aba11760cd83db0ba24f1c2258a3087b716e40cd8a36866b44847a542a3866a02be06280af1cd202bc1ed80c500da0ad473788b9020e0a8c0df87690016363c6a98d711a2e066c51740af87b602bc0f844099e8603121edd6df018a3f1c05783f5020e031403684970e2654dc25793f50b5e102c0df8a8508121ddc1ed804b1696115c212ca331e72143c51d4409950a0fd408392fb19be123c31091e1110622a448981e3081236c409a8da48817109c062440999be13946738587103e370a1fac0ff199d0cde3bf8a7c81971dfc64540c5818a032c6ad42cb9fa248ba062c3370196031214cc38d293903166b0800b1ac60a6406285bf092e0b2c1fa817f1aae1eec0a98d5d09fa5c8ca0f43f5984613f41a9c497006a3d2c3bb8459206e1d9c89092330e8a17740b384031dc22fe2165cc2300da525483380ef25d2176426682cb2d36355c0a995e9242e240c7598fa31cc50b2e077803508b617cc300870b059603dc90391be8533002c6b180c5053205fcb884299984600d40628a3f038612542df8c271abe0a647a5845922e61d9cb3b9415224248cc3ef8d650c3e1ecc3bf84670b162f8a14ccc23006a070c6af8d450bde4ba46ac91c30916347c92e8881053250d20e1c70b03850316062835287cb1e7435943539a12065c6ae40c58016358c1a983e526c2041cb3b85bf1aca03146af86f90efe28621f2c85306a728fc08380351846502c38594951936116c30085f301de4ba46b287df0bd23c8426687b30cce3564228848b081634246a28d1f01fe05341f2816d144d0cde0658335815e335a180c4e109825b1a11cc6790cee1172115d1dd2235032eb6f80cb015e338a065d6df015e3374057822b2cea02bc11583db01962ffc11c80392cee116c22c8ce70ece13648f28cd12b72240c43f965d0602336a15cd18117e903d601c80f4847308ac66780ff0b7e111c473421d8f761ecc12641c388b611643b381c2819702bc11580cb19be333c11c9302819702bc11583db19be08e4481934d19b2032c10e92fb19b613949bc4239833616fc24b88f70baa48d466d40cb84722f2c06580390e26125cb698777095e116c26c85d90bf2392c3e7843b2dde52d211cc1ef179508ae0058d87001616fc0f882b51cde026c01a80670572354c68b87851ae107c60058ce4818705240f840af818602bc6b040eb89ba495a057c0eb01863f1c066871327ea34540578d8c81d708ac07580c30202030c0668713092e12bc2d7823906034a9c0f742398afa03046c2422b81d6030c066821d1b0a05746bd40eb81d6030c0668d2b254e030c08080c3019a07bc115403f911a22a401f422b9b0a0cd46a841efada600e426c817708b503aea0580c3019a087407540f588b65bfc22c40eb819a03ac8e18d2a81d735ec24580431b0a35446c6802d22c503360058d988187033407a805700da07bc06181930456027c68480af060203ac6ae422b81ea03340f780c304564a9c2a084970e2612bc2d78239026e341c1fa9325251108ae3898337043a4a9c115433783260cdc015830123a235d219bcd0f02ba3432115c497026e12bc2d7822b047303fc11c8fc48457343c683833705360d4a061cd1f01861c4c68180af27ea349a061c10700ae062411b822b043234940618d028457349468185bf066e)) (q (ReplayFast.packedGroup 6 0x2bc177806d025a4ab41cd848327d204bc82182870252007c882412f88222cd41b382ec825b03dcace806d133603dc0b49459287503de01f800b1a2e01bc07b803f023f002c6c3960d1a5903de973803f0586041c07b806f007e02bc177800b00da03fc096811f082e027c09783dd12f206f42df84d3130a07942e588a710ea4abc6f280c51bcd06f676b82951bb5047e005803f00de03fc08380f7015e0bbc036809f12fe108c6c385bf130a172c6ce40f7a5ce002c01f806f038602bc177806d01ee03fc0de811f07c20f2c1ee8107013e26144c6897d12f21764425880d076a263a08fc0af05de01b404f80af007e01bc08381bd01ee03fc00583a712fe108c20c81d7021e047c4ba819b0639047e088811f250a25f44c7879908c64a8a0ecc9830a06262a0ebc0ff1302134c18341c38b7216fc76741bd801600fc03780af01ee04b407f82ef00da04be04f91d6825b54540a68dda81ef002c7248e511b52393414a80d280df01bc9cc806f030a00fc05782ef00da04bc09684950a5a17144fc90c5037a1f543e485a5097e03dc3488f4b09d243a2096c12f00de0614083800b007e0c149d880af05de01b40df810912ea284c0eb8a3103b20e0451581c30b8628dc2568a390dfa0bd4728812d1ce9076600585d107b6363a0ebc42303b228dc2e881c39ca604d473b412fa5ce01ba07bc52d0b8a12542d2840923263e7a037cfc700dd02b607e81db03ad01be01f80af001601bc20b80ad01ee087472840f7815a01bc20b803f015e0bbc005806d01fe03dc73a905725e23b6a07bc00b007e02b407f806f082e02bc177806d038502b6037803f015e0bbc5dd80ad177605c42999613092a17143eb89f9218a3fc42d287db079a12fc836812f0bbe097a056cabf00da101c7f3406f807e02bc177800b00da01bc72880ff015a39d40c98107013e25d486481be815b39446f28149177603dc2118edc80df00fc00580ad03c6345c057854105de01b4978800b007e02c407f80af0832108c177806d037e042404f806e8547002c05880ff1b72397c6ef406f874e0bbc0368975132201bc4d482f1134e0f8c1e983e9135626b447489b683c702b401f80af0016078c10ece2d1b52064c09b92cb10f222a484241e3815a00fc05782ef001601b407f81c3a5e202c408481dd114e229443a93511b723b7c6ef41098326066c73840b1829204d46dc40ad807e02bc005806d015a03fc0e184231776379c0a482ef013e05c417789732b8201bc0848995070e264a056c1710a66584c0368c871fce0e6c45a8025015a02c43d081c50822410c2bf9095275a56843b583ee838702bc177806d01fe027c0b8961300da25fcae081091fce22d42838ffe81ef05c4177809f132d036e0a985bf01fe134c151403f81ee078c24b803f015e0bbc03684c3238611cca6c842b1fc61f945f483350386279c56180611e9603bcb8f96c9105a036c53a86d50771070e24b94d908561f9401885730a8612b407784df09b208740e181d30eea163428092dd20a1070eb6c964906a2070a10ec7e51b36093410e829316ad150e3f28f1713de5b6446a821d0efe27b2280c58d0b261b64233421d9b3608746c444c381ee078c01f80af05de01b404f892d1fc6112c8e18761060111ceb3b844a88571c3c2e5863c866b170c2df8d88860306346d6899685331c2c22d92ed21d103de0f1803f015e10ac23981f701ee35ac6c68d7708360a4cb63851f1f8e36042df81530f763ff4180890b1102237c88d965d078a064414c8d2681ef00fc215847303ee078c0578fc701ee4a046b38fd71af503de0cd85b900da00e496e82331ad230fc22d86010be648fc07b8d2483ef5b4c7a5838303ee0cd2239c42b03c602bc177806d0a020b1c04f84731e2e35341358d8b04aa26ea239c2ef00da027c0cd89a7037e426c21389c9083633640698d68885700fc0f18497088e00fc05782ef00da027c2158449281608ca224cfc70491111e15482112026401c0b388168817064c96d43d785de3f0c1498cd886a74edc2d38d6a83c700fcb4d81e2866b3f1ca4a835283c700fc05782ef00da078c04f83d702a20cd44968447238634ac0c992b10816366a223c1510b7e0a54b3e805d2b3a21e448484731a5d0f5e67180af05de01b404f81e3085624b48e18cd119ce064c1eb442b815e0bbc036809f066b150419a440b914e56fa1ebc13b2b722414adf41e3807e02bc177806d013e3c5c0f1840b046602bc177806d013e092466e8d85092e12c42d796771a4a064c09b92cb10f20f5c6c4440b83c602bc177806d013e3c5c01f8169248e08cc24b96d30eee513c12443d79152405219ac4970aa212c2189c84308550c0680687bb123e5962055c54301550be637d872c84e753b44828dc083c73f1c01f41d7946e2bd40eb8a90807f0be401f8f4300da00d40f192dd1e9603bc3b382732dba3caa025d1f11a0d00fe01f830105f100fe17c803f00da109c0df8035092e01b402592dd01de4fc46058d111a1a2d2c2dc819b09ca2bda025c035092e012c7a5877708b254dc79c8d190b86301c6888d131696066c22442f9807e345417c803f015e0bbc0368335013e3c5c49683131a1e2f2cb3e8d1886270bbc036809f092e0c4c2589127046e06246818193090a163c4c843359e860be601f80af05de01b417c809f0492) (q (ReplayFast.packedGroup 6 0x41c01f8189030e1f7403681bf021225d404f871f290e565c39f94890902120c33986710186034c05b89490455030e17781c7255237541888424816f002c09480c31ce2393405b8ec6816300fc8de800100d6002c058819b060a06040d38e4907f238b20d3c00b000201ac058819b023d02c60588f988337002c0008305020e00fc035940300da06fc0848a128303002c6dc8da92c1a376a000c03f0cde1c1424b8001090a00d48de806f0301065e01a866f092e1214382852d03031164098c4c100e901be3378497090a1c142ac855f2ae6018494c4001807e01ac036806f031208dc0b98001266e39fc0cb8181013e04c4ab941978e0a19bc64b807483030bbc0e3866f092e1c14975968108ad05ce24b87050cde452c78b85fd1c1e4a3c65f830f263e213c5c5400180da01ac0df806f046e062401f84970cde041c2488a13090a03fc1fa851f1a1e000468840ad839a284c0568a8e82df0eb46b94131892e19bc242858b133104ae1c2875a8237125c382866f226a52849474113849e547c94b406f807e01b403780f7813e3bfa037c03f00de125c337855710ad01be8d3803e80d700fc0358caf00dd039e0058d7d2502363a037c03f00de03dc19f80e681ef00fca4f806a81cf002c68b8d8f032e361a035c06b0a72500401f40cda1924fd438f809e80d7002c037803f00d65ca4066831d1afa4a0411940cd80725ca424996d30eee4aa422d84d9273e3daa035c06f019a07c4005830500d6002ca8a80d30086478418e406b801601bc18280cd03e200fc03680e725524e7c03540e788fa00fc005806d205a44d407d85d9099a1c8c08d96ab04fd01ae249877725520d3c00d846b00d6120c29d921d16e6115c1b396dd0c4901ae24992a9069e006c2358fbb0eee5cf433986712c0a0d9c1aa836126ce13bc0e28733097e190c098878d08ae063c1e583d50d1e218403540cd807e01b407b80cd238e044a066c06d00de07c4005803f020e0c1406680e70bfa461c07d40f786be0d6c0e2951a81cf034c02193d101ce571c3ee8171289a2eec254941520520762073c00b2a1e47846c740d3801635f2066d45d007d030e005819b018611c488d8e4f054a220a061c00b1c8e38e4061406f807e19bc3828497090a14ec299806f006a32bc22c8075a66a2ecc270406f80de00fc3378497090a14ec29e851f239601b403a85bf02a6033406992d7015e3442069c03f239619bc24b84850a3e14f429d853300ea01bc0a980cd0e0a4bac0368c6b2a961c1433786a308ae02bc99a40cd807e01b40008197015e333a03ac06f074e00fc3378497090a14cc29d853d0a3e472c6c0803f00da16e40cd8075015e229428c97211a1d00060cd85bf2d56169c03a9273114a000427a937880eb123c382887f11ee01d42c282c90fd610ba037c03f00de32bc037803f0cde125c242853b0a7a01b4057c66f092e1c149758efd2e56027c17781c680df00fc33784970e0a4bac8e580af00de00d49368d6b032e3214b1140af807e19bc24b84850a6601bc01a926d1ad101be03782ef007e125c382806d18e501be01f806f015e59d46ab40af858a4092037c03f239601bc0578d6b032e342a057c03f0cde125c24285330a761c1497591cb00da071caa595a7013e383c12484fc80df00fc3378497090a14cc6b4803f0cde125c24285330a761c1497581c72a96569c6ad406b8bb212ba01fc00b015e00fc03780e700d6075c1838d990b7e002c1398d2c80d7033407b803102ce01ac0d380af01a6039c01f800b060e36640058fd71b1d03de01f800b1a2e00fc0058d9901a6052c057803f01ce03dc083800b060a106c066806f05de01b414980db198605bc0b980610256291a0b9c10705de25fc2258c9b22b630120b7c107143a04ae2258c9b02e6301207bc00b01ee0c1c06d812a81ef392407b8e508257065c76d40f79fae3932073c0cd01ee039c0188181065a135a073c0af007e01bc07381d70836150400583050016315c6968d17032604e405181dd114e2294445887f2baa59746a982bd1af903de073803f015e034c0058d2d0816363a073c0cd2c2a14cc0b780e7092a17147f8929a81cf0334037803f015e0bbc005806d04f20c1408380d30836039c0a58d1681cf05bc50e844b20fe426c2e8812b2e2a288450f93db09fe2892069c00b007e01bc6b840cd80de00fc05782ef00da027c07b81bd29e6070c6d6818d060e03342df80d30836267418e80e70601070e0de80af007e01bc177806d013e075c0a794f300ba21e445490c9015e106c0de80f7007e002c08481e31cb103de01f800b1b3202bc01f806f05de01b404f81db037a033420d800b141a53cc02e88791152070c07b85bf1b0d03de506805d10f222a443d88df1cb2064407b8d868387002c0e18e590336363a066d4f300163b046b780cd01a659f424a824d0961076e05782ef00da027c86481bd015e00fc03781d7029e106ca79800b00ba21e445481db03c716e46c741db829e39640f281911ff60c120ebc00b1ae106f601f81f08253002c1518da881ef1eeca6f8aa6819b002c1a98ec080df03dcb4d806e818316fc060848f2d5613ec2c1406f807e01bc09480f7015e0c1c0f88465019a149414a87ff2b1104be097813b02a236e2097d5cd1bb504b617b84ad15862abc1798a98825303dc0b480a9007e) (ReplayFast.packedGroup 6 0x137c7db845b099a4c9c18d839b0806210c9f4419b83ae05cc6b281c70302069c0b596d3099a3ebc481890d2b6221f468f928904ba35120c0c1d702e6069c0c082951732066c0cf8d831f8e109c0edcd13235a34a20cfc5b7052a000424e877f033e018c0ed826b03ba5d044e284ad1655077624e87770ba63f1c0de8b2b04aa4b04a3441db893a1ddc01d907708b217e430581932d8e1304a368aad1a4a32649728d68833f1dfc37e800109663d84257820303fe07d40fd8baf17a62bf420e8fbb033e35a49d48d24833736242138fc72c6a34ba0c0c001038e12743bb8d5b0ba63f1c0de8d090336347c0c08d4483af5b9400041a799be00040eb81d925f6125c38581a712e2502c0b9848f19ae33541478cdb19ce1394b6384cb0c1e0e4c477900d1f623ebc91d912e83b3186c28941d799be069c0b980012dca16c4290854119c2335c67386fb0f661dfc0e285491216248c47f883b083a5b1c66c81cd19aa00eca088c9903ab435422c41cd851e51220e2c4cd09a6070eb698cce834f125c00081a70e163d8466e41a799be05cc0d341bdac7602c20c9c4970eee064a0d3c00119ba174c66b8bfd19c22ffc24b95371ec2339c2db877f0336335413585ef04aa2cac4168b248337125c0c9c03b20ee17e480d8458830b1be472a417382e600020c0c29b235905ce24b8713013a12ca058d27b00d740d433b901a803300ac0518dcd22520062030c7b3208d000600580011a8202c4000806100d605cc8dc8ca301c505ce0358061016200040368d3d02bb5ca40b94113855e32ca035c06101620004609806b01c719bc24b8485006a1c149758f4b08b212bc071954b022604c2035c00101620184036856b1a721c143378497282e01ac257809f0bb21634805406ba27e34c43829417013e334c3379337126634ec69a95df11c61ffc682406182ba5b1c33d806100da01ac01a92dd092e02c40008d39182e34fc69e8d370e164a7422d80ef0c025c6c26084e11e42346c0df90e909da5a6c69d879d1a6a13940cf87bb15f105de2d88b2880d702c4000806d02ba01acb63851f1a72304c60b8d3d1e2e419c04f85af05aa4b5c0978d0482bb0184000856a825f419c24b803901ea116c33c955b23c5042651f87de80c30184000867b2d8e042469e4061892e1ddc058862d025e3d2c07796750ece05744299037224209ac0fb87470cee17842ee9677239248cc2338f390b165d9cb4d8aed00c22fa454e415d825e59d40778f4b092e1ddc03685f90cf65b1cb0d82a90422424426087ab156504be24b80b1000201b4b63818102ee115c22d84c1003600e423493352cae04bc389809f02b905de0c096c70c5a125c0bb8713013e0924258858b08d2119c00d85dd224505de3168f69206e5b1c24b8efd095e027c177900b1e6207bc0bb85012206116429f801f2882436c0c78519061e191a0c0c4970eee00ec95390770bf2116404f860b0492505c0318f2a82bb4ccc124412f8c5a013424b8efd095e2ccc04f826d062a0d5c8a696770a02074c6a141098e16125c30d84670dbe4b8c8b240e782fe111a058c0e71e863f1c05880350002042424b845b1826305ca6180ee821302c40008c13182e041c24b80351e961164a9b8f3909aa406c5a58a750bc211e2037c06f0c2d02c605880e78002002c6a040b180d602c424b9033000234ec6998059084e346c8d68fc71a0902c617781c7016201ac0008c171a7a125c385811b1f8e502c25e8d3f20ce54dc9fa8d051a6234dc69d829b2512122c02184e5235a21cc68d887f11da14cc780911b07262d2c16481910c1e1164370801d2ad502c67a180b081831be473e40b180d600040368d3b0e26109c68d81bf016234fc15b8b7f1a6234d4016829702864c748af40b1884e46540008d1b0e26125c7e39537095e041c6828d430b5e1be44158505147102be3bf86ff140d01ae0008cd2807f43249fa8713013d000601f8001015e02c403580c1280a5ca49fc83b30016315c62d85f70c5d0306b9483bf01ce0c1a035c0b1007e02bc035800b025e03040f884650326042413083072562229cadf93371b39042603580af016200fc00081f108ca030424a800b05de071c183815d03aa35f2060c00b021207c418e8d2d1b0e4ac448880c0815f00fc057885681a7125c24240af81a600fc38280010b8a172c1d980af27f228fc3f196a0815f00fc069800100da4a2c29a8537015d04a638282af253102de05b818c81a700fc000806b01a6047e42b81138cde125c3828fc70bb21214b6984d90a7e1efcb5040d3807e215c01f80012e5200e41d9806d00d606fc33784970e0a4bac069809f0892044c24885d9090a4b743a2972f0fea211c888874b136a26bc26284f91361044e000803f00da034c04f84492e52125c382866f20f21744127951f0b51034e0008039007e19bc24b870525d60bbc0e381131f8e116c22c85d90bea4444aad87bf01a610ba089c03f000201b403581bf0cde112408984910bb224cc0c68dad1321044eb9484970e0a19bc83c85d1022656aa069c303253103362ab95aa818742942ec40b78e0a19bc78f83e90d4502c67e3800180d6002c00080b1023e345a058c03f280602c405b818500d600040058305020e01b40df810912ea026c22e8d8e816f02c4035803f00da0624066806b000202c4099800b060a)))) (q (q (ReplayFast.packedGroup 6 0xfac1508039063639b455241a7801600346ca81bd034e002c0068d631b2a1bec0cf829518b6315c00081c50b9a1254954971f09ce1ca40e680391f8e5b4c7ae845b1b0e137c69685e906362f8402e8d7110f605d421e89230d1a1a1c3d784771f42254c0c8859b1e7e08220e6c80d2552365437d829518ae072468b935110f6248c45e88b1039a361c24d834f02ae134c6a992ff003a42ec2f7925905fe35c4346800708f60dbc3cb942d1b9a34b20e6d35110f622c445e892318ae171c6b88509059a354a0e2c00d0016358c6ca82950df606f4006800b1b1e3654702819b1aa6345c92c91ad038a199c69697551b0d069e000809d204e067c0d3800d0016365468b803902d606f20e2c00d2bbe0c720d3c001013a00340058d951b1e069c0dec4711af9069e05a937d08fa361c9b78d52833f00340f8419b8072124cb6992a927022c320b5ce050fe501863d9816a801b00040068069001a018400088570e0a19bc2eb9753028b04a465f4061801a215c030800d000204a62eb85cd0ba6125c382866f090a1e7477f820303f604a40a28071892e1c1433785fd00e104a638284cb0cde125c975861f0252051622b845b007204c2094c6050d423e34aa8946d243643542628b1a80c3003442b800d0002175c2e685d30b5e1c1433786a30bea32fc94c849725d6121428f8071282e080c0fd81f5028a0184b698231099a04a40cd90bd0f4a0d6cacf419b8e0a4a641448c6d03a609d46b993e90c76191c76a93271bc5051635186090262116400d8469273e1314277921b06ae1e943d58f7b07de0512034c705013201a20c9c2751f0231b20c0cf55047905be2e6971e828b074c1dd816e825304a40064109892e1c1433786df1f265192038c24f2a3e42f2029d4151e722d6a006c00d000259ec0068f4b001a000404c8f171eb2014c01a9703206e3da43e14053801a4cf4000404f805e01362698dc4802f134c570400d809e00040c085cd20ce0034b3b8b9919c6409c8e18d611b2634ac6cd877f1e86361418d85250b7a2b6496b81f91a2a2ea40ba841d1add0036084800d00e2000402791c3030259dc27e80171b2e00646c140178212013c0008181238601c400684fd002e301400cc29506361ecc2de805d10f621e449189092212447200bc0010302470cb3b84fd0df6072462e8c5f03350036084804f0002173425084af00c61bacb3b8b990eee013403891c3030207240298193033619ecb63943f192e147c556800d1a52360c6a781450f6616f45cb400d84d6064c14a80630dd61dfc0cf8d251a965d042f792891b763cdc00b8b2b10e6003410782c90a2e0b9400c8a431fca343a0cfc7b30b7a0c6c5f18ad91f1e2d9a0cdc2952cee365c6c48d2f0636017443d8873124622f44588ef90cf650fc64b8aad1aaa17bc12a8dbb000e1a3417f801306de1e5c8a441939aca357c68f8d5b0efe05143d985bd0a4a2b645f192d70fca05d46844109809e00042e680712cee2e646708cdd19ce1dfc0e287b30b7a2f0c5f18763021106063898173813a42c20b5c15709a6580488740719e86013a030c09d2d09013e0278d8d092e013c000806103b21c2ca058f17095e3d840fa8ce31af636146a880432bbe00b41c8889480c3013c0b98ce3020200046288d611b265b946cd85b70efe01846c295df1a2a00e4b6984cd00e209743f940719a560c6cad88bb480c35b945cc85d303264bd41358b2a809f05cc0d38181009e01c400084970e16502c4b88f611b0235dc6ae8d911a9a122c02182950dfa1ecc01691b11fb221cc43c96c708f623b448484cb20460182039d0f50e9e1d2a038c48f009e06040d38173000201cc14a84970e16502c4b890671ec216bc03884e502d6577c0cd831b00ba1e0c43c8d2f12125a8a0cdc043092e1c2c4b8940b0cf65b1c97584cb0a7a183c1c988ef10ea46c460d80f51a0d05ae0218d4b23625b1c43984cb11da4402038d40b1a9235d46198c371afe00b429095df2c2e1ecc68680711acd01ce00081c7092e1c2ca05897120ce3d846b285af1ab6309c6a28521103a05ac3d9802d1aae01c607a933b073e0c6a027c181009e0e8a036c4711b15013e0b981a70302066c24b848f0002013c0368d4f236235e4439867b0086139443f88ed00e201cc8bb839303220b24694860f0dd24ad4b728f81201d01b614a8001007635e4b63821109ca147caf1806d1b0616c463b96171ada5044153817506362a92036cc4b189e174c2138f4503b5013e0d3818103360a5437d819f0b62542c02784710df635246b391b11b763cdc439820f059256c47fc839b1a45013e37d85b1052a542caef800100da11c46198c371a1a359c33d92cf21e63dc4170804e833f069c0c0819b180a0a5421384710466590a0cdc18102e613f2058c4970ba602c20c0c1d9000205cc0d381811aba5b940cd82951b16364437d85bd033e35340e691b0833f1ecc621803b20ee11642f484cd2cb650bc18d825d1a21066e0008d5d2dca2e6424e87771b02362c6c88c430ba63f1c37d877f037a34449a8813d10f6248c45e88b1221a09ac13b8d4d02fa095455041818002069c0eb81810b62066caef85212c2e0a540cf81e303ba341c8d88d13039b3bd40e641dd80725b4c0ee845a83c700ec83b845903bb17a42668bf2833f127462e8d191ae65b1c01c96d309b2) (ReplayFast.packedGroup 6 0x56541d98112824700041a383531a960bbc67b834f19ba00b424c8675090a147c09182af26b24fec1108d252b2a008c1c6805f011621cc0c8836f9df20462091c001068e34e41a98d4b05de33dc1a78cdd005a126433a84850896560402f887b117a0bfcba08717158e0634b12812306ee022a1a3c00106a6352c1778cf7069e337401684990cea121404a8347055e35a41b782c901123bc4093837780460eaa1b7c00119ee025461f82fd1e6622ec687887502be59346924353800230ec61f823b19ed0b060008cf704d21ab41a98d6906de0b041bb8d39012a369c6c49355244e274c3f688211b0217344e6437786a635a421183011b110dbe13480011a960d4c6b48cf705de0abc18083471b1202542118d3886a7000467b841d083636246d38d38869f0244158834793a21c5c78a911284d300041a38d8519ee30ec61f828904d23374146823b1a9509a6000826919ed0d1e0008cf705120a541478cdd2042352a198c33109090d163778376868700cc0f341c5839215046b985c103890cfe2d0922720890cc646383310b4507d634082ef039215043f2844b278e432c0fa43318a6e5c1a196d68b1aad0c7618a88f7059d0c66672955719cd0c56481891d2aae48ec7d7430f92d63e444b4415d8a4a4864adc41458cde1c14833814502b905be38b849502de383a183c4ad16810c0e13581db165e1e247c894ef16562cb44138b1686031c6c17942f58dee528a179c675055e4f02153c669054d0bc602e8ef525a90bb601c8a4f2e550b861bd93dd068e51ea167c52128850b3669c8d43295234d2161d729226a4cd465f42bd89261ddc55d90b920322d4c9fa84572d9a47d215bc5bb06610aa66b582971a9902e625c84bb01710a9e37790e4854b1e5429587bc854753c450584171f221e7c411427f813a1c7c8c14279a4c6521a13bc6f10dda357a139c02d04d909be0ad8a0484db0a6c2f7831900bd0986b448fd11ff9097eaf48fd12d11097628f8577291d096e3088b26849f0d1401c8c992636531c15386030c1617e4a93826f0e964444aff404f8f76013a124d6890f76106c124892104a62374abd900484931bc4b44841b294908ee8ae8609007615941558211047600dc1a18045103508deb63822b046e08ca11ec4970cf60b54389967883ab075cb6384970e26402c3d295672882007c0ea41d7892e1c4c805867b05aa3724a3e842703ae3bac8218ff92036007c22c41d78e26125c33d953703ad08ce33d8232846f3c0c10b912084670a047fc82c7073a0e6c86a422bad8e19ec22c8457003e3da481b82811ff2514429f41ff851e07fa111c29325a507be1c681ee843b19bc975954a8413343c09a8d2483ff52e491741d38cf61c1495e82b125d61c0c0e941f79f86542c6ab41f5a15235ca0f8d67d1afd07be0a7957683c7365c6af967d1b0507760a88f9a83b74adc66b41d988361eec17c41d7a0160b54b7d82cf100d074e3828f1f1f1a4a620e2c7e508964f1c6b987b30dfa42b45d541a787a62a7a062c5c1018905861498b1280cb112c3f28aca8087063c28c844b158d003620d87bb0789002e69787b51a41000602181612e520034005819902c200e40328043001a000400584931f8e5b4c89f845b035a315c6c384cd09b2354c6ce8ba7005a16f418d8d2d0a4a5cb42a5416180ca010c00680010392002c0d381c50c5a17f489a87172816345c6b184cd1aa60a340e68d7d0cea32fc78987af055e35c40aa833921c621ec43988771162237c43f888d078e3c040b0841d04b507369ff801b28161c5c89a8493205a11ac2348f610b9a453430e837d0e5d07160d3800d0016345c6ca81bd001600346b180651b2a010c0008493227e09ac6a992f7051a06b46ce8b990dfe1dfc4e28b3d161212b41578b2b1ae2145c2ba41ad8e36175c25741a78086000438f809d034e17f489a8db51729069e021871f00020274a0b800d001606666be817988e23652032c00b0002003402186af19c9010e006800b1b32010c000967b00c905ae01a8f4b08b205ac300922119290196021800d0002002c9cb8d17001600040068043035a066407784cd006a05e4a05806502665c0c0d381c5039a3ab46b58e71005e0ce43dd8be6839b00340058d7d1dee34b20e2c00d00163b3c7358ec10cb23aaa0ccc00100864e5c005800d035a0664021803500020264b818179001600340d681a7038a07340e98f511aa635c430a8d9483a700340058ed308e23b0a0e6c00d00163af475b8eb51dee399a0e2c001130e010a0d6c035034e315c04c93971e9605ac1a78c94834f05ec0324043801a002c0218d98833f417c81a40bda87e03d2021c1a70002010c2e6974f2e3e326c24a819f001a002c6ce8d63017a06b41e180191b0d02f6a058d530536326c6ce8c5b00c61bac94984cd152659bc68b942f1b0d02867968fae8087069ca05819f001a00040058c5718b6363c6a981c51ac64a24439887710fe22340e68d7d0086446c8bb81911a5a028465a8d16814300b4aef8d8721be3f9c05080bd1ae10736a05800b001a354c944887b12460a6c000849312e2367437e81cd1a2e3f1c0ee8d86839b00340058c5b18ae00048d695df1a5a361c44b8223206907160cf81a72816002c0068d530536363c000809d0e4a5244ad494171b3a361c6be881d2bc213946b88d1702ea)) (q (ReplayFast.packedGroup 6 0xcc1fc83c70526054c124404f809e00d4b8183c4809f00cc02781e70a820d1404c81472d16026488a8d56868b0f0c04d8e6f16f9051e01981470f761494334809906873d24144803508b6372c07785e90dd61334abe84ba83cf5b7c215404f809e079c1e2803301320decb4583f90c2a3d441e341e7870e4e5c1e2404f8de200cca0581e706860a3c1fc87bb009e0d1429281471b950d1668d93970891013e019940b03ce1bc41a183f9084a00cc0a0804e868710441e681470a4a1e9a0f3cb77078900ce1a1805703ce0214019940b078d0d0e02b83430c5a0eec0f34343adbe015c0f3834303920214233803508b63f1c37885e9020e0e1c2688377068a4ecc1fc44d19f8e00042e88721193629ec2dc839c872716e42e18392877700cc0424343877e0d0c1dd44c3892e3d8404f8efc897b4f5ca0a91f4802b48e434784848023005400894fa897743442a444b98f66170437e959915ae0f845ef44a9890a418433f8cac85970b2cab44081ac1614cc1cd8fe720be15fc040903489431904a19437f8ece31ea106c4a505a60b5c87e8f0b06fe0224011820c893b1ebc116449b8b861bf4825400180023a02059c001016512460009524891f0004a30448b8002493223ec001285511e60008c7888ef000467e4473800233fa235c0011c15119e0008cf088cb000463a4463800237ba22ec0011be111260008de8888f00046f5443d800237b2217c0011c2510ae0008df6884b00046754411800237d2205c0011c11101e0008cf4880700046fe4401800233da1fcc00119e50f6e0008c02879b00046ff43c7800233ba1e2c00119d90f0e0008dfa877f000466643bb8002385a1dcc0011be50ed60008e1c8767000470643ad8002381a1cec00119f10e660008e148727000470f43918002380a1c3c00119d10df60008e2086f7000467d4377800234021b9c00118010dc60008c7e86a70004640434f800231f21a3c00118e10c2e148830a864f095437a82fe861716e487f42fb8fa24d12178d75f24510b062df80ff005e134c448400d8526054c00688df11ba242c490910a854f1f942258b1c818f1bd406342658fda12342dd95ce849f053c98941d1a71a58ac0d98a9481bb008400d80dc839701440e5805e807b0b9c33d848709ca16c4252852111da23dc2ea858103221fac04586e9007a44020e5c48709ca16c4290887310f223dca0489090baa1604335866d223e5a8c2a7840109a24a7a0d0c2e909460b743888eef270e10c40448fe10bc60c8c8ff82650c4d03a65e982691f3e03e40d093f10396467c07485910b160d7c15341cb8a2a145c54341a195fa146c51c40e9800209a45e993f10b26093c3b7876b0ec61d9c398874d0ae63e7c1b3836306ae03a420081d110220b0428d8b9117da2fd419383710f26072c3f786ad0c56197c3198bef0d7a2e0c17881a11142233430985cd1d190bc60e4830b1561072e0008371129a254446188a327a606845b681c903960e6457342c19512203c54341d18802074452d8a89150e2a0c3f883730c821db20e8c0010802146c5c88bed17ea0dc43f8894d12a2230c45193d303422db40e481cb03a22b9c1cc8bae854f12fc3bc895281e313cc07884ed27e20d5c399878b04d32f142878511150d093e5fb851b151508d65c98bd4845b0a541784221911a5c720f5c0011b1233dc19a85b71a7206c46c04085800207ac0428d5b19ee38bc60241fd8c5218444fb41eb800233dc042941d1ab5058648889292bba4d2c15341238d5a15cc2dd8828818f09541224085800233dc04286f70de21bd46c48d851b06369cb9491b9281634e46878cdd1a9603fc2ba80c68227126484140c7860235a2043c499012212d2042c001010e337467b80910226361424c826905de1ab401a8f571e920584091845b11764b1c2598657010a07f439080c71b120b2404481eb0b324eec11a41618002360c67b808500922ef2091c00119ee02440338fb10932116c25985e90e421a346c482ad0f6a35a2063c00119ee021c66e801b0122019c0898d85093212cc3908d89055a05846b44085800233dc24c808719ba02440428ef1006a3d5c7a48459018e4be2043c001022636143348cf704d2048c6a59289005a496443d88791fb2360c49188bd125e22a478385e908b6115c00d80391a1e021c98b822d23fa3ea4164822105f908b60008cf709324e8c82c8d391b12052419a904a810f00040898d850cd2048c6a5928910f6248c1348f070bd249646c1845b0072343c00d8879115233dc24c824f010e08b404a90591a7236240a480ff2631093e00081231a96044c6c2928910f633dc24c8669124621cc0288d7529ea147c830848924b2360c1348f070bd224bc45e802d1fb21ab41648ee505fa0bec870881504a6318c6c4422d800216bc67b849901164d7c0c8938b1a71048e0898d8504d2048ca06887a8443000420b8cf72c82187430793170f5e19a461d96f70d86360440a84eb045a3622091c2ef26a201746878001026630fc67b824f2b0215e469c809502bd044e13482c1000233dc24c8c3b187e0bbc33a848506a6352c1a78cdd068e34e4089887b10f222f446f88a905fa0bfc164974102461c5c1808d692b020884692965f1b663602110c53b0a7a3e5ca3d87af0f960f14a36838d2085044e69c8675187630fc9e595812b06) (q (ReplayFast.packedGroup 6 0x45f406f86d080f3009c1088d31078a008c8558215042e007c10780250122334c2b982e70932305c609842703a234e403c8f2718da4d6420a812128da34d43e581d30bd21d9c45796091a0901e61e2809119a6025c6998059004e0844698802d00b621cc011820f1a7e36ec69e88eb007a34da013c3c50ae60b9c33d828700f242ac092802701ca4b24b6340e583220f140488cd3012e34cc02c8d1b0a4e24dc01c8d0480f319ec1e282e7050e024404b84990092011c03c80e507420e54207894318da1ba449d907705c903961e280491a6e19ec17382870122334c04b8d3300b20394213839b1a7234d40ad805d007a21ca072d6c71a36149c1e2801b004219ec1738287071a42740488cd3012e34cc02c85730f56427ca6082af079e0f4c6e68d0501ca137411942c585ce3f2c0448023008a0fdc96481c0856727a42b541dd802a0f1424c8c1718260dc469e82c51a7e19a40ee8d43059a1bbc31881b9068e3f546988d331a6a0b5c39282b326550b161b88d3d002a0b121b8c4711a6e18b400a89e907890d1638d901e858b4f8c1e2409b900a06ec04d40158d5a15041e28499012e34cc02c80151a760afc29083451a7e350c5c987ed0b660b141be8d3d1a865b642ec964a858b5ca489a93fd1a0900561e2834f012e34cc02c805d10f6237c24c8c1718260dc46a183470dee34fc85082c50e2e44fc1768d3d1a6234141ba8f37002a34d41648f030ae10b161e28499012e34cc1b88d43068e34fc85086f70b7a0e44b9482c48723350c1e280971a66305c6098d3d0efe44fc1768d3104d6341412a8b3d09a65054590437183ba4cdc69f434583ba34fc2b986ad2bbe3414b948d3d033615aa0eec34503b90afe1e2809119a60afc0ee8d38857f0f140488cd30d5a126415f8d430ba2416469e8b491a6238142b542bf878a025c69986f10122334c69d848d0d021ab424c880d0fda2e4c1b88d3d0e522d244b78d31057e38143088d3686e301643788669078a126460b8c13281634c4944887b124624bc34386c10bd2183c22b91af09b6135490a41dd9a76077469986f100b2148424680510d5a0dc4a7d923710e617a488790551a090dc669d837106fb5784682437188a234dc1e28499009211a4b2080392da6116c0cd8f6f0c9e19444af42cd9a76077469980590a4212342a080510d5a20343d987ed0b6648942ec830e83bb14842a0866900a20f1424c809706e2350c37787ed0b6643ec01180491a6e502448196a3059a57dc0ee4371878a025c3938e2f282e1a0a1a2c3711a661c9c1a24371878a0d3c02c805d10f6248c78385e9193634f483b955e869f04cc0ee8ff70ec90d1e3778669078a01648fc8d05068e3fdc8a7936902660e3480e8d34868f1ecc0ee822c868b19a41e2849927ea34e4257842d0b9634cc6a180190dee01647ea91f91a6a4da46824323a31e160215fc059091a19a402886c1125221d47d888f324a60174a6e851f0a4e58bc05342b5878a044c6698d41057e203424c84af064634ec15a82351a7a1dfc5cc8bf6864716bc1e28499182e304c85085c51a720bb4162cd051fe64b5a068c0d1262d08d61e28499095e350415f880d182e304c2b985d901e234dc2f8964081e315cc23084e501e208d215fc3c509321bdc3778d33284a34fa15ac49917250ac629094f50629078643d8879117a22a417e934b03c109269db81ff9e5a507a0e9d2f31e4d065e3d7947a82ff1c4c191411f890e123475a4109893e3a1cb4940e3806a5ccc02740bd8946428204dc413011101be0428d8680d3189c265404f809e125c337848500de14ec81a870500d202d403a80ee80df013c3828f25009e1c14037804f092e1c1404d879d2d41026e02787052d42026c0278705092e01a405a86a11f1a4f9c0c594388137026c0278705058a4a643ec8f1f0792125c337848525d6449c4ef946d0bba042204dc04f00d202d40cb804f0e0a0b1494c87c70cde46ec24b848521aa03ba027c04f08e501a6071809b092e19bc2428069251a428405e846280d3038c034845d2e6a0e62071c11f00d2026c22e939708f21504071411f8136125c85085410cde12140cb80bda7f2074a04dc069009e0ed41dc804f092a42841a7837105d901a6027806906e20ee41a797290c6a0df4238842e80d301a41c381c9195e15cc08f406980d24e5c1a38fc701c501a60348446809f501423382b107b60dcc8dc8f4906f6026437a83c5077615040278387227e026c1d3848b0cea0c041bb8265073a200c64b95bb2309026e24883f9070e0dec13583c7156e095457f404f9e9202641e291b906f64fe489f849107f209ac1e3841b04aa16fc5808b0710ba2c0a019d12b06e60f6c0bf804f0136051c14786f1006619a47838921121207fc1c3969b07f23f4c05e839c83ff053407784cd03fe451c1bb8c9b073905fe027809b028e00cc0bf838703b30decb4d81d907f105fe04d8033016a08642a0868110a5051eb6f84668137051c1e380330a82013c0e4809b057e05fca0580352a4e502c1bd940b006615043568eb103cf11c4203409b813639bc7c58b7c828f051c0f396df0805079e02780330cd21a0415a940b1aae102c3dd86ed03ce0eb49a6890b124644ac34241e79ea20ad4a05840b08ca071c2a086ad092a50fc1f282470722188c2df861117b612b45f84147809e) (ReplayFast.packedGroup 6 0x15ccaf084d305120c94354811706ee2e4c9eb933506f61fb43bf8bc8828715ccb948083833606f203acda7093202549ab81ad0ae601a4a3a8f0d003601d415c830d28ea01bc6d38175209e224a03ac7050cde3c9c038927d0a76117c03a81932bad01a62b98143028a01a40a28143093202540d693571b4e020c15c806f112605d418f85af02ee14843db94a91216240c47f88f7033212343f6858109ca462c6bc41758e3e1bac0ba8177898e365a0bac5b10f6e52a448588ff02ea358c6ca841d2c0d05d63f6883709f905168398143810615cc071837307b600941fc814302ea051420085d302ee1c5c833913528165ca42fe81cd05c2498c1e383871e262d7c20393f122d20ce43e28a49066505de1bd81450802174c212808307f205d4233852707b60dcc0bb871b04c607e437a8203926a11ca0fcc7d1075207e4417974724d211fc1bf417786f60ddc20e85b70efe1bfc0bb8473091a1fb441c895511ee11c42c0840709c64aa20bbc7051cfe2f720a2c02501060fe40ba846701c615040bb8473028a16c41bd96e506ee1edca54841d0efe1bfcb79890a82ef009404183f902ea119c14883d1078e20741bb871b0bae080c1bd826b0dea09540bb4203804a5ca40fdd5e1070d05d604e871f282e101c238917506f5020e0ba81c703f6020c23383db08021c7c13c8fea810715cc24c80951b4e06b485780830d5a02141018b93254a174c38f95a31ac9020e0418d5b1ac61c14952406980d23c9a0fdc17503f6119c0128425013a1c7ca0b84070b62243c1c3827f88e25ca41bd41fb82ea126404a820326ae07ec3644203812a06b46ac81fb85a609fa0d6d45b13d105d615981ad03f601bcb32817483f7174c7d241758566109407183bf0ae60c6c0ba83c7281638140dec1e706f505d62d880e3077e15cc016828d279632c4af08879099a0e1c48482af060244d40ba96d9292620c41bb8aab101e2aa20d6c2b3037a11cc0d6871b06ee1fb423f857317261c5c1bd80e3077e1dfc2db81fb010a174cb1e94152e2d07ee1bd83770efe0c6caef838702ea5b6457741ad81c606f41df83db09060acc15a8541063606b44649134835b11fc23984830ae60dec37a84b3095e06b40fd820306ee2e4cba98aea837b0c34159847f057215cc6d38b93012a147c38b89e9215e06f46ca8d971af212343f684e50b6e16045e789110ba621d489f80851a9e0c6c9e541bd812a0acc38b89e91b4e06f4238871705de35fc3f6913f04d635241468255055e2c2a15cc09501c60c3438b8ce113d22dea159c5730e0a5b1c15982b900490ace24b87050cde4bac2b982b3056a0ae695280698e8a01a215ac37308021f7483142b38ae6150418d874500d20acc7e48376856710e41e3802d0e0a16cc157825c80d31c1404a8da705d23c5ca0b8068850f072405a8149226508d638794bc842b240429c859f128507763f68b1e83a32f943268b2e81071c7c04141bb83763a4a0d5c2ef0241068633a8125992e223a090d70b096e013c04f4025809e0efa00ac119078a12640908d37002a4d5c2a64015802a04641e28499251e34f4090856a802b00542568124802b04640128d41078a126438d8113096612bc66985d1002a34e2090c119004a35041e28499034202440908cd30e36005425785d11a7106861e293170232252c4219294824303b469d80251a82350c3f681211a7a0f14b2084990efe16dc09284ad10665c5a092c0251a82350c0768d3b0fda0ad408c4121823203b469d80251a820f14a2d902d0e2e024466980151a7217446a187ed0469046669f8119004a350407682bf078a4b1c24c84b30bb21c841598d3c823300946a080ed1a7e0afc08c80ed1a7600946a083c509324b1c2e88d4317261fb44f9850f0a2213dc507898f071627ea08ccd3f004a350407682bf078a126425884d509b60f1424c8c17182606aa076c0251a820f14076809119a6077469c852d093204647948d3e823300946a083c501da024466981dd1a72025c6998c17182604169a7929b23ea04cc24e40ed804a35040768cd303ba432469c40ed9eae59fc1e2808f1a6612648b7813301ca346c0128d411a6a246c69f90c91a72062c29287ff1165039624c80df836e42fc3eb827d011101e624c8539036e54f202cc499012e10c471796cf03420224a75817e804f20343d986f90efe1e1c15c4025878a19ec17380251a76249c01387051e4e31b48e582eb256642ac4a18023055e4272013c0270cf60f140128d3b251a34e40488cd3012e34cc02c834f00ba21e4484887b12460b9c4938d431a7e1ecc88e847b2199009e33d83c505ce009469d89271a864a3469c84991f96022400d8023032206dc143909d1a36110c106838d051234fc69980270eaa334a013c525078a06e460b8c13069e046444d88991246237c43c912f16864f2c2f48d35020a34c2012c3c5093215cc01282c52d8d00961e282e70cf6126404b80911a66334c013820f004608448558d31004a3ba43248c6d0e1634fc6dd8d3c804b0f140488cd3004e0844698802d004642ac0c88217003e083c01280971a6601642b98c17182601e468d81c10a4e24dc68280df1a7e4d1c6dd88731a7a23dc38588eb120234dc3f5848709ca162206fc0ed06ae0b9c33d84990e0a3c9c63684150dc60c04775907f233a4234b12855d0ab2))))) (q (q (q (ReplayFast.packedGroup 6 0x16bc2e58d27291605d439d84411a41021e21280910c5a021c81f89e91a5a16fc691825104b5069e68e842509320724ac285d11a3e4164694826b0016095466880911bae3d3c0438c9104a2348c68181071a5a184407f8a4080af109424c80e319a2069c02b95850ba2347c947800b1a51069e2128499181e30348ae8609238e535c93194ff00e9015e69780e319a2029c68e80570e3e1c5c68f8d29051a0954aa493ca80af34bc21280571a5a12646078c0d034e17140388d2308e234a489a92630aae32fa0d3cd1d084a1264791928f1a3e34a413586f704aa170c594400b801634ac0ce8d252cd2109202bd639008d002e00580a7052a017443d88b1117a248c37d82ef0c5a109402b8d1d04d609cc12a8dbb0a1234b41078d210e1e42740d3919080af002c05382950d020674692805705de303c2128c0d038234b422a85e920f2041405681ad1a4d070624c870f05ce5304983400b814e0a5402e887b11be22f42128d2f15be526c164825304aa34740058d2d298242240f78d208017029c14a822d08aa002c2f48fdc833b0704695967d033a34ba0e0c1c1051a0f4468e41c1884a12649db887b117a070469681cf1a3a3fcc0e641cf84aa031ca4d8d21060234ba0e0d3b710f622f42a080a700ae0bbc316842503921c14793851f039a347413582550382526c2f48d2f03a602dc1de87d322a624020e6c8012b110706382842504aa526c7798d2f041e3f244808eeb232106762df854100ae0bbc31684250d020a5437d93b70e1a21ec6908923033a34b438781c10d0e199c17394c1207208da0e0c70f276e21e44848541014e109424c8c0f181a17a42f78d1d00763efc2668f652652154c693851f0f5e1fe42e584852272217c11c9656833b0a540538b4908aa503c68e40ad884a025c68f8d0319a200ac0a28d27039207046959347052a21e445481070b7203fcaef830b243e4c640f28d251a4206440ce8d2f082e1f542e880ad14fe29341f183d314b229743a98e568383109404b8d1f028a349c0618424835b340caef8d2501fe16e421281c9020e26142e88d2f2632229c43a80c326a234aa0c9c0e31a5505d60ba8d1f1a42106c21280911a0603fc2dc84990392041c7ab818b1bae42bc69184e514e229842e8844a82eb1094048967e82971144243926a827305140ba8091026a340c0a6814b1a4a4e6c6904135828a05d4048813b026a04e4104939b1a1505d62128135070d0516b568cd1026a333a061c06900ea01c40238499002a030c69181431a19030e034801501c6030ca0581450286480466794c91a0d05166078cd11a06577c36e806e818708040a1886680db01d403884991aee01b49ab83a280db030c947806c818701a42568301018501d6038804700d20054071811b00ea44fc216970b0b5e047c0a28cdf1a2235ac15490fe828b046c0a28cd11a060c2c6904145832a050c6678d0d1a1657f4b01920082870654178411f9aba047c68f8d59277a3422098cd8b021f1fb46cb410989ca03fc686407581c6061c38f871b08964f1c38b871f227e09ac54b8a9b00ea412455a9739158a1a7434d8aa307822b2a03ac49908ae1164347869d003e205c2424071808e1264034801501c60124b20913f1d0e4c5c03a8fc7021e018c38f871b00e20edc22b84db09aa498c0848f6f09de40d4421855d0ab60d5c55f808b069602b4a81811baa8a523466c40718d1e01c2087d3172c821264b85939f076e19d40384075893201d4794407f99ae577c6844075808e4c5cb20849900d2120c262807108ae116c01c80750e2e13bcb6e8e0080eb1a8c3b181ce80e33a1c2fa85fd1e7638043128f951f520d84aa581c0808f1264382866f1e4e4bac0238071262e215c26280750a7e1e944804075a62e131424c85310aae4e7cb38407180ea54dc08d8f270e0a01c42658f1f0496064c8c84075808e3c9c071807b179601a424c80471e4e51fc03d87450cde1c14b9787a521aa14fc26480750e0a038c78f929900e21f4c420883d031a2d1c99040758512011c03495951e4e1d1424c87050cde4bacb3580e300ea01ecb9787a521aa14fc8ae874904d6215c17685d9108e06243238d832bc2344a03dd1352e52043c86a40759e4e0a2428f8069002a36042df958925ae1334b698d10808f19bc382849900ea01fc00d8049008e01ec9ff86e31f0a116a08bcd8b1eca360a03fd66b0e0a126408b821d0c1217f41ae807f273e312c135931715c9045e10f84990e0a19bc9758f27022e117c098811708be3f3cb588f26822f3c9c00f82e7259242aa03acf2709320b14034c06900ea369c24c809503624d5c6c581ad061101d6034839d092a4f7c03a840100d20e74a2b85cd022e0c0408b80e302de119c1bb85bd06f60ddc3bf802507b60dcc1e88675055e200c1e386a9051a4f5c5b34117884a0094071816f06f6119c1fc829107a20f1caed825510f622f499b874306ed01d60349403073901a62b9806900ea045c23f8497092611cc20381430802174c0b2945324f646947c893f109ca2f3c1bb414380ea009408b8493080e12040a183872bc20a242388a5506f5050e03a8117092609fc203412988e20dea08bc07507b60dcc0348f290906487408b87050d4604a442b411780ea01a4794853307b60dcc90e853d0a76120c0a1838708e6100401283db06e6) (ReplayFast.packedGroup 6 0x351c2df84d304be5b5c6a9408d8eaa0f1a043c1391ea200bc89683c6805f00bc0438033092e4cfa043d6d1005f00bc20087ad00dd00be046802f002a038c17780872742044a043cf491eae021c01780e30432345415696d71ade2adc0c5833901ca363404384990afa041c0b590af14ae35ea089c087026e044a046d67f02b20234147802f002a3d5c09996d7258e35c40778f4b099a17a41658f07244609320acc08d034e0a3c01780150b7e05620d3c6eb022505663dd8153034d0236b3f83f90f7600bc00a83f9083600cc24b80e304320bbc7ab8f1705b60dec13586fb04aa0a9c3878b3e805f00bc04681592d160fe20acc0e302b25a2c6b7415980322c54a458499272e0a3cb458d0b1a4201540a081591ae61bf43d98dca82b300646b5828f04320bbc9f3870f0e421bac6b896b315361234362408d805e5a2c6b4402f874e00bc026c4012dae01ba017c3a7272e006407181a9005e363468a96d71b3201346cd83750b661fb437b88db12ae20da026d3971a2a0ce400c8d8d09320e9c10c82ef27ce1c842eb8d9304d6095455b85b1162100be00c81a9162a522c14583a7272e1eec0178d111a065b5c02a8d17091a4894228808d1a1900be3dd8019162a522c0ac802f04b2134c02688b31a5906a69cb801900660e741c390411f3a0dda0bdc51f09060a041418023071a538404541738e0a24041738fc9055e4f3c959909d004642aa03ec0491f52128c03e859d08de113c1d593fb055e0e9208ec7d70db6506200cc1ad003259ec1df401980d21c740d684670b9a04740d68173238605ec00c907106ed05ee0d68476823b06b423b84730cd21c740d684670de20a540b985cd02f63d740d4838702ae134c015942f221e24e49ae837710ee17a41fc8c9b2a562234a1680b301fa04747aa920282f71c740d68467052a05cc18d805d003221ec1bb892319363c1ca0780b282e707342e781c1035a05cc1df852d02f615b424a93e7090a018c41f867d039e168a0b9c1cd038205cc0f985c71aae074c7e181ef035a172421e8155113a21ec49181e1076609cc9f7940f0805074e0f981cd035a05cc0e9846a83e7074c0e081cd0b8e53cc2e781ad1936172423b83f906f60e1c0f9907108e507ce44e887b1162468ca0683c683df07040e68495035a54441bd41e19e8607020e9d337039905ce3938172839f14b424a8ff1218a12fc91541cd835a12542e681c10a5a401ca1f81cd06a20d6c39a806306a61e2c40290b10c7e07cc9d241cd8b9a12542969007066250fc7f89403253605f415e81b109e210241b18804838306b420041b1a0ba53920d6c1b10b9e4e8a0cec7590fbd064e1bb839d0fda11ca0c2c03913d25904a68941682eb025c24082d7035e1c4c16e86790cee201c31386e082735b44019c087006611ca061d4c119a902b623386eb015a0e7424a90c9096210042e5852502760ddcb3e87b32a3a0efa056c3db00c6029c1df8f491eae03bc7a58033051204cc2f48473092e3c5c3878b8106f60ddc0c28400814f06542938295127a0e1c7e380390802564422c406d8d021c5c38d913f04d601b496384b108ce0dec1e3849504aa0e4c4df406d815a04dc89f826b0e3601b4233837b078e0ddc3bf8255084627147a689bc80db04dc77f871b094e015c071806d219201bc05681c900ea02f45e584fd0a4a16bc38d8063014e4b5c2118c5f05da3462053c525094e16bc89f80630dd6029c96b8c1f05da341a036c1c90bb23f1c09c85af1dfe01b4061846700ea047a036c06d0739030e02b80c306ee11cc1328386826f02b40e48d9308ee126496380751c3502b637580570392502c38b87211aa2358423b8c531b36126496384230b5e029c6718f4b20fa3d5c01a872100c6176405684832cfe12a40c540ad890a325c29b90e8814f04dc016828d03c2017a043c04f08ed01d6024894b262e165c07c859480af109403a809119a2025c68f80591a5e072402b80ad1f8e34942ec967d033a5c2c3fd8d2a80af109403a809119a2029c02c8d2f012e347c21181c9010e349402b85c50ec234ac6818107052a170c07f8a4d14c64eec5104087884a01d40488cd1014e025c68f80591a5e59f40ce8d2b1a5244fcb948d1d1a064f2c07f85e680eb109424c81c900ea01244a585972ce64e3a03ac0751a56016469781c9010e347c21186fd0b8605d4692967d0f6633447a48f5705124eec0998193088234840d3d25508f6372a0c9c1c91a06041c0c580ff07d2299a0bad0c9010e347c69184250932349c85784e5032634940ba8cd1014e3f1c0d641759a4e3d3c0ba419380b234bc68f85c3084601d469581c90a8259f42ec8cd117423d249dd8f56810f109471790d880eb109424c80e300ae4d5c6688d251a520674b358d1e80b3109424c8c0f181a0164a0580871a3e025c16b872705be505c2e58d27215e064c6958609065e4cb403a4193884a08346918d291a5a18a43768bd0810f0164a058d29084a002c9ca8cd080b3109424c8d1d034e349402c8d291c5e416464d87210226347c2d7948b09663344056828d0ffe4ca202cc1a71a4a016468f819d010e064c66840598c5a109424c8c0f181a072404b82d70e4e0b7ca0b85cb1a4642bc69384e500b207f4696405985ba0162043cd1d0bde18b40d38d25084a0bbc0ce86fb04aa09ac6688091010e)) (q (ReplayFast.packedGroup 6 0x6404f85fb0fae03b434e8031006a021c6738d9700ee0abc6b9818d048a19145624087810e365c37a8d9c811f0abc7f1407b803203b4099869900de0544026404380f60064090807b003203b40238035006200bc2e2806f0086338467386ff0efe108c0268b990119013601783bf003203b40a6804d199d02365d793bb15cd010e023807b0b8a01bc00c80ed092a0a2401a8031005e05449db887b10f222f44548043084656fca90819101fa021c17e82c90966027c7d48b9901d1021e37b86ff1b29010e03d801901da00c402385c5006a00bc1bb8d9718ba317c6ce80bd0dea0abc9e382ed008501ee03d8377010e0c3400a4087808e01ec6ce8031006a365c37a8d910b720abc38c807b005e339c01880351b2e011c6ce8077010e072437a83770932176404686970462121481a8ac90ab25ab417b408d966618cc1358fdb0b5608a4117973b17a5021e01a86752ea501ee0238035006201a400a842300f611cc6ca84990dfe1dfc5c98087011901ee0188069002a108c02380350dee01ec24c8b93010e0bd46c5877f011b2e645d740879e9a112c55f83df15623b9c134914d17a501ee0178193013e0a8a03bc1c9055e112a033c2ab1aa9014e2e0815100ee153a023c705006a00c40178047003259dc73f8053013e0dec057837680a700d4382866f00a61a8c023807b1e4d014e01a802f008e00648e5967700621c1433787af00a6019c79385fb016e01ee42b858d0b164c5c7204067805e027c1bd83770dfe032a029c02f008e006407691cb00ce5ab4b3b80310e0a00d4029809f06f60ddc37f899e80a7014c0178047003203b48e580672d5a59dc24b866f0e0a4f1c2258997090a085404f4067808e1c1401783bf297a011c00c80ed2396015c017963919ba04ec01a8ce10cde1c140188e7f19ce108c37f877f175e2b9c22583e127761a9a023c069008e00bc07b403580d2019c01a945b005e01c404f4067806a40b4a2d802f0032034404f405382e63c9a027c499090900d6018802f006a013c0298069002a027c03d85c50b96019c1af835106b61cd434f8c5d2d6e04343c5918d2d5a108c50897290311019e38b8035010e01ec0178069013e02f40338f970cea325a033c7e700a601ec2e58717011a5cdc047806706ce0d5478889a080cf014c03d85c50e2e099c1c4865f0122019a047c717006a021c03d802f00d2027c05e81a0811b00bc38b803500a601a404f807b017a17142e58665011e0232048c66f1031023e15790b2811b56bca3d408786d60d641b283690e7a1dcc33189a10bfe099a03dc0530e2e01ec89a85fd0ac251ea03dc02f006a013c0298069013e00542d7871727fe5ca489a85fd008e00a4ac184cd00de49cc43c8909032e154a029c0690e2e0482027c02f077e1264947802f19b6014c66f84e5006200d40278cdd077e025400a85d92e5244d4667810707ea4fc40a68a1f1c6a17f438b947a80a700c401a802f19b6013c1df8095002a2ff45ff8717017a014c2e58ce7084601ec67286f7011a112c55f8ee7010e22dc07481250702216c1c286710cc255c48c6408d8e2e5ca408383f514c9021e55f8ee727b603a203dc7170cde019e64b82c280a700bc1df8499251d013e01783bf012a1c5c0278cdf0b8a06aa027c02f17fa0efc0f480950e2e06ac0178ce5077e12642e88ce70dee1fb4078404d805e04cc09d8ff719a100d69f18069005e5ca478b816f01f500c6018803380d20052018c4670062011c0388d5d0cea12642dc80331ab640d47e3811e806700bc66b8c271846119c11d8d45005a00c46ae867509320544019954b01921334269906f1a1100ce2a0803108ce01c46ac84990cea121403d86c88063119c24c86751846309c90580bd0fae356c68f823b1a8a0b041768d08805f00bc01896df01c63582018c031011e0134027806f006200d4966813301221a040178d630cd2014c6ae85210066046419687bb068500ce01780531aba013c6b18669009a01bc01880911e920a2401a92cd0b6a019c68f816d24aa00ca033c04d009e01bc01780531aba358c2468669006200d49668133032a40ec48190ec80a7013c0178d63009a01bc0188091003203b4072805700aa1494029890329ea35640c285db13d1014e00c80ed009a013c037802f006202442df80e500ae53b4a58803309a61104684404faa8200c2026c03101225b42019c08f1aad00c60a3802f805e014c02784770066026400a804d080200c4212813b00ce0e1c00084d3028603141ce967706ed019e0298033092e039c017805301320054026840100660dcc1ed804f08ee0f1c0338a3f01ea0762033c04d00a61004018804f08ee00bc04c8015073a0fc4a4c847c8063014c088806700a60134200804f08ee00bc04c801500660fe4149841b0f76036c1c3803102ce470c054839d1c4e405c7b94067874e122a026c04d00a70244017404d805e0f6c1b980330132125c0268b4b01dd0136019953706ee00542e1906706f61dfc7e38053020e000453e402f81c63d440268067005e09641e34067809a4e5c00c802f00662c547a88b771aa2341c6a98d4d1a3a351c293813f13863d64042404d805e0054043811308824e8402b804d0b7e14940338f511aa2351c1308d5280cf044c0188067005e3d4404641139ea2021cb3f8015005e0f1c6a88d4b1a0e) (q (ReplayFast.packedGroup 6 0xc4211806719c20efc0488ce50de62a7c58c83e1016e1aaa021c02f2cd60efa019c02f004a0efc24c9425005e0094673806d19ba337c2d983bf012233943f6849917263384379821904d6076c1818b41095a01c466d82510c222cea012c059043200cc356804306f60fe4012819300f600c4135828d04aa0abc4188b0a80f7010c1bb8033004a0e74356837b00b20fe438f95ab16f21f6431c40258066010c1bb805907f201b4042802d00321254076802502a2170438f82bb04ba0d32021c499008650940184043808600640368033010a0d3c05e80ed09321ab417793cb011e21cc77c8675090a1f5c02b807b2d7a05ea03dc06d006602140218019069e4f2c4398ef910f622f435682ef01da023c10c826b010e0a3424c852500f6365c33a84230196121203dc28d00a2095479b896116161aec35f88ce808712640368033010a1ab410c8b932cd600c41358077051a4f2c43d88bd00f6025400a8043095a023c0578d912c4e362a057c5b5015d023e00a808f006102be5818b6b04aa043a021c6ad0062021c10c826b00862c1c5b88255026101ee0368033010a59ac0188077279621e4484821904d6126433a84850a3e02bc03d8043096a586435340af851a01646b596311b1501ee0368033010a59ac0188077279621cc47b86ad010e123403d894b2542064416482cf1e6e365a03dc06d00660214b35803100ee4f2c439828d09321ab45c9805104a201a400a807b011f023c033407b939e274c4ae86b7241100ce019807b006200b40368059015e0fe4200837708e60aec38387af2d5217040a8902b29260e748e58056815f01ecb35803080f700b4036821905de0a34023806f1b2a367497f807700be21ec45e80692936005203bc151006501b602c8219005e01b400a8077012201ec01880af19ca36546b892ff005a0a341808d9d293622ec43a805f2d5a0524a3b8d16815f01dcb34807b006201dc048849900da005404380af018a031c33a828d005a40d424296ad00ae017c43d8873117a3be406584231b2e09548a8817a81970bf4164817a818f00540188693011e019c81a96ac818b01640178cd9055e00bc02c8cd900f600c403b8091093201b433a8015005e339c211821903b609ac2fd9035090a2e4c66f8057091a1fb42dd82b7032a0c0c58f8ccf15e624ac2aa844d0a8a0de407040af80f600c403b8091010e010c05740b7805e339c6378ce0815f016403d90a501330864135802f19b24b7c54d8b0680f759ac03bc05907f201b43d1802580b20fe41bd8025043200bc018826b013e58ca036c219003201b46338031008e09ac839802506f60a3412a8301055e20c40c98b0a80db016483983f880b301ec14b805900da1c6c03b8497008e3a7c00a9337073a026402b83f10a4e375449b8401070e1ffc4714099829e125c3378373043a40d435184010f5e07fcb61407780da4cdc02c847300da1c6c1bd807b073a01a400a814f00ee01bcb6180c710f2119c484961f283d01de38d837b0ba21f840f3406d80da016424981bc80db01641bb807b00da011c03b801501321004b1c81d681335b0c40e85c10f6e21e41ce89092396524c02b407780b201ec00c8c67073a2074200406d80b20dec03d8297043201b4018826b04aa00cc1bb8031083a00bc0e4814f013e019c4dd406d80b20ddc1bd84730de601ec38f806d073a20740378c67002a048c33a80cc80db01641bb837b08e61bcc03d801901da107c2e1877f00da01bc2e284bd17b901b6b6187b72de621ea02cc499284a01ec0348015029e024424c8297005a0864018841b00be21ec43c88bd115201b403b8c5718b6363c6ca92ff29360bfc6ce86eb0cea01a402c801480ef01b403d802d00d2005414b814f0062017c43c88a910f622f420d809109320e9c1938c4b189e362c03b86750e36016602c806f0ba245a41bf82fa80b3053c2da8249298a1ebcb14805880db01ec0348015052e053c018841b074e00bc036407b805e0efc03d8091acd6011a03dc02f19c201ec38f8097282e00bc5bd407b805e01a400a83a7043200c413581db0516106c0488cdf266e112c580807b00cd02460178ce119ca00c437a81db04d601a424c857300e2336c30880910e36339c5c9844b03b902465838b19166e4dec314947b06aa0d842224077808e36542b984991726112c6cb80670fda2d62036d3370896019c33a95ef15461f5c0c64067806200d402380430d261a7403b8067002a02442398d8f1b2a12642dd8485013212b403685330bb1026604c907704d502460218031006a011c03b8067005e024466f87ed002a16ec1df8499016d024600a8031006a011c021807700ce02440578d8b0fda16ec05bcb93016e4eec4d284ad15b902de5d684ad13e102be03b8031006a011c03380150512021c05b806f0b824edc43d88bd11fe526c12a80af0fda193441c40b7808601dc0188035008e1a4c033801501220a2402e887b10f222f4454949b04aa40d402b94ad015f0aac6a64091802a126425584a7073a16ec04840679b2e3674034802f19ce00541578d73018e019a03bc04300ee006407686930fae01b2048c9e72776267203bc01901da010c3498047005e027c25685fb0fae01bc03b85c1055e024204cc09927762e943228b1681332a643228ad48123112c0c68ac280ef011c0218693005e) (ReplayFast.packedGroup 6 0xe7401783bf00d211ec28f85210a4e5b1c200842508e617445dd96550dda0fe41c3829d0056551a034c02f077e0f6c012806900da10040a8815b0636055c08c83f903460e1a036c0470e4e010c1bd802f077e0144019839d0ba2075c2398669091a1bb45ef89670faa23441fc8923053a1a22034c0470e4e010c1bd802f077e0144019839d06e60f6c03484010ba2075c2398669091a1bb41398bdf15ae259c1e3856725062342034c02f077e0144019839d0a9e240c0348009005a53ec24783c680d300bc99d83be808f0ddc019839d008e10042d987b30a42010c1bd802f077e00943bf8069121652a42a7953507f20c6c1f5811880d30ddc019839d008e10042d987b300860dec37c88ff106a1fac0c982d50cf61c4cabf404786ee010c01783bf00a200cc1ce8047084a149c2db8067278a5d0c2398193080e19a4246845109ca0c8a033c37706f61dfc1ce8015037e0fc47e38b99020e000451d404780660ddc0238713032611cc021837b073a00bc1df85b70efe019c00a8069094e2e4c7e383870002041c0a491c5145205c41fc4069acaa00040838a7d0f122a02033c377073a16dc0c98533013a174cba1816524f6101c9f889192add011e021837b0df200cc1ce8025008e04649e285d3146a11ca023c04700b33f1c1c340478a661be401783bf008e05c41fc80c1238a199c0698472808f00bc14383be808700cc1ce802f077e0dcc3928043008e1004ad4801528163f1c1e38387053600b40a4805f10e63be491480f300ad014e00a802f077e014402b83f10a4e3eca023c02f077e011c00a815100660e74a0583c7053600b402f8879121252142668459007207ea023c725005e0efc0288033073a0274a0b93ed2922101c23982b106ed010e019839d005e0efc1fc940b078e00b402184010a42056c2d88a0480871c9401280432b520462021d40b078e00bc1df83f9053a093c43d8877116222347e3838700020892019c1ed047a00cc239802f077e0dcc00c80ed092a0ddc3778043080217143b08103070e47d408391c50b8600041fc8a7b0fb61c943c3833706f5010e11e803308e60ddc3778669005e0efc00c80ed0f661704021829d05360fe41e38047281e1a12023c01901da00bc1df8921124a242443e949300ae0b44957838680871ecc01783bf02a21bbc33480358596430c7e64033885a00cc00c80ed092a025c1698089036e5ab402b81911e16006c3938725047a0094017916f013600d403785252bce16bc2c7845908b64184266912129622fac481838d06dd00d604b849505a602240db8f0b003643f4393872500c606ec00c85c502061d8420490c523ea117c0c3873313820a842024033812e432404b802f006614a46734033847a01bc0178ce50cd200640768097092a0b4c87e808919b606dc228848900ae01540ae40318932025c16e8089270e1c4c00c8321208210540ba86e4804b44fc0198025078e12640488675009e00c48ab87a5250a202c171904c8063011c0348015004a014c6aa871b078e1264a12802f00ce51ec0188d47083633540a780911aa600d46a786f50cea306c60f804310ca2b1c2e8954b0319010e023802500a6355438d83c709325094033947b008600d46a7826b012204ac02c4067804a014c6aa8069002a0f1c24c9425006200bc66a80471a8e0a440a78091006635343d787d1049201ba02cc71b28f6217c86791551671014e0348015004a0f1c24c9425006200bc66a80471a8e0a4420d814f0122354c0198d4d101a1fb45c9808f08962d62023c043004a01a400a83c70122354c24c9425006200d46a786f5005e335433a804f0a3e00cc6a6848d04d60c045c98d550fda108c2dd80470ef620e44ab895510ea23dca74858500ae0644299944500de05a49578d06808f011c18381d0808f19340e884ad17ed010e0128069002a0f1c0488d530932509401880351a9e09ac33a80331a9a010c18082af1726355449587ed0846271c4f8864d089a0e145074043804a01a400a83c709325094018802f19aa351c0a7841b0522010c04796628087126438d84b2806701a400a8025005e125401983c719aa024433a95ef009e01bc28f94250062010c6a38053008e0d146aa404380d200540128033078e0244af7806f0602010c2e08d5480a700cc0128069002a0f1c0488d53092a509401880351a9e1bd40178cd52bde01bc33a87d72b2a013c28f80bd1a8e0634023841b216a3554164871b00fa35243118ae2808f1edc1488052808701a40178025006633541e395ef002a19d43eb959500ae013c28f809100de325c05e8c1b183e0abc40186a90f5e1f64a49874b1206085c99d8ef9050a0014a7b4033892a15942b74025804a45d401a4025804a4cdc019802d00a2009438d806d00b2086401780670062011c135828d00de010c6d38077002a017c439887d11ee01ec6b6954d1ae22a6c6b586f5091a16d4124809912c64dc43d78b5f11f60b2435c913b00e101ee180802480e34dec59b4043804a1c6c02c804280cf009438d80592cd6010e17983f88067009438d8059005e0bcc66c402580da016410c802f004a0efc66c8ce719ba00cc00c80ed017a01342e08043006209ac0ed842300ce01c403d8a99162e0f2c1f0867505061aa436b885913e901ee01783bf095a59cc5e54071808600640178ce701da)))) (q (q (ReplayFast.packedGroup 6 0x133403787d523e9021e00c80ed0b9600cc92d87d71776138c333806f0b7e134c250851c80d30064076803300d2021cb56805708aa17a4047907920de01bc266961c811f006407680330de201a404396ad00ba21ec45e825710f2242443b888d125e11542f5822d0ea217a43d7805700160e9c047806f23ea1334443852d092a17147f88033070e301c082408f803203b40198b490cd21ec429280912b12591c683408780660064076806916921bc4334800b074e01dc43d887710f2248c45e892f111a2424344868704ae1ebc3a885eb011e01bc3d8959d010e024601581510b7e41a426980ff0a960cac05283fd08ea0cec3b8886e810f00cc33480871a0d023e2e2953080ef0064076803326a24edc02e806f026651dc2e28bbb070e496c19f8fb480d3002c00c80ed00660dec034892510fa4b2c9a88d2926d2344a034c0330de219a434385e906f6002c034806f00ee34a429c81b708b60074ad94077803203b429295f32b1101a601986f10cd21a243d7800b003203b42e2953111ae47d4b5680570306133402e8d1310ee00ac110400b803203b40198495006200bc034807727ea43243758063013e17ec333800b029e017443d89230d121ebc08191f4801701dc00c80ed005e00c4864809f0bf6199c01293f50e521bac0198d6d1ae22d246a38087124a21f49659351001654b46854087806601f6a07868680ef0064076803300de56049db887b124622f403b8d6d1ae211542f490772d6501de019801901da5a2420d8d950df6088c322950680d300640768033006200942d785c50b9601bc0fa80872a160712019c02508ee00cc0349641020101a60348495004a45bc03b870f006600c46b0802f19c6314c628807d051a3544123970480fb00640768069092a00948b780770e1e00cc6298c5108ee00bc671807d10f224240478049262e139c08e8d2b155a0af46a88d850b7e0b0493787ff1a29023e012810080fb009400c80ed00d201dc3878033005e338c6298c5108ee4edc6c2934f057a4dec22b4077804a00cc034803108ee1ca4080806da6b6590498b84290d9a0c4c7d44033806200946b0801901da01a43908d9b084600cc256806d00ee29d465d824080ef01b4019801901da01a424a916f004a1c846cd85c300623584211870b095a11dc03b807d2dd22014047802f004a338c00c80ed006601a425684771f6a5ab4036849522de1c846cd85c30062358421186eb18a6314404880f5020d02465318a2114322a0422583e1101e29fa047c025003212548b78c5318a203d42be407da62a13c455f8ba90a36298a03bc06d006600640768069092a45bc01287211b36170c3758c5318a212fc07a857d020e01042878a1880db00cc00c80ed00d212548b780250e42366c2e1870b095a11dc628882d0caa46bcb20806d066201c47cf845680e30d5c1b183671e8e431a036c025005e338c6298c510a3e14b429a8d850e964b5c3ae906f1a2901a6012801901da4fd46c285bf08ee00bc671834f00623584b8f85cb1b3601a443c88a91212548428880ff24de152c2a38d2b0a3e506a034c02508ee00640178ce31b0a0d3c07680311ac24f2c9db92af1aa253cc021c0ab1a2900ce0128477003203b424a80310966037c09b4031804a00c423b80331c5e364a019c0250062386c0128031283a11da018c043012e43f40218069012e00c43c8806e806300cc0388077006201f40368c5918aa35f46a9829b005a072a03ec071005e3394036c60d008500c6021809709320b5c017813300622ffc5fe8ce505ba3fa4044804500da00540a9814d027633646678cd1036610cc1a0817f0b560372036c04300da2af2018c043012e0bbc01281c702a20c6c0ab81190062316c03dc15f1a2d01de038804305de009403d8077038e05440ad831b02ae04640188c5b1ae24aac68b407b80e200bca9440778066148403880430932025c02882d321f24a9c14f83170cce316c6be82d90126502439380151206428c6ce403380e2010c04b80330f22363a038c06d00660e8c036802f179601a424680850cd201b40218499012e01c46bc86ed085a1c9c6bf87ed062a0c7447c819124ca1b1a038c05108e201a4042806d008610b415887271b2d01b6717804280d3010c16980690086025c392871325420664021809700d21c9495080330746010c04b92a100da01a43928177008601c404b92a100d21c9403b8d790fda00cc036871309322e4cb67804500361394279896517ae3f1c28d810714ed01de03880150fda00cc021806d012e01a439292a10e2612645c996cf008a006c3bf84f312ca2f5c7e3810702122a32038d073008501b6ac2804280d310b4021404784363532021c033073a01a42d88401008e010c20384931ba9010e021812880d301a403684010f760fe4150804708761ebc393804306f600bc1df8033073a075423986ed00e2175c00a815104e60f1c01d82111c0a09c4af18bd1080d01c6432807110d101b603680690f5e011c393804306f600bc1df805100660e742e881d708e619a424686ed12ce2344491807707f20a749f78b65053e02ca03bc0430066011c39381d70ba210ec150950110ca01c69e483ec80db01a43d780470e4e010c1bd8033073a14842938401084a1744a29857b084e005426e8473020e1bb40008a7a80d3011c021837b0066) (ReplayFast.packedGroup 6 0xc40038cd7077e00cc0c7818d00f2002c01bc6f119c9003600c80ed0b7e001c0268541005e00c466b8033004a339c21186fd0f660034032818f00160632006c033005e001c67387b30062335c00c80ed084600342df8541092a009401f8061095a01a455f83dd1dce0f641f089e514fe0a3c1fa851b19aa2f8c01b865d205d01a65d5879d230206743b18b9a80c300fc019802f000e339c3d9803119ae1bf400c80ed084600340268541092a009425c806117621e74987819d173a143c5d74061957e3b9c1f08a890a3614445fa8da3178d00fe019802f000e339c3d9803119ae1bf400c80ed084600342df804d092a009401f84b915d22b1c3ce8abf1dce4f6c9878268807f12b45618adb157e3b9c9ed8f091441003600c80ed0b7e001c026802f0062335c1df803300c201a467381f508461bf43d9806d007e23d44cf800d0e16339201fc02f0062001c66b80330dfa00640768423077e00fc4f590cb0e160f5467290bf001900fe01987b3005e00c40038cd70dfa15041df801907960f8485f8a0919a20624385803e80db26744f383e1140101a608a8061805e001c1df81b9003203b42df804d0a8200c466b80330ae6338437d806119ce172c4fe899d00d228043dc87bb19b24f8400780b500e2279c210806d13fe4f2442289dd14060cf446283fa80e3212421b83cb07b2280c08689e113ba0ffc1d8898480db00bc0038ce10f021dec00c80ed0a8201340308ce70b9616fc01883bf0066335c37d89fd00d228043dd8cd927c2003c05a87b10f7226740dc8bfd17fe105c20c88630ffa01b44ee833d1182234c1c789e107a6273414780ab19a901b606b834106d901a64ce83bf003215cc4268855107e27fc4f38fb514061e043be841b001e063405a83d507ce27844ee9349118a0cf2030c02f0062001c66b803319c21bec1df801901da009440684230f661dfc0fa82f919163354a608728807f00bc0038ce50062335c019801901da2034adc890b12460c64ab480358bd20a3c98d8cd4801f062408383f5144100360178007003203b42e58ce700660efc24a8cd100aa56e4292890329ea01d466d400b805e00c40038cd7077e00cc00c80ed26d2453c66c838d0019001e0198007052a00c4233829b1a8a0a248008fc31932308c613940b048e13f2003c007193600cc00c80ed006200bc0058467013e0ddc864967d0801002e003801901da002c38586eb006600c4007803f1ac619a4030806f02a21ecc01a4061800e00cc01880612512502c6a24061803203b42e280330cd200c443d88771246223434494dd0f5e355c8fa88d7030654c42668d09110e015a01fc007003203b438580630dd600cc24a967d00de171429685fb066201c4333803f10f621e449188bd11521a243d791f511ae3e7c0998049093500fe00c80ed00660094965805d00ae04cc03b8736801f002c019801901da00c46b2800f007e249443e92cb26a2015ca968d18807f125400580630a5a171403880070e160cc46ce80311aca00cc96a87af23ea3e7c62f8aba801f006407680311aca001c3858d9d0dd600cc19a806f276e542c43d8d731246502c7838d550bd200b422d8457003a1334ac48cb10a3e57d402b400b806600640768495006200bc25793f50b5e002c0378151276e21ec43c8923115200fc6b28d9d0de23c1c2f4845b08ae00740148039099a041c68c9589196203fc143851f00ae003c528403f8066006407680312ad259f46b1400b9f4e125425785af27ea002c0038033003203b4018940b007e356c61d8c3f1a96108c07a92892b0641d4687403f800e00cc00c80ed006259f40308c27184603d4684400b9f4e001c00c80ed006235946c48c5f18ba502c07a800b1a320b048e18056800f00cc00c80ed000e00fc034808f011a05449db887b10f2248c484806d0b9612b4043809308e20242049c7b30df24d0485140919f4e021c019801901da00c40178d6518be31746bf86fb00924d6cacf96411a3204740c4828680db001cb3b801901da0234034803f000e00cc01880872e1601b423881f11ab10236034803f000e0234b85806d180902362e58b99007e360c00c80ed0b9636243bf80311ab6108c04784ad000e01a40198fa70df630fc61d8b6d180a02349ad959f2b05023e034803f13d23014019801901da023c01f8007125a021c03489e92cfa131a047c069007e001c496808713d200c4977408780660064076803103c501a601f8007006600640768031005e119c04f84012cfa24b41bb403f800e0064017803f000e171424a806900da12ba034c007003217ec33b9537097a14b42e28495004a4fd403186cf00e2168c20481cf1f3e06c40c181070b8a47d41f4850c801700cc00c80ed1aaa59f46a54007806200cc0038d6304ee19a46af801901da002c68481492b8a24e4a078d4480173f1c00c80ed0062001c6b1803304ee01bc2df81f7000e00c46b180331abe0064076806f02a209cc6a2802f0155001e019801901da00c4017800b074e01a42398c5918aa365437d8087016a4da4b56805700ba21ec43c8923117a22c4484825701d601bc2df8525292649bc3dc87b1099a133c83785e9286619ac43880ab1182354c97f8757000d021e00c80ed006611cc68b830500564d440a4887b10ee21e4491888d11fa22a498c8d9d010e015c051971d20d2)) (q (ReplayFast.packedGroup 6 0xde00c84dd004e00540058033099a109c009c0072d5a015c02e887b10e621dc4588ef9111a00144438d10800b47ac9148013000a012c6894019804e00540058035092e00cc266800700620094017800d0032045c37d80371eca30ec61f804d007e21ec49186870cce013c17384c100b65d046a58c830465016e7ef87a9155900fe266800b0066009c00a80070032045c00686fb006e3d9461f8c3b0062494c02d805d2362343c01495952b02352c970946f0bf200fa026c027002a002c01984cd000e045c00685ef281e352a01fd7090426060201bc015006600340038d812b124edc23d887b24b2248c03e8d4c8033009c01a80070062009401790670bb200dc6218018806f001c013801520ce176400584cd006600d40188025005e3d9461d8018806b009c00a802f0062027c24b84cd001600cc003839d1eca1004648837307b63c5c0358066804f009c49a803507b60dcc01380b1001613741c3813d0ba6133401b837b092e001c1ce8377282a16dc3bf8b8115b1009e01a84cd001600dc1bd803108ce001c1ce802508ee00cc20080270e1e00fc1bb4027806a001c1ce800b00661004af0838709be009423b84cd006e0dec24b80272dca0dda01bc497000e0e740128477006200bc38589712816130c1bb83c7080202849444035806e025401a4037800e00c46ae8c27184602545b48357229a3c5c82094151abe27a46b2877f075e356201ad0411e2e00d44f484a5001600cc00380371b22317462f8b6906ae0134a3a85d309ba2e046978d1926fe081a026cc5d18be001c6c881af094a42f4174800b00663624af08d1909be1364828848505ce057c4a090d4806f001c01a81af094a42f44808007006a27a49f881af094a42f4a0a84cd004a018c02680371b2635e46c584e500c2360c7d7803d1205018662784a5001651d42e984dd170257b4689404d894a002c00385af0b7a16dc0f58c4728ea137426d84d517023444828813d090a156c4094037800e00d44f4800b0066133401b8309004a3014080803fabc22fcc2f485ef281e2ae422d4037a0e600d624b8035207a100201ac00b004a11dc003839d00661334820837717e63c5c2f4802508ee41dc059401f800e00c400f403380620094144803308ee3584800828d1aa100ce1448031052a0a6ca8b8466803f35747b28d5a801f001c6c88f651b11003600380251b1a3d946c2400b800e00bc0068025077e00c45fe800b19ce003c00cd40b09325b1c17384c10e1208cc00f8298801f00bc5e5802f000e0efc0249317229a03e4855400b805e0094671800d19ba00c40038cdf077e13347d7800b120617a4173803d19b60e0c83b8236801b00bc1df8499000e337c5fe8bff004a2d2c80d8c6500d61374833867719a23384242855b20e2339ca0a85b70efe2b6409a811b023202540d78b69217a10d45a6400b805e00c466b800719be00946718bf307ae00bc0188cd7000e337c0128ce3077e20240614007805e1254003800b19ba14b4803802f000e002c66e8bfd17fe0efc9a7800d2816003c01780070016337401280310e524fd2007c02f000e00640058cdd23ea4314019803119ae339437883bf0bf614b45fe8bff0faa1f3482f800f04f600d40c391f3179500d60db9496801f00bc018800719ae0064076800b19ba47d43ea8cd9083600cc1eb85c5001e2d545a8884d173d003e0178031000e335c00c80ed001633748fa87d519b2106c01983d70f5e4314099802510aa21441138b5d0a162db2006c033005e00c40038cd7001633742968495004a3354147800d19c2076c13585ef20c2003c01a91f50faa48341638b04806b00bc00383bf001633745fe8bff269d003e017800700163374296801901da12540188cd719ca3354006906104d6076c019828f0de20efc2fd85c517fa009467383310e52108c0e78b0727762c62006c02f0062001c66b803319aa0a3c00c80ed001633742e28bfd17fe326c67384231f8e333c08380ff0b86298c52693bb2535002e019802f000e2ff41df801901da16fc006800b0f763364007936919a2015429280352962240c01b80391b661c3c672845b29ea336c024931708da5baa01bd6d3001d00d6288800f0ffe00bc00383bf0066002c3dd8cd9001e4da466887af003203b400685cb0b7e0134a58890d115607940ef8417032200fc01a80372d922b3201bc5cb005e001c1df80cf01aa0fbc56b83f30e4209d47d48bca806b0efc5108a6b14f6036438787211796116c7d58fa8801f0064076800d0b9616fc003804d0a8200bc5fe83bf199e041c1fa800f09a63ed492d8a6b0fee5b741889657193629e453e864119c1002e00c80ed001a172c2df8007009a150401783bf0016333c08383f5001e134c53f925b14d612fc99a400b805e001c0188cd7003203b4005841b19b200342df804d077e4da466885250a9e242c4918035046a339201ac02f0062001c66b80330cd21bc401a400b803203b400685cb0b7e001c026802f0062335c1df803300ca01840058ac315b6215411a803715ad019600c80ed0b7e001c026802f199e0fd426994ba80c3003400c80ed0b7e001c0268033005e00c466b83bf26d23344292854f1216248c01f823519ca19a401ac689006a1a1201fc00d000e00bc0188cd7077e00cc37586f1297a3392005c00d003203b42df8541005e) (q (ReplayFast.packedGroup 6 0x11ec003801108c200249f884dd001a150400c800b099a0a54334866d0cd611cc6c78c5918aa345c24c804f09ca00ac01b90350aaa15742ad887310ee21e409e8d2d159e2b4c77c888d01464f3480885b708a610fa01bc00d00120094991958d28ea0462009c00909ba004400680510a82006400584cd000e0094009839d1b1a363c6889073052a1bc40158015029203fcac68fd9127221cc43b88790ea217a4a7a888d115241dc05c971d01764c646a683390549004e009802d800e0044230800927e21374005802508ee366424c907309ca00b400a81070afa00da009c0090032002c00986eb0de21bf423996671b39004e003801108c200249f884dd0016004c239907309ca00540838305006f16e44c18a73095a29c2009c00d00320a5400484dd0022114401280130232174c8398387005648f474584248027003400c82950022121c00484d509b6137422880510392004c2f492370d0e149c492805710fa01749a881332b6a0e1c6058080802700640068295000e004423093f100620094017907708b60074014934710e6520c02b8013058e16e42728b6316c212b44e5403589ca03fc5254013916a0022008c00d001200640038025002635ec6bb82950022005426e8d0d0b72052407f90ff02860d246b3930900ad00460098011080d004e01280130232003400c8025001241cc23b8295001611cc33484931ec21bac1b984dd070e4d4443d89230d0e17a483b80bf0165004e249800d0012006400584cd000e0094009839d1b1a310c6c780490cd21bc414a9317097e13742778d1101f205249a880ff011624e443b82c9111a4dc45a980470175004e00c800d09260024003802509ba135400984771a2a4c5c0a4814309de0c2c02b8d6f02e21fa2009c00909261ddc26a84db09ba0064006800b099a001c14a8035262e4e7c5a98f6720be40d400940358012135426d800d00320dcc053819f00ad00b60048019004a1bac37b84af0ba2366a006c02f077e0024012800d003d00468398008801b001c0178cdf0b7207240058ce5091a00241df849917fa137426a8ccf07ea041c0068cdb262e138c277891706ae0d9c6688b850a6640d413e968c801b002401783bf0932002c672800719be118427293f114e217446738b930fda29da004c019001613340038025005e01bc0068ce317fe2ff466f8ce5005a00542da825f19b200246678011120652c401a4011801a00bc0048ccf00163394266806f004a338c00c802d002a001c66f85b504be33645fe8bff0022446401accd1073e03d4670819b16f50026017800d00163394266806f004a338c0168015000e337c2da8521029a152c481890700222234834800380060024a7d402d805e002c0068ce5000e337c246806f0a4200640128ce30de219a41df84cd012a16c45df8cd9005a333c01a8cd102c6003a01ac007005e337c2d88521077e01540a0854b0296240c9c88cda805b00bc1df8095093233940038cdf004a338c013818519a2336c02a91b702c2339c238897119c10036005806f000e009400681510636056c08c8021004e0f6c1b983f9073e03d40414027812a575c0af839b185d0086012806f02a2046418d8133004e2cc4007cf0d034a00849d4400d806a0064016800d0de20a54005806f0cd2005402e887b12461a1c2f488791212001c2668f651faa35ac6228c41045a1ee43d8967d001e16fcac4926f0a3e522c29190771a9a09cc2f68d8b0e561c84956839b11b2041c688832901fe297a006c019002a002c03784cd000e00c4012802f1b1a003429085b529e60a3496880431aa100b6005806f003213340038025005a363488f890d10fa4f2c6a8940b1c0a0402016c019052a00d4005806f099a00b402f88791212447c14a805f10f624bc37886691f9a1ecc439935d00a2001c1ce8d6b1b22126404a897113d2362c6bb826d2d7e53d46a682c9294e522a016c035001601bc0288007001200b40158037073a34446a68095030a502c1d140378cd21334246926a806b002c0378019099a001c0128d9908e6363c14a8f650232025401a911f2bc2243468b887d030a4f2c6be8d53281605e201ac473012a316c0178ce500de055c03d831a804f00bc1df8157070d006600584cd000e00c40128d5d1ac2358c334848d003201bc01a803108ce1264611802f19ae309c012802702660544662815b023202a401c8d57012a3c340d28397008a08140da4035800e00c46ae848d004a3584334802f19ae0c6c013c02f0062335c02880071aba49ac00480c8803300c423380250032007e8398118803300c426e8d0908ce12640058d63005e335c0038d5d039203fc0a48107003217442b18b93245a359200cc4dd0392041c017803119ae34240a480ff000e35742dc84d509b6119c24c8c23184e28842ae82428017133400380310016009c00a8497003235746138c230b72007c26e806b17022d2c083820b1a1203fc510401f802a00cc00f4019804e005424b800b000e00c400c84dd006e00d43859067281615542428677007e406c6038c432c2232240a18c0c807f0d641b482670cc500de01384dd020e005424b800b000e00946288c531b1a34542be8b81169616e40a48a20806b00d4b15800b0032009c00a8035006600dc01f96ad00ae017443988f70f36001c7438c372402311a01fc4270031) (ReplayFast.packedGroup 6 0x2c00285d10062000c003839d005e00641c38009002a027c08385b900022612004c00b000a1744001800924f6080c0178003077e009423b803108ce0a54991887b1246002400640058006100400c8003000a0e1a005c00300160fe401284770062119c1bb86fd005e0024003800f08e6064c00880130802174c00a809f054602b422c93d90849004e001802508ee19a401884670dfa00bc1df8295001247e40094011800e000c1ce800f08e612340c98377005e0efc01284770062119c14a80510022005c20085210f660c3c91240178022001c001839d001e11cc246802508ee19a40c9800b07f200c423383770dfa00bc1df829500a2002411f896b24fe05c40be80528023001c001839d0b6e0dda007c00306ee001c1ce85b700060ddc007837b2d8e009423b803108ce00bc1df8295000e0e74004801100320e1caf0877f080214bc5cc8bc3179a14447708a7c8023000c1bb96c70a3e00bc1df802508ee00c423382950012004420087b31e5e004eb6983868023000c1bb800f000e109c2e98066801f000cb63851f005e0efc01284770062119c14a80090e165b4c83383870b5e130ca9184008017009400184770062119c1bb86fd005e0efc14a8009074e10743da800b0cd211cc007837b0e165b4c833940b070e16bc1638155044d003e316800306ee009423b87b50062119c37e802f077e0a540048019070e227443d89230d1a17a47df80b28017000c003839d005e0efc01284770f6a00c423382950dfa1a2449089092952100473e8058800b000c01783bf004a11dc003839d006240c42334003801200bc00581c3002204cc0178005001633740018025029a050408c800f19a10046017800b000a3374003801119ca004ca05810a802700bc0128ce30062335c0038cdf00123354147845708b217a401c8f07199e574c4904011805e001400380250062000ca6082e70012004402488eb04550046005802f0022000ca6082e7004a338c0028cdd0062335c0038cdf17fa2ffc66d84e5007a240cb5192b919ce333cb63812f0e1e51fc670826b03b61bec591401185ce00bc002800b19ba001c66f8521093202547dc8fcb0112336c0118191034a46442d885d519a20e34a7189108017002c002801100de005c009801b000e363c14a800908b200e4af08d1680370a54004845708b217a401492111e0d004e002806f00060e9c012815100260c6a00bc0090062358c00b8d5f0036351413996d30041006e0048fc0802f00c40038d5d00de00249338d4508b20a6c01c801e80231264004800705ce5b1c0088fb91f963c5c17482c50036008c820845f1f0a4dd2008c00329820b9c0028009000e00c4012802f0456025400a802f0062001c00480052d8e4e34173867b2c561264833870b025e16bc2ec84570dc62404ac1971b0ca6212c0c4812d1aba01fc6ad400b80125b4c01280051b0a345400380252c41000e0028007004a004404280170016000c6c680192bc23452001c0850012000cb6980071ad6002caf08d0a8007002c04280310032007400186f1003f578468440038f7619a49ae86890006247200ec0070062357468886f12ed1006600496d2802f02140038031004a00bc6718bff19be335c66c866907ae1bc4b448fd3124204644848095002e16c466794ed02be3342009c021004e0462008c00900620094017801300223662009c0050012001c0188025005e00440378d8f1ae233942908459005209bc2d785b527460462008c2e72d8e403c09396832155002e018802529e63f0c6b04005804a002c00c8fc7000a004c008800b004a007c6818d0b000e34440188d092cc24b2a002c0130022002c24c8009000e00c40178fc71a1234446819073002a0514965887b10e621e44588ef911525204a56838d1a32174482c87d5000a20942b44013801600bc6e8401180161264004802f084e14cc830801d00260044016802b038500b600480312da63422015c499206a199c004802b124a21f45a293468057501c343401d804a00667e38d1480230024018802f23ce006414a8fc3184e004200cc009006200bc5ff8cd700220f5a005c00b000e00c40178019003a335c1eb828f19aa502ca60810a803b00bc8f3803100660a5414d8d4528162d4c27e4019801200c4012802f19c635841468fc11aa1002e0038025005e002c6718d8d003234ac7f7801e8033001c012800b1b1a314c62880311ac200bc6718499001251d4299801520c205242dc90ff1ade0046a18875f1169002e24c8009001651d42139035002a199c00881490026501c49c40138062004c6b182770dde1c52009c6f10dfa1bec6ce95111b2900460058427006200bc66b8ce50de2001c0178cdf28ea005405a80090062009408383f50b720044020850f08b2286400e803b13aa22d466a8cd9058e276a008c0090da602d4a3a8107005e001c66f8bfd17fe126481a867f0a66418400a80090062009466d90af081a01cc01a905f058e1f6ca18400b801641cc0178cd1000e337c05a8015028a050a005d32310f621cc4918ef90016004400480311a5a003468f401181464c8c4398ef910f6248c012801123d6007a008c009000e00c46ae8d8f001b501c783400b827a1264803851f001640444a391788017009402b801e8013001c0128009005a3632004c0130cce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37521 : (runProg 6 (evenMask 217) (s37521,get4 s37521 0) p37521).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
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
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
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
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h4 h8 h36 h38 h44 h68 h85 h98 h102 h104 h108
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s37521 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3257,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z822,(R Z4887 u8 8),Z822,Z822⟩,⟨(R u27 Z1572 27),(R (R Z5958 u4 4) u68 68),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u98 Z2581 98),Z7089,(R u98 Z2581 98),(R u98 Z2581 98)⟩⟩,⟨⟨Z346,Z3384,Z346,Z346⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5041,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1896 101),Z6166,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2753,Z7425,Z2753,Z2753⟩⟩,⟨⟨Z592,Z3733,Z592,Z592⟩,⟨Z1229,Z5316,Z1229,Z1229⟩,⟨(R u44 Z2230 44),(R (R Z6747 u4 4) u68 68),(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z2886⟩,⟨⟨Z715,(R Z4742 u8 8),Z715,Z715⟩,⟨(R u91 Z1425 91),Z5578,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2403,(R (R Z6869 u4 4) u68 68),Z2403,Z2403⟩,(R u44 Z3072 44)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3274,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z905,Z4914,Z905,Z905⟩,⟨Z1623,(R (R Z5981 u4 4) u68 68),Z1623,Z1623⟩,⟨Z2639,Z7168,Z2639,Z2639⟩⟩,⟨⟨Z406,Z3463,Z406,Z406⟩,⟨(R u85 Z1123 85),Z5085,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 Z1998 101),Z6333,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2797,Z7516,Z2797,Z2797⟩⟩,⟨⟨Z648,Z3814,Z648,Z648⟩,⟨Z1251,Z5386,Z1251,Z1251⟩,⟨(R u37 Z2278 37),(R (R Z6768 u4 4) u68 68),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u104 Z2902 104)⟩,⟨⟨Z749,(R Z4765 u8 8),Z749,Z749⟩,⟨(R u85 Z1487 85),Z5725,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2427,Z6902,Z2427,Z2427⟩,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3293,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u27 Z941 27),Z4947,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1650,(R (R Z6009 u4 4) u68 68),Z1650,Z1650⟩,⟨(R u36 Z2661 36),Z7242,(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨Z486,Z3563,Z486,Z486⟩,⟨Z1139,Z5140,Z1139,Z1139⟩,⟨(R u121 Z2096 121),Z6518,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2827,Z7721,Z2827,Z2827⟩⟩,⟨⟨Z678,Z3866,Z678,Z678⟩,⟨Z1345,Z5414,Z1345,Z1345⟩,⟨Z2329,(R (R Z6791 u4 4) u68 68),Z2329,Z2329⟩,(R u121 Z2940 121)⟩,⟨⟨Z773,(R Z4793 u8 8),Z773,Z773⟩,⟨Z1518,Z5798,Z1518,Z1518⟩,⟨Z2451,Z6940,Z2451,Z2451⟩,Z3187⟩⟩,⟨⟨⟨Z287,Z3312,Z287,Z287⟩,⟨Z1026,Z5004,Z1026,Z1026⟩,⟨Z1765,Z6046,Z1765,Z1765⟩,⟨(R Z2696 u100 100),Z7317,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z508,Z3604,Z508,Z508⟩,⟨(R u85 Z1187 85),Z5180,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R Z2166 u108 108),(R (R Z6727 u4 4) u68 68),(R Z2166 u108 108),(R Z2166 u108 108)⟩,Z2854⟩,⟨⟨Z699,Z4255,Z699,Z699⟩,⟨(R u91 Z1387 91),Z5481,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2367,(R (R Z6826 u4 4) u68 68),Z2367,Z2367⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z801 u8 8),(R Z4842 u8 8),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1542,Z5849,Z1542,Z1542⟩,⟨(R u121 Z2523 121),Z7031,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3206⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3262,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z826,(R Z4899 u8 8),Z826,Z826⟩,⟨(R u91 Z1586 91),(R (R Z5963 u4 4) u68 68),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u98 Z2586 98),Z7114,(R u98 Z2586 98),(R u98 Z2586 98)⟩⟩,⟨⟨(R Z350 u69 69),Z3412,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1095,Z5052,Z1095,Z1095⟩,⟨(R u37 Z1970 37),Z6234,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2777 u38 38),Z7441,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z614 u108 108),Z3746,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1234,Z5324,Z1234,Z1234⟩,⟨(R u44 (R u36 Z2234 36) 44),(R (R Z6752 u4 4) u68 68),(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,Z2890⟩,⟨⟨Z719,(R Z4747 u8 8),Z719,Z719⟩,⟨(R u91 Z1429 91),Z5604,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2408,(R (R Z6873 u4 4) u68 68),Z2408,Z2408⟩,Z3100⟩⟩,⟨⟨⟨Z35,Z3278,Z35,Z35⟩,⟨Z910,Z4920,Z910,Z910⟩,⟨Z1631,(R (R Z5985 u4 4) u68 68),Z1631,Z1631⟩,⟨Z2645,Z7182,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z437 65),Z3472,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u85 Z1127 85),Z5099,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u104 Z2046 104),Z6340,(R u104 Z2046 104),(R u104 Z2046 104)⟩,⟨(R Z2804 u102 102),Z7552,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R Z665 u69 69),Z3820,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5399,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2296 37),(R (R Z6775 u4 4) u68 68),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z2907⟩,⟨⟨Z754,(R Z4770 u8 8),Z754,Z754⟩,⟨Z1501,Z5735,Z1501,Z1501⟩,⟨Z2432,Z6915,Z2432,Z2432⟩,(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3299,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z973 91),Z4957,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1655,(R (R Z6013 u4 4) u68 68),Z1655,Z1655⟩,⟨Z2665,Z7281,Z2665,Z2665⟩⟩,⟨⟨Z495,Z3570,Z495,Z495⟩,⟨Z1148,Z5145,Z1148,Z1148⟩,⟨(R u121 Z2109 121),Z6692,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2831,Z7791,Z2831,Z2831⟩⟩,⟨⟨Z682,Z3880,Z682,Z682⟩,⟨Z1356,Z5426,Z1356,Z1356⟩,⟨(R Z2350 u38 38),(R (R Z6797 u4 4) u68 68),(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u121 Z2944 121)⟩,⟨⟨Z777,(R Z4802 u8 8),Z777,Z777⟩,⟨Z1527,Z5815,Z1527,Z1527⟩,⟨Z2465,Z6971,Z2465,Z2465⟩,Z3194⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),Z3316,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨Z1037,Z5021,Z1037,Z1037⟩,⟨(R (R Z1813 u97 97) u100 100),Z6068,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u37 Z2703 37),Z7347,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z512,Z3616,Z512,Z512⟩,⟨Z1193,Z5188,Z1193,Z1193⟩,⟨Z2209,(R (R Z6731 u4 4) u68 68),Z2209,Z2209⟩,Z2858⟩,⟨⟨Z703,Z4667,Z703,Z703⟩,⟨(R u91 Z1391 91),Z5492,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2376 u102 102),(R (R Z6833 u4 4) u68 68),(R Z2376 u102 102),(R Z2376 u102 102)⟩,(R u121 Z2981 121)⟩,⟨⟨Z806,(R Z4854 u8 8),Z806,Z806⟩,⟨Z1546,Z5853,Z1546,Z1546⟩,⟨Z2541,Z7037,Z2541,Z2541⟩,Z3210⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3266,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z4903 u8 8),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1596 91),(R (R Z5969 u4 4) u68 68),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2600,Z7139,Z2600,Z2600⟩⟩,⟨⟨(R u104 Z383 104),Z3420,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1109,Z5066,Z1109,Z1109⟩,⟨(R u37 Z1974 37),Z6250,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2781,Z7476,Z2781,Z2781⟩⟩,⟨⟨Z618,Z3752,Z618,Z618⟩,⟨Z1242,Z5345,Z1242,Z1242⟩,⟨(R u44 (R u36 Z2238 36) 44),(R (R Z6759 u4 4) u68 68),(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,Z2894⟩,⟨⟨Z724,(R Z4751 u8 8),Z724,Z724⟩,⟨Z1470,Z5647,Z1470,Z1470⟩,⟨Z2413,(R (R Z6877 u4 4) u68 68),Z2413,Z2413⟩,Z3105⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3283,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z922,Z4926,Z922,Z922⟩,⟨Z1641,(R (R Z5993 u4 4) u68 68),Z1641,Z1641⟩,⟨Z2651,Z7190,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z450 65),Z3495,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1131 85),Z5111,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u104 (R (R Z2059 u100 100) u102 102) 104),Z6378,(R u104 (R (R Z2059 u100 100) u102 102) 104),(R u104 (R (R Z2059 u100 100) u102 102) 104)⟩,⟨Z2811,Z7654,Z2811,Z2811⟩⟩,⟨⟨(R Z670 u69 69),Z3830,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5403,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2310 101),(R (R Z6779 u4 4) u68 68),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z2932 121)⟩,⟨⟨Z759,(R Z4776 u8 8),Z759,Z759⟩,⟨Z1507,Z5748,Z1507,Z1507⟩,⟨(R u44 Z2436 44),Z6923,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3166⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3303,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z982 91),Z4962,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6018 u4 4) u68 68),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2675,Z7290,Z2675,Z2675⟩⟩,⟨⟨Z499,Z3577,Z499,Z499⟩,⟨(R u85 Z1176 85),Z5168,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u44 Z2129 44),(R (R Z6715 u4 4) u68 68),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2837,Z7836,Z2837,Z2837⟩⟩,⟨⟨Z686,Z3885,Z686,Z686⟩,⟨(R u91 Z1378 91),Z5455,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2354 u38 38),(R (R Z6803 u4 4) u68 68),(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u57 Z2951 57)⟩,⟨⟨Z783,(R Z4809 u8 8),Z783,Z783⟩,⟨Z1533,Z5828,Z1533,Z1533⟩,⟨(R u104 Z2475 104),Z7004,(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3198⟩⟩,⟨⟨⟨(R Z322 u8 8),Z3341,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1041 u68 68),Z5029,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z6110,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u101 Z2732 101),Z7390,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u91 Z548 91),Z3654,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1203,Z5192,Z1203,Z1203⟩,⟨(R Z2220 u108 108),(R (R Z6736 u4 4) u68 68),(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z2863⟩,⟨⟨Z707,Z4727,Z707,Z707⟩,⟨(R u27 Z1397 27),Z5505,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2381 u102 102),(R (R Z6837 u4 4) u68 68),(R Z2381 u102 102),(R Z2381 u102 102)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z810,(R Z4858 u8 8),Z810,Z810⟩,⟨Z1550,Z5864,Z1550,Z1550⟩,⟨Z2568,Z7048,Z2568,Z2568⟩,Z3234⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3270,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z883,Z4907,Z883,Z883⟩,⟨Z1614,(R (R Z5973 u4 4) u68 68),Z1614,Z1614⟩,⟨Z2623,Z7160,Z2623,Z2623⟩⟩,⟨⟨(R u104 Z394 104),Z3446,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1113,Z5081,Z1113,Z1113⟩,⟨(R u104 (R u101 Z1988 101) 104),Z6296,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨Z2788,Z7485,Z2788,Z2788⟩⟩,⟨⟨Z642,Z3763,Z642,Z642⟩,⟨Z1247,Z5369,Z1247,Z1247⟩,⟨(R u44 Z2242 44),(R (R Z6763 u4 4) u68 68),(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z2898⟩,⟨⟨Z732,(R Z4759 u8 8),Z732,Z732⟩,⟨Z1477,Z5703,Z1477,Z1477⟩,⟨Z2418,(R (R Z6881 u4 4) u68 68),Z2418,Z2418⟩,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3289,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z930,Z4933,Z930,Z930⟩,⟨Z1646,(R (R Z6005 u4 4) u68 68),Z1646,Z1646⟩,⟨(R u36 Z2657 36),Z7206,(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨Z481,Z3545,Z481,Z481⟩,⟨Z1135,Z5120,Z1135,Z1135⟩,⟨(R u57 Z2070 57),Z6478,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2819,Z7678,Z2819,Z2819⟩⟩,⟨⟨Z674,Z3854,Z674,Z674⟩,⟨Z1324,Z5409,Z1324,Z1324⟩,⟨(R u101 Z2317 101),(R (R Z6787 u4 4) u68 68),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z2936 121)⟩,⟨⟨Z768,(R Z4783 u8 8),Z768,Z768⟩,⟨Z1511,Z5752,Z1511,Z1511⟩,⟨(R u44 Z2442 44),Z6930,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3175⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3308,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1011,Z4984,Z1011,Z1011⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R Z6023 u4 4) u68 68),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102)⟩,⟨Z2686,Z7301,Z2686,Z2686⟩⟩,⟨⟨Z503,Z3596,Z503,Z503⟩,⟨Z1182,Z5175,Z1182,Z1182⟩,⟨(R u98 Z2152 98),(R (R Z6720 u4 4) u68 68),(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨Z2843,Z7844,Z2843,Z2843⟩⟩,⟨⟨Z690,Z3891,Z690,Z690⟩,⟨(R u91 Z1382 91),Z5463,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2359,(R (R Z6820 u4 4) u68 68),Z2359,Z2359⟩,(R u121 Z2973 121)⟩,⟨⟨Z793,(R Z4815 u8 8),Z793,Z793⟩,⟨Z1538,Z5840,Z1538,Z1538⟩,⟨(R Z2484 u108 108),Z7024,(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3202⟩⟩,⟨⟨⟨Z331,Z3376,Z331,Z331⟩,⟨(R u85 Z1073 85),Z5036,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u37 Z1883 37),Z6150,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u101 Z2740 101),Z7400,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u91 Z557 91),Z3668,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1219,Z5290,Z1219,Z1219⟩,⟨(R u44 Z2226 44),(R (R Z6743 u4 4) u68 68),(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z2870⟩,⟨⟨Z711,(R Z4736 u8 8),Z711,Z711⟩,⟨(R u91 Z1421 91),Z5559,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2389,(R (R Z6852 u4 4) u68 68),Z2389,Z2389⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z817,(R Z4880 u8 8),Z817,Z817⟩,⟨(R u27 Z1559 27),Z5871,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u98 Z2577 98),Z7065,(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3258,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z823,(R Z4888 u8 8),Z823,Z823⟩,⟨(R u91 Z1580 91),(R (R Z5960 u4 4) u68 68),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u98 Z2583 98),Z7109,(R u98 Z2583 98),(R u98 Z2583 98)⟩⟩,⟨⟨(R Z347 u69 69),Z3386,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5043,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1901 101),Z6170,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2758,Z7429,Z2758,Z2758⟩⟩,⟨⟨Z603,Z3742,Z603,Z603⟩,⟨Z1230,Z5320,Z1230,Z1230⟩,⟨(R u44 (R u36 Z2231 36) 44),(R (R Z6748 u4 4) u68 68),(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,Z2887⟩,⟨⟨Z716,(R Z4743 u8 8),Z716,Z716⟩,⟨(R u91 Z1426 91),Z5581,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2404,(R (R Z6870 u4 4) u68 68),Z2404,Z2404⟩,Z3074⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3275,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z906,Z4917,Z906,Z906⟩,⟨Z1626,(R (R Z5982 u4 4) u68 68),Z1626,Z1626⟩,⟨Z2641,Z7173,Z2641,Z2641⟩⟩,⟨⟨(R u1 Z411 1),Z3465,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u85 Z1124 85),Z5091,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1999 101),Z6334,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2800 u102 102),Z7519,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z654,Z3816,Z654,Z654⟩,⟨Z1252,Z5393,Z1252,Z1252⟩,⟨(R u37 Z2281 37),(R (R Z6770 u4 4) u68 68),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z2903⟩,⟨⟨Z751,(R Z4766 u8 8),Z751,Z751⟩,⟨(R u85 Z1493 85),Z5729,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2429,Z6906,Z2429,Z2429⟩,(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3294,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u27 Z945 27),Z4949,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1652,(R (R Z6010 u4 4) u68 68),Z1652,Z1652⟩,⟨Z2662,Z7246,Z2662,Z2662⟩⟩,⟨⟨Z488,Z3564,Z488,Z488⟩,⟨Z1140,Z5141,Z1140,Z1140⟩,⟨(R u121 Z2100 121),Z6666,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2828,Z7785,Z2828,Z2828⟩⟩,⟨⟨Z679,Z3868,Z679,Z679⟩,⟨Z1347,Z5415,Z1347,Z1347⟩,⟨Z2339,(R (R Z6792 u4 4) u68 68),Z2339,Z2339⟩,(R u121 Z2941 121)⟩,⟨⟨Z774,(R Z4795 u8 8),Z774,Z774⟩,⟨Z1520,Z5799,Z1520,Z1520⟩,⟨(R u44 Z2454 44),Z6947,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3188⟩⟩,⟨⟨⟨Z290,Z3313,Z290,Z290⟩,⟨Z1028,Z5005,Z1028,Z1028⟩,⟨Z1791,Z6054,Z1791,Z1791⟩,⟨(R Z2698 u100 100),Z7338,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨Z509,Z3613,Z509,Z509⟩,⟨(R u85 Z1188 85),Z5183,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2170,(R (R Z6728 u4 4) u68 68),Z2170,Z2170⟩,Z2855⟩,⟨⟨Z700,Z4299,Z700,Z700⟩,⟨(R u91 Z1388 91),Z5484,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2368,(R (R Z6827 u4 4) u68 68),Z2368,Z2368⟩,(R u121 Z2978 121)⟩,⟨⟨(R Z802 u8 8),(R Z4846 u8 8),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1543,Z5850,Z1543,Z1543⟩,⟨(R u121 Z2525 121),Z7033,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3207⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3263,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z827,(R Z4900 u8 8),Z827,Z827⟩,⟨(R u91 Z1590 91),(R (R Z5964 u4 4) u68 68),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u98 Z2587 98),Z7115,(R u98 Z2587 98),(R u98 Z2587 98)⟩⟩,⟨⟨(R Z352 u69 69),Z3413,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1106,Z5053,Z1106,Z1106⟩,⟨(R u37 Z1971 37),Z6238,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2778 u38 38),Z7442,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z3747,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨Z1235,Z5326,Z1235,Z1235⟩,⟨(R u44 Z2235 44),(R (R Z6753 u4 4) u68 68),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u104 Z2891 104)⟩,⟨⟨Z720,(R Z4748 u8 8),Z720,Z720⟩,⟨(R u91 Z1430 91),Z5628,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2409,(R (R Z6874 u4 4) u68 68),Z2409,Z2409⟩,(R Z3101 u108 108)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3279,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z918,Z4921,Z918,Z918⟩,⟨Z1634,(R (R Z5986 u4 4) u68 68),Z1634,Z1634⟩,⟨Z2646,Z7185,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z441 65),Z3475,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u85 Z1128 85),Z5101,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u104 Z2047 104),Z6348,(R u104 Z2047 104),(R u104 Z2047 104)⟩,⟨(R Z2805 u102 102),Z7555,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R Z666 u69 69),Z3822,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5400,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2299,(R (R Z6776 u4 4) u68 68),Z2299,Z2299⟩,(R u57 Z2929 57)⟩,⟨⟨Z755,(R Z4771 u8 8),Z755,Z755⟩,⟨Z1503,Z5736,Z1503,Z1503⟩,⟨Z2433,Z6916,Z2433,Z2433⟩,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3300,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z977 91),Z4958,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1656,(R (R Z6014 u4 4) u68 68),Z1656,Z1656⟩,⟨(R u36 Z2666 36),Z7282,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨Z496,Z3572,Z496,Z496⟩,⟨Z1158,Z5146,Z1158,Z1158⟩,⟨(R Z2112 u97 97),Z6698,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨Z2832,Z7793,Z2832,Z2832⟩⟩,⟨⟨Z683,Z3881,Z683,Z683⟩,⟨Z1357,Z5428,Z1357,Z1357⟩,⟨(R Z2351 u38 38),(R (R Z6800 u4 4) u68 68),(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u121 Z2945 121)⟩,⟨⟨Z778,(R Z4805 u8 8),Z778,Z778⟩,⟨Z1529,Z5819,Z1529,Z1529⟩,⟨(R u104 Z2469 104),Z6986,(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3195⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z3317,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R Z1038 u68 68),Z5022,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R (R Z1814 u97 97) u100 100),Z6082,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u37 Z2706 37),Z7386,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u91 Z541 91),Z3620,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1194,Z5189,Z1194,Z1194⟩,⟨Z2214,(R (R Z6732 u4 4) u68 68),Z2214,Z2214⟩,Z2859⟩,⟨⟨Z704,Z4671,Z704,Z704⟩,⟨(R u91 Z1392 91),Z5493,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2377 u102 102),(R (R Z6834 u4 4) u68 68),(R Z2377 u102 102),(R Z2377 u102 102)⟩,(R u121 Z2982 121)⟩,⟨⟨Z807,(R Z4855 u8 8),Z807,Z807⟩,⟨Z1547,Z5854,Z1547,Z1547⟩,⟨Z2542,Z7038,Z2542,Z2542⟩,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3267,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z866 65),Z4904,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1597 91),(R (R Z5970 u4 4) u68 68),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2613,Z7143,Z2613,Z2613⟩⟩,⟨⟨Z387,Z3441,Z387,Z387⟩,⟨Z1110,Z5073,Z1110,Z1110⟩,⟨(R u104 (R u101 Z1985 101) 104),Z6270,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2783,Z7477,Z2783,Z2783⟩⟩,⟨⟨Z621,Z3754,Z621,Z621⟩,⟨Z1243,Z5350,Z1243,Z1243⟩,⟨(R u44 Z2239 44),(R (R Z6760 u4 4) u68 68),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u104 Z2895 104)⟩,⟨⟨Z726,(R Z4752 u8 8),Z726,Z726⟩,⟨(R Z1472 u21 21),Z5648,(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨Z2414,(R (R Z6878 u4 4) u68 68),Z2414,Z2414⟩,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3284,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z924,Z4928,Z924,Z924⟩,⟨Z1643,(R (R Z5994 u4 4) u68 68),Z1643,Z1643⟩,⟨(R u36 Z2653 36),Z7191,(R u36 Z2653 36),(R u36 Z2653 36)⟩⟩,⟨⟨Z455,Z3496,Z455,Z455⟩,⟨Z1132,Z5115,Z1132,Z1132⟩,⟨(R u104 (R (R Z2060 u100 100) u102 102) 104),Z6390,(R u104 (R (R Z2060 u100 100) u102 102) 104),(R u104 (R (R Z2060 u100 100) u102 102) 104)⟩,⟨Z2813,Z7655,Z2813,Z2813⟩⟩,⟨⟨Z671,Z3833,Z671,Z671⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5404,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2311 101),(R (R Z6781 u4 4) u68 68),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z2933 121)⟩,⟨⟨Z761,(R Z4777 u8 8),Z761,Z761⟩,⟨Z1508,Z5749,Z1508,Z1508⟩,⟨Z2438,Z6926,Z2438,Z2438⟩,Z3172⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3304,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z989,Z4963,Z989,Z989⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6020 u4 4) u68 68),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2677,Z7292,Z2677,Z2677⟩⟩,⟨⟨Z500,Z3589,Z500,Z500⟩,⟨(R u85 Z1177 85),Z5170,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u44 Z2130 44),(R (R Z6716 u4 4) u68 68),(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨Z2839,Z7838,Z2839,Z2839⟩⟩,⟨⟨Z687,Z3886,Z687,Z687⟩,⟨(R u91 Z1379 91),Z5457,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2355 u38 38),(R (R Z6804 u4 4) u68 68),(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u57 Z2953 57)⟩,⟨⟨Z784,(R Z4812 u8 8),Z784,Z784⟩,⟨Z1534,Z5832,Z1534,Z1534⟩,⟨(R u104 Z2476 104),Z7005,(R u104 Z2476 104),(R u104 Z2476 104)⟩,Z3199⟩⟩,⟨⟨⟨(R Z323 u8 8),Z3372,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 Z1069 85),Z5032,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R (R u36 (R (R Z1841 u4 4) u34 34) 36) u40 40),Z6114,(R (R u36 (R (R Z1841 u4 4) u34 34) 36) u40 40),(R (R u36 (R (R Z1841 u4 4) u34 34) 36) u40 40)⟩,⟨(R u101 Z2734 101),Z7391,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u91 Z550 91),Z3661,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1206,Z5207,Z1206,Z1206⟩,⟨(R Z2221 u108 108),(R (R Z6737 u4 4) u68 68),(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z2864⟩,⟨⟨Z708,(R Z4733 u8 8),Z708,Z708⟩,⟨(R u27 Z1398 27),Z5506,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2382,(R (R Z6838 u4 4) u68 68),Z2382,Z2382⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z811,(R Z4875 u8 8),Z811,Z811⟩,⟨Z1552,Z5865,Z1552,Z1552⟩,⟨(R u98 Z2570 98),Z7051,(R u98 Z2570 98),(R u98 Z2570 98)⟩,Z3237⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3271,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z898,Z4908,Z898,Z898⟩,⟨Z1620,(R (R Z5974 u4 4) u68 68),Z1620,Z1620⟩,⟨Z2626,Z7162,Z2626,Z2626⟩⟩,⟨⟨(R u104 Z395 104),Z3447,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1114,Z5082,Z1114,Z1114⟩,⟨(R u101 Z1995 101),Z6306,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2790,Z7506,Z2790,Z2790⟩⟩,⟨⟨Z643,Z3789,Z643,Z643⟩,⟨Z1248,Z5370,Z1248,Z1248⟩,⟨(R u44 (R u36 Z2243 36) 44),(R (R Z6764 u4 4) u68 68),(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,(R u104 Z2899 104)⟩,⟨⟨Z733,(R Z4760 u8 8),Z733,Z733⟩,⟨(R u85 Z1481 85),Z5718,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2420,(R (R Z6882 u4 4) u68 68),Z2420,Z2420⟩,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3290,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z932,Z4934,Z932,Z932⟩,⟨Z1647,(R (R Z6006 u4 4) u68 68),Z1647,Z1647⟩,⟨Z2658,Z7209,Z2658,Z2658⟩⟩,⟨⟨Z482,Z3546,Z482,Z482⟩,⟨Z1136,Z5125,Z1136,Z1136⟩,⟨(R u57 Z2083 57),Z6482,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨Z2821,Z7679,Z2821,Z2821⟩⟩,⟨⟨Z675,Z3858,Z675,Z675⟩,⟨Z1329,Z5411,Z1329,Z1329⟩,⟨(R u101 Z2320 101),(R (R Z6788 u4 4) u68 68),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z2937 121)⟩,⟨⟨Z770,(R Z4784 u8 8),Z770,Z770⟩,⟨Z1513,Z5789,Z1513,Z1513⟩,⟨Z2445,Z6931,Z2445,Z2445⟩,Z3178⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3309,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1014 u4 4),Z4987,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R Z6024 u4 4) u68 68),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102)⟩,⟨Z2688,Z7308,Z2688,Z2688⟩⟩,⟨⟨Z504,Z3599,Z504,Z504⟩,⟨Z1183,Z5176,Z1183,Z1183⟩,⟨(R u98 Z2160 98),(R (R Z6722 u4 4) u68 68),(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨Z2845,Z7846,Z2845,Z2845⟩⟩,⟨⟨Z691,(R Z3975 u8 8),Z691,Z691⟩,⟨(R u91 Z1383 91),Z5474,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2361,(R (R Z6823 u4 4) u68 68),Z2361,Z2361⟩,(R u121 Z2974 121)⟩,⟨⟨Z796,(R Z4827 u8 8),Z796,Z796⟩,⟨Z1539,Z5845,Z1539,Z1539⟩,⟨(R u57 Z2490 57),Z7025,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3203⟩⟩,⟨⟨⟨Z332,Z3378,Z332,Z332⟩,⟨(R u85 Z1077 85),Z5038,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u37 Z1885 37),Z6158,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7405,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u91 Z558 91),Z3670,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1224 u8 8),Z5295,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 Z2227 44),(R (R Z6744 u4 4) u68 68),(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z2872⟩,⟨⟨Z712,(R Z4738 u8 8),Z712,Z712⟩,⟨(R u91 Z1422 91),Z5568,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2392,(R (R Z6853 u4 4) u68 68),Z2392,Z2392⟩,Z3052⟩,⟨⟨Z818,(R Z4882 u8 8),Z818,Z818⟩,⟨(R u27 Z1560 27),Z5872,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2578,Z7070,Z2578,Z2578⟩,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3259,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z824,(R Z4895 u8 8),Z824,Z824⟩,⟨(R u91 Z1584 91),(R (R Z5961 u4 4) u68 68),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u98 Z2584 98),Z7112,(R u98 Z2584 98),(R u98 Z2584 98)⟩⟩,⟨⟨(R Z348 u69 69),Z3388,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5046,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),Z6190,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102)⟩,⟨(R Z2774 u38 38),Z7430,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z612 u68 68),Z3743,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1232,Z5321,Z1232,Z1232⟩,⟨(R u44 (R u36 Z2232 36) 44),(R (R Z6749 u4 4) u68 68),(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,(R u104 Z2888 104)⟩,⟨⟨Z717,(R Z4744 u8 8),Z717,Z717⟩,⟨(R u91 Z1427 91),Z5594,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2406,(R (R Z6871 u4 4) u68 68),Z2406,Z2406⟩,Z3096⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3276,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z908,Z4918,Z908,Z908⟩,⟨Z1628,(R (R Z5983 u4 4) u68 68),Z1628,Z1628⟩,⟨Z2642,Z7176,Z2642,Z2642⟩⟩,⟨⟨(R u1 Z415 1),Z3469,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u85 Z1125 85),Z5094,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z2000 101),Z6335,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2802 u102 102),Z7520,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z656,Z3817,Z656,Z656⟩,⟨Z1253,Z5397,Z1253,Z1253⟩,⟨(R u37 Z2285 37),(R (R Z6773 u4 4) u68 68),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u104 Z2904 104)⟩,⟨⟨Z752,(R Z4767 u8 8),Z752,Z752⟩,⟨Z1496,Z5732,Z1496,Z1496⟩,⟨Z2430,Z6908,Z2430,Z2430⟩,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3295,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z967 91),Z4953,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1653,(R (R Z6011 u4 4) u68 68),Z1653,Z1653⟩,⟨(R u36 Z2663 36),Z7261,(R u36 Z2663 36),(R u36 Z2663 36)⟩⟩,⟨⟨Z489,Z3566,Z489,Z489⟩,⟨Z1141,Z5142,Z1141,Z1141⟩,⟨(R u121 Z2102 121),Z6688,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2829,Z7787,Z2829,Z2829⟩⟩,⟨⟨Z680,Z3873,Z680,Z680⟩,⟨Z1350,Z5417,Z1350,Z1350⟩,⟨Z2345,(R (R Z6794 u4 4) u68 68),Z2345,Z2345⟩,(R u121 Z2942 121)⟩,⟨⟨Z775,(R Z4796 u8 8),Z775,Z775⟩,⟨Z1524,Z5811,Z1524,Z1524⟩,⟨(R u104 Z2463 104),Z6948,(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3192⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),Z3314,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨Z1033,Z5008,Z1033,Z1033⟩,⟨Z1811,Z6058,Z1811,Z1811⟩,⟨(R Z2699 u100 100),Z7339,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨Z510,Z3614,Z510,Z510⟩,⟨(R u85 Z1189 85),Z5184,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u44 Z2175 44),(R (R Z6729 u4 4) u68 68),(R u44 Z2175 44),(R u44 Z2175 44)⟩,Z2856⟩,⟨⟨Z701,Z4343,Z701,Z701⟩,⟨(R u91 Z1389 91),Z5490,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2371,(R (R Z6828 u4 4) u68 68),Z2371,Z2371⟩,(R u121 Z2979 121)⟩,⟨⟨(R Z803 u8 8),(R Z4847 u8 8),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1544,Z5851,Z1544,Z1544⟩,⟨(R u121 Z2529 121),Z7034,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3208⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3264,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z829,(R Z4901 u8 8),Z829,Z829⟩,⟨(R u91 Z1591 91),(R (R Z5966 u4 4) u68 68),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2589,Z7116,Z2589,Z2589⟩⟩,⟨⟨Z381,Z3415,Z381,Z381⟩,⟨Z1107,Z5055,Z1107,Z1107⟩,⟨(R u37 Z1972 37),Z6240,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2779 u38 38),Z7457,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z3749,(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨Z1236,Z5333,Z1236,Z1236⟩,⟨(R u44 Z2236 44),(R (R Z6755 u4 4) u68 68),(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z2892⟩,⟨⟨Z721,(R Z4749 u8 8),Z721,Z721⟩,⟨Z1447,Z5630,Z1447,Z1447⟩,⟨Z2411,(R (R Z6875 u4 4) u68 68),Z2411,Z2411⟩,(R Z3102 u108 108)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3281,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z920,Z4922,Z920,Z920⟩,⟨Z1635,(R (R Z5987 u4 4) u68 68),Z1635,Z1635⟩,⟨Z2647,Z7186,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z443 65),Z3489,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1129 85),Z5104,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u104 Z2057 104),Z6354,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨Z2806,Z7559,Z2806,Z2806⟩⟩,⟨⟨(R Z668 u69 69),Z3823,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5401,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2304 101),(R (R Z6777 u4 4) u68 68),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z2930 121)⟩,⟨⟨Z757,(R Z4772 u8 8),Z757,Z757⟩,⟨Z1504,Z5737,Z1504,Z1504⟩,⟨Z2434,Z6917,Z2434,Z2434⟩,Z3155⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3301,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z979 91),Z4959,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1657,(R (R Z6015 u4 4) u68 68),Z1657,Z1657⟩,⟨(R u36 Z2667 36),Z7285,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨Z497,Z3574,Z497,Z497⟩,⟨Z1168,Z5158,Z1168,Z1168⟩,⟨Z2117,(R (R Z6713 u4 4) u68 68),Z2117,Z2117⟩,⟨Z2833,Z7795,Z2833,Z2833⟩⟩,⟨⟨Z684,Z3882,Z684,Z684⟩,⟨Z1358,Z5436,Z1358,Z1358⟩,⟨Z2352,(R (R Z6801 u4 4) u68 68),Z2352,Z2352⟩,Z2946⟩,⟨⟨Z780,(R Z4806 u8 8),Z780,Z780⟩,⟨Z1530,Z5820,Z1530,Z1530⟩,⟨(R u104 Z2470 104),Z6989,(R u104 Z2470 104),(R u104 Z2470 104)⟩,Z3196⟩⟩,⟨⟨⟨Z300,Z3331,Z300,Z300⟩,⟨(R Z1039 u68 68),Z5025,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R (R Z1815 u97 97) u100 100),Z6086,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u37 Z2708 37),Z7387,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u91 Z544 91),Z3642,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1199,Z5190,Z1199,Z1199⟩,⟨(R Z2217 u108 108),(R (R Z6733 u4 4) u68 68),(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z2860⟩,⟨⟨Z705,Z4711,Z705,Z705⟩,⟨(R u91 Z1393 91),Z5503,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2379 u102 102),(R (R Z6835 u4 4) u68 68),(R Z2379 u102 102),(R Z2379 u102 102)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z808,(R Z4856 u8 8),Z808,Z808⟩,⟨Z1548,Z5857,Z1548,Z1548⟩,⟨Z2548,Z7041,Z2548,Z2548⟩,Z3219⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3268,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4905,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1598 91),(R (R Z5971 u4 4) u68 68),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2618,Z7158,Z2618,Z2618⟩⟩,⟨⟨(R u104 Z388 104),Z3443,(R u104 Z388 104),(R u104 Z388 104)⟩,⟨Z1111,Z5074,Z1111,Z1111⟩,⟨(R u104 (R u101 Z1986 101) 104),Z6276,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2784,Z7480,Z2784,Z2784⟩⟩,⟨⟨Z639,Z3756,Z639,Z639⟩,⟨Z1244,Z5361,Z1244,Z1244⟩,⟨(R u44 (R u36 Z2240 36) 44),(R (R Z6761 u4 4) u68 68),(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,Z2896⟩,⟨⟨Z728,(R Z4754 u8 8),Z728,Z728⟩,⟨(R u85 Z1475 85),Z5649,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2415,(R (R Z6879 u4 4) u68 68),Z2415,Z2415⟩,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3285,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z927,Z4929,Z927,Z927⟩,⟨Z1644,(R (R Z5995 u4 4) u68 68),Z1644,Z1644⟩,⟨(R u36 Z2655 36),Z7196,(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨Z459,Z3510,Z459,Z459⟩,⟨Z1133,Z5116,Z1133,Z1133⟩,⟨(R u104 (R Z2061 u102 102) 104),Z6398,(R u104 (R Z2061 u102 102) 104),(R u104 (R Z2061 u102 102) 104)⟩,⟨Z2815,Z7658,Z2815,Z2815⟩⟩,⟨⟨Z672,Z3837,Z672,Z672⟩,⟨Z1307,Z5405,Z1307,Z1307⟩,⟨(R u101 Z2313 101),(R (R Z6782 u4 4) u68 68),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z2934 121)⟩,⟨⟨Z764,(R Z4781 u8 8),Z764,Z764⟩,⟨Z1509,Z5750,Z1509,Z1509⟩,⟨Z2439,Z6927,Z2439,Z2439⟩,Z3173⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3305,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1002,Z4972,Z1002,Z1002⟩,⟨(R u98 Z1758 98),(R (R Z6021 u4 4) u68 68),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2678,Z7293,Z2678,Z2678⟩⟩,⟨⟨Z501,Z3591,Z501,Z501⟩,⟨(R u85 Z1178 85),Z5172,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u98 Z2148 98),(R (R Z6717 u4 4) u68 68),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨Z2840,Z7839,Z2840,Z2840⟩⟩,⟨⟨Z688,Z3887,Z688,Z688⟩,⟨(R u91 Z1380 91),Z5460,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2356,(R (R Z6805 u4 4) u68 68),Z2356,Z2356⟩,(R u57 Z2955 57)⟩,⟨⟨Z787,(R Z4813 u8 8),Z787,Z787⟩,⟨Z1536,Z5834,Z1536,Z1536⟩,⟨Z2477,Z7008,Z2477,Z2477⟩,Z3200⟩⟩,⟨⟨⟨(R Z324 u8 8),Z3373,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 Z1070 85),Z5033,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1879 37),Z6124,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7395,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u91 Z554 91),Z3663,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1208,Z5261,Z1208,Z1208⟩,⟨(R u44 Z2224 44),(R (R Z6739 u4 4) u68 68),(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z2866⟩,⟨⟨Z709,(R Z4734 u8 8),Z709,Z709⟩,⟨(R u27 Z1399 27),Z5507,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2386,(R (R Z6850 u4 4) u68 68),Z2386,Z2386⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z812,(R Z4876 u8 8),Z812,Z812⟩,⟨(R u27 Z1554 27),Z5869,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u98 Z2573 98),Z7054,(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3239⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3272,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z901,Z4910,Z901,Z901⟩,⟨Z1621,(R (R Z5975 u4 4) u68 68),Z1621,Z1621⟩,⟨Z2630,Z7165,Z2630,Z2630⟩⟩,⟨⟨(R u104 Z399 104),Z3449,(R u104 Z399 104),(R u104 Z399 104)⟩,⟨Z1115,Z5083,Z1115,Z1115⟩,⟨(R u101 Z1996 101),Z6316,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2792,Z7507,Z2792,Z2792⟩⟩,⟨⟨Z645,Z3810,Z645,Z645⟩,⟨Z1249,Z5371,Z1249,Z1249⟩,⟨(R u44 Z2246 44),(R (R Z6765 u4 4) u68 68),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z2900⟩,⟨⟨Z734,(R Z4761 u8 8),Z734,Z734⟩,⟨(R u85 Z1482 85),Z5721,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2421,(R (R Z6883 u4 4) u68 68),Z2421,Z2421⟩,(R u121 Z3136 121)⟩⟩,⟨⟨⟨Z88,Z3291,Z88,Z88⟩,⟨Z933,Z4937,Z933,Z933⟩,⟨Z1648,(R (R Z6007 u4 4) u68 68),Z1648,Z1648⟩,⟨(R u36 Z2659 36),Z7210,(R u36 Z2659 36),(R u36 Z2659 36)⟩⟩,⟨⟨Z484,Z3550,Z484,Z484⟩,⟨Z1137,Z5127,Z1137,Z1137⟩,⟨Z2086,Z6484,Z2086,Z2086⟩,⟨Z2824,Z7680,Z2824,Z2824⟩⟩,⟨⟨Z676,Z3861,Z676,Z676⟩,⟨Z1330,Z5412,Z1330,Z1330⟩,⟨(R u101 Z2322 101),(R (R Z6789 u4 4) u68 68),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z2938 121)⟩,⟨⟨Z771,(R Z4788 u8 8),Z771,Z771⟩,⟨Z1515,Z5793,Z1515,Z1515⟩,⟨(R u44 Z2447 44),Z6934,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3181⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3310,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1016,Z4995,Z1016,Z1016⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R Z6026 u4 4) u68 68),(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,⟨Z2691,Z7311,Z2691,Z2691⟩⟩,⟨⟨Z506,Z3602,Z506,Z506⟩,⟨Z1184,Z5177,Z1184,Z1184⟩,⟨(R u98 Z2161 98),(R (R Z6725 u4 4) u68 68),(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨Z2847,Z7852,Z2847,Z2847⟩⟩,⟨⟨Z695,(R Z3991 u8 8),Z695,Z695⟩,⟨(R u91 Z1384 91),Z5477,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2362,(R (R Z6824 u4 4) u68 68),Z2362,Z2362⟩,(R u121 Z2975 121)⟩,⟨⟨(R Z798 u8 8),(R Z4831 u8 8),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1540,Z5847,Z1540,Z1540⟩,⟨(R u121 Z2516 121),Z7026,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3204⟩⟩,⟨⟨⟨Z334,Z3380,Z334,Z334⟩,⟨(R u85 Z1083 85),Z5039,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6162,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7406,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z565,Z3703,Z565,Z565⟩,⟨(R Z1225 u8 8),Z5307,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u44 (R u36 Z2228 36) 44),(R (R Z6745 u4 4) u68 68),(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,Z2874⟩,⟨⟨Z713,(R Z4739 u8 8),Z713,Z713⟩,⟨(R u91 Z1423 91),Z5572,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2398,(R (R Z6854 u4 4) u68 68),Z2398,Z2398⟩,(R u44 Z3066 44)⟩,⟨⟨Z820,(R Z4885 u8 8),Z820,Z820⟩,⟨(R u27 Z1565 27),(R (R Z5954 u4 4) u68 68),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u98 Z2579 98),Z7083,(R u98 Z2579 98),(R u98 Z2579 98)⟩,Z3247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3260,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z825,(R Z4898 u8 8),Z825,Z825⟩,⟨(R u91 Z1585 91),(R (R Z5962 u4 4) u68 68),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2585,Z7113,Z2585,Z2585⟩⟩,⟨⟨(R Z349 u69 69),Z3390,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5051,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1969 37),Z6228,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2776 u38 38),Z7438,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z3745,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨Z1233,Z5323,Z1233,Z1233⟩,⟨(R u44 Z2233 44),(R (R Z6750 u4 4) u68 68),(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z2889⟩,⟨⟨Z718,(R Z4746 u8 8),Z718,Z718⟩,⟨(R u91 Z1428 91),Z5601,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2407,(R (R Z6872 u4 4) u68 68),Z2407,Z2407⟩,(R Z3099 u108 108)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3277,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z909,Z4919,Z909,Z909⟩,⟨Z1629,(R (R Z5984 u4 4) u68 68),Z1629,Z1629⟩,⟨Z2644,Z7177,Z2644,Z2644⟩⟩,⟨⟨(R u65 Z434 65),Z3470,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u85 Z1126 85),Z5098,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u104 Z2045 104),Z6338,(R u104 Z2045 104),(R u104 Z2045 104)⟩,⟨(R Z2803 u102 102),Z7538,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z660,Z3818,Z660,Z660⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5398,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2291 37),(R (R Z6774 u4 4) u68 68),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u104 Z2905 104)⟩,⟨⟨Z753,(R Z4769 u8 8),Z753,Z753⟩,⟨Z1500,Z5734,Z1500,Z1500⟩,⟨Z2431,Z6911,Z2431,Z2431⟩,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3296,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z971 91),Z4955,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1654,(R (R Z6012 u4 4) u68 68),Z1654,Z1654⟩,⟨(R u36 Z2664 36),Z7263,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨Z492,Z3568,Z492,Z492⟩,⟨Z1147,Z5144,Z1147,Z1147⟩,⟨(R u121 Z2106 121),Z6690,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2830,Z7789,Z2830,Z2830⟩⟩,⟨⟨Z681,Z3875,Z681,Z681⟩,⟨Z1355,Z5420,Z1355,Z1355⟩,⟨Z2348,(R (R Z6795 u4 4) u68 68),Z2348,Z2348⟩,(R u121 Z2943 121)⟩,⟨⟨Z776,(R Z4798 u8 8),Z776,Z776⟩,⟨Z1526,Z5812,Z1526,Z1526⟩,⟨Z2464,Z6956,Z2464,Z2464⟩,Z3193⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),Z3315,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R Z1036 u68 68),Z5010,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R (R Z1812 u97 97) u100 100),Z6066,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨Z2700,Z7341,Z2700,Z2700⟩⟩,⟨⟨Z511,Z3615,Z511,Z511⟩,⟨(R u85 Z1190 85),Z5187,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2207,(R (R Z6730 u4 4) u68 68),Z2207,Z2207⟩,Z2857⟩,⟨⟨Z702,Z4659,Z702,Z702⟩,⟨(R u91 Z1390 91),Z5491,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2374,(R (R Z6830 u4 4) u68 68),Z2374,Z2374⟩,(R u121 Z2980 121)⟩,⟨⟨Z805,(R Z4852 u8 8),Z805,Z805⟩,⟨Z1545,Z5852,Z1545,Z1545⟩,⟨(R Z2537 u97 97),Z7036,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3209⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3265,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z830,(R Z4902 u8 8),Z830,Z830⟩,⟨(R u91 Z1592 91),(R (R Z5968 u4 4) u68 68),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2594,Z7122,Z2594,Z2594⟩⟩,⟨⟨Z382,Z3417,Z382,Z382⟩,⟨Z1108,Z5062,Z1108,Z1108⟩,⟨(R u37 Z1973 37),Z6248,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2780,Z7458,Z2780,Z2780⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z3750,(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨Z1239,Z5340,Z1239,Z1239⟩,⟨(R u44 (R u36 Z2237 36) 44),(R (R Z6758 u4 4) u68 68),(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,(R u104 Z2893 104)⟩,⟨⟨Z723,(R Z4750 u8 8),Z723,Z723⟩,⟨(R Z1469 u21 21),Z5636,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2412,(R (R Z6876 u4 4) u68 68),Z2412,Z2412⟩,(R Z3103 u108 108)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3282,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z921,Z4924,Z921,Z921⟩,⟨Z1640,(R (R Z5988 u4 4) u68 68),Z1640,Z1640⟩,⟨(R u36 Z2650 36),Z7188,(R u36 Z2650 36),(R u36 Z2650 36)⟩⟩,⟨⟨(R u65 Z447 65),Z3491,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u85 Z1130 85),Z5108,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u104 (R (R Z2058 u100 100) u102 102) 104),Z6358,(R u104 (R (R Z2058 u100 100) u102 102) 104),(R u104 (R (R Z2058 u100 100) u102 102) 104)⟩,⟨Z2808,Z7640,Z2808,Z2808⟩⟩,⟨⟨(R Z669 u69 69),Z3824,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5402,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2307 101),(R (R Z6778 u4 4) u68 68),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z2931 121)⟩,⟨⟨Z758,(R Z4775 u8 8),Z758,Z758⟩,⟨Z1506,Z5747,Z1506,Z1506⟩,⟨Z2435,Z6921,Z2435,Z2435⟩,Z3158⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3302,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u91 Z980 91),Z4961,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1658,(R (R Z6016 u4 4) u68 68),Z1658,Z1658⟩,⟨Z2674,Z7288,Z2674,Z2674⟩⟩,⟨⟨Z498,Z3575,Z498,Z498⟩,⟨(R u85 Z1175 85),Z5165,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u44 Z2118 44),(R (R Z6714 u4 4) u68 68),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2834,Z7835,Z2834,Z2834⟩⟩,⟨⟨Z685,Z3883,Z685,Z685⟩,⟨(R u27 Z1377 27),Z5438,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2353 u38 38),(R (R Z6802 u4 4) u68 68),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u57 Z2948 57)⟩,⟨⟨Z781,(R Z4808 u8 8),Z781,Z781⟩,⟨Z1531,Z5822,Z1531,Z1531⟩,⟨Z2471,Z7003,Z2471,Z2471⟩,Z3197⟩⟩,⟨⟨⟨(R Z321 u8 8),Z3339,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1040 u68 68),Z5026,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R Z1817 u97 97),Z6090,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u101 Z2729 101),Z7389,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u91 Z546 91),Z3644,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1201,Z5191,Z1201,Z1201⟩,⟨(R Z2219 u108 108),(R (R Z6734 u4 4) u68 68),(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z2861⟩,⟨⟨Z706,Z4719,Z706,Z706⟩,⟨(R u27 Z1395 27),Z5504,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2380 u102 102),(R (R Z6836 u4 4) u68 68),(R Z2380 u102 102),(R Z2380 u102 102)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z809,(R Z4857 u8 8),Z809,Z809⟩,⟨Z1549,Z5863,Z1549,Z1549⟩,⟨Z2554,Z7047,Z2554,Z2554⟩,Z3233⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3269,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4906,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1606,(R (R Z5972 u4 4) u68 68),Z1606,Z1606⟩,⟨Z2621,Z7159,Z2621,Z2621⟩⟩,⟨⟨(R u104 Z389 104),Z3445,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1112,Z5077,Z1112,Z1112⟩,⟨(R u104 (R u101 Z1987 101) 104),Z6294,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z2786,Z7483,Z2786,Z2786⟩⟩,⟨⟨Z640,Z3757,Z640,Z640⟩,⟨Z1246,Z5366,Z1246,Z1246⟩,⟨(R u44 (R u36 Z2241 36) 44),(R (R Z6762 u4 4) u68 68),(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,(R u104 Z2897 104)⟩,⟨⟨Z729,(R Z4757 u8 8),Z729,Z729⟩,⟨Z1476,Z5659,Z1476,Z1476⟩,⟨Z2416,(R (R Z6880 u4 4) u68 68),Z2416,Z2416⟩,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3288,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z929,Z4930,Z929,Z929⟩,⟨Z1645,(R (R Z5996 u4 4) u68 68),Z1645,Z1645⟩,⟨Z2656,Z7199,Z2656,Z2656⟩⟩,⟨⟨Z480,Z3512,Z480,Z480⟩,⟨Z1134,Z5119,Z1134,Z1134⟩,⟨(R u104 (R (R Z2063 u100 100) u102 102) 104),Z6476,(R u104 (R (R Z2063 u100 100) u102 102) 104),(R u104 (R (R Z2063 u100 100) u102 102) 104)⟩,⟨Z2817,Z7676,Z2817,Z2817⟩⟩,⟨⟨Z673,Z3841,Z673,Z673⟩,⟨Z1321,Z5408,Z1321,Z1321⟩,⟨(R u101 Z2316 101),(R (R Z6784 u4 4) u68 68),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z2935 121)⟩,⟨⟨Z765,(R Z4782 u8 8),Z765,Z765⟩,⟨Z1510,Z5751,Z1510,Z1510⟩,⟨(R u44 Z2441 44),Z6928,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3174⟩⟩,⟨⟨⟨Z247,Z3306,Z247,Z247⟩,⟨Z1007,Z4983,Z1007,Z1007⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R Z6022 u4 4) u68 68),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102)⟩,⟨Z2684,Z7296,Z2684,Z2684⟩⟩,⟨⟨Z502,Z3595,Z502,Z502⟩,⟨Z1180,Z5174,Z1180,Z1180⟩,⟨Z2150,(R (R Z6719 u4 4) u68 68),Z2150,Z2150⟩,⟨Z2841,Z7840,Z2841,Z2841⟩⟩,⟨⟨Z689,Z3888,Z689,Z689⟩,⟨(R u91 Z1381 91),Z5462,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2358,(R (R Z6818 u4 4) u68 68),Z2358,Z2358⟩,(R u57 Z2956 57)⟩,⟨⟨Z789,(R Z4814 u8 8),Z789,Z789⟩,⟨Z1537,Z5836,Z1537,Z1537⟩,⟨(R u104 Z2481 104),Z7023,(R u104 Z2481 104),(R u104 Z2481 104)⟩,Z3201⟩⟩,⟨⟨⟨Z326,Z3375,Z326,Z326⟩,⟨(R u85 Z1072 85),Z5035,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u37 Z1880 37),Z6146,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u101 Z2738 101),Z7397,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u91 Z555 91),Z3666,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1210,Z5285,Z1210,Z1210⟩,⟨(R u44 (R u36 Z2225 36) 44),(R (R Z6742 u4 4) u68 68),(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,Z2868⟩,⟨⟨Z710,(R Z4735 u8 8),Z710,Z710⟩,⟨(R u27 Z1403 27),Z5540,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2388,(R (R Z6851 u4 4) u68 68),Z2388,Z2388⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z815,(R Z4878 u8 8),Z815,Z815⟩,⟨(R u27 Z1558 27),Z5870,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2574,Z7056,Z2574,Z2574⟩,Z3240⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3273,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z904,Z4913,Z904,Z904⟩,⟨Z1622,(R (R Z5976 u4 4) u68 68),Z1622,Z1622⟩,⟨Z2632,Z7166,Z2632,Z2632⟩⟩,⟨⟨(R Z400 u68 68),Z3456,(R Z400 u68 68),(R Z400 u68 68)⟩,⟨(R u85 Z1122 85),Z5084,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 Z1997 101),Z6326,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2794,Z7509,Z2794,Z2794⟩⟩,⟨⟨Z647,Z3811,Z647,Z647⟩,⟨Z1250,Z5372,Z1250,Z1250⟩,⟨Z2276,(R (R Z6767 u4 4) u68 68),Z2276,Z2276⟩,(R u104 Z2901 104)⟩,⟨⟨Z739,(R Z4764 u8 8),Z739,Z739⟩,⟨Z1483,Z5722,Z1483,Z1483⟩,⟨Z2424,Z6901,Z2424,Z2424⟩,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3292,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z934,Z4945,Z934,Z934⟩,⟨Z1649,(R (R Z6008 u4 4) u68 68),Z1649,Z1649⟩,⟨Z2660,Z7212,Z2660,Z2660⟩⟩,⟨⟨Z485,Z3551,Z485,Z485⟩,⟨Z1138,Z5136,Z1138,Z1138⟩,⟨(R u121 Z2093 121),Z6510,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2826,Z7720,Z2826,Z2826⟩⟩,⟨⟨Z677,Z3862,Z677,Z677⟩,⟨Z1344,Z5413,Z1344,Z1344⟩,⟨Z2325,(R (R Z6790 u4 4) u68 68),Z2325,Z2325⟩,(R u121 Z2939 121)⟩,⟨⟨Z772,(R Z4792 u8 8),Z772,Z772⟩,⟨Z1516,Z5795,Z1516,Z1516⟩,⟨(R u44 Z2448 44),Z6935,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3186⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3311,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1022,Z4998,Z1022,Z1022⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R Z6028 u4 4) u68 68),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R Z2694 u100 100),Z7314,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z507,Z3603,Z507,Z507⟩,⟨(R u85 Z1186 85),Z5179,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u98 Z2163 98),(R (R Z6726 u4 4) u68 68),(R u98 Z2163 98),(R u98 Z2163 98)⟩,Z2853⟩,⟨⟨Z698,Z4107,Z698,Z698⟩,⟨(R u91 Z1385 91),Z5478,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2365,(R (R Z6825 u4 4) u68 68),Z2365,Z2365⟩,(R u121 Z2976 121)⟩,⟨⟨(R Z799 u8 8),(R Z4838 u8 8),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1541,Z5848,Z1541,Z1541⟩,⟨(R u121 Z2519 121),Z7029,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3205⟩⟩,⟨⟨⟨Z343,Z3382,Z343,Z343⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5040,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1895 101),Z6164,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7410,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u44 Z578 44),Z3727,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R Z1227 u8 8),Z5314,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 Z2229 44),(R (R Z6746 u4 4) u68 68),(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z2877⟩,⟨⟨Z714,(R Z4740 u8 8),Z714,Z714⟩,⟨(R u91 Z1424 91),Z5574,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2401,(R (R Z6855 u4 4) u68 68),Z2401,Z2401⟩,(R u44 Z3069 44)⟩,⟨⟨Z821,(R Z4886 u8 8),Z821,Z821⟩,⟨(R u27 Z1566 27),(R (R Z5956 u4 4) u68 68),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2580,Z7084,Z2580,Z2580⟩,Z3251⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37521 ok37521)
