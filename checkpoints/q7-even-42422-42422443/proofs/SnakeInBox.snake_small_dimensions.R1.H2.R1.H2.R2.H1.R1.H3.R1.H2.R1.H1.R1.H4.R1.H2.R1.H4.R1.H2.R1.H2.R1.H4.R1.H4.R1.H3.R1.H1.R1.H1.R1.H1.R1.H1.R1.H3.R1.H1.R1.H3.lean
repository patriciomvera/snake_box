import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s36556 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141303956119745) (lf 122059079008326) (lf 57349)) (node (lf 123708011454621) (lf 138550545711156) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197744817) (lf 7674728314962298044424) (lf 141300197744817) (lf 141300197744817)) (node (lf 57731273498665) (lf 8781713109969049321492) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 147337511018500) (lf 3178801) (lf 147337511018500) (lf 147337511018500)) (node (lf 7315365933) (lf 7379454319987958022172) (lf 7315365933) (lf 7315365933)) (node (lf 1044949476249747652) (lf 122055186694156) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139104396091565) (lf 8781695098869074690074) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 18143619768329) (lf 3162463) (lf 18143619768329) (lf 18143619768329)) (node (lf 8855301943827497320616) (lf 8855301942174068244526) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 118211594469526) (lf 8191075022739054264334) (lf 118211594469526) (lf 118211594469526)) (node (lf 9445818464107209818288) (lf 129754989428796) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 103914654638221) (lf 1144037459110920259) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723570860085) (lf 5460875831733246869512) (lf 68723570860085) (lf 68723570860085)) (node (lf 141302345490653) (lf 7305604288900155785236) (lf 141302345490653) (lf 141302345490653)) (node (lf 114852565098911132447113276) (lf 127555160834096) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 89070240841860) (lf 3383707) (lf 9445795924111591833670) (lf 89070240841860)) (node (lf 6912598055) (lf 131954281152576) (lf 6912598055) (lf 6912598055)) (node (lf 565315) (lf 127552476479496) (lf 565315) (lf 565315)) (node (lf 66527500509225) (lf 120956614574106) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 95668115988614) (lf 3277117) (lf 95668115988614) (lf 95668115988614)) (node (lf 3288719399) (lf 8265042150715703230492) (lf 3288719399) (lf 3288719399)) (node (lf 1630351) (lf 7674737324360576057356) (lf 1630351) (lf 1630351)) (node (lf 69826438291503) (lf 7305757417884556427296) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 828750302635278472) (lf 3539303) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 134153036538004) (lf 8265042170506912530496) (lf 134153036538004) (lf 134153036538004)) (node (lf 51133398294557) (lf 7674638246268285353998) (lf 51133398294557) (lf 51133398294557)) (node (lf 8121131109) (lf 130855172161606) (lf 8121131109) (lf 8121131109))) (node (node (lf 34636831121423) (lf 95668115193886) (lf 34636831121423) (lf 34636831121423)) (node (lf 139101174472891) (lf 8191020976244990836744) (lf 139101174472891) (lf 139101174472891)) (node (lf 15504023779) (lf 108861583835156) (lf 15504023779) (lf 15504023779)) (node (lf 9335178535360133824700) (lf 108864268189756) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1543577607) (lf 3326223) (lf 127558113624156) (lf 1543577607)) (node (lf 10920940896786378440712) (lf 131955757547606) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 125358554259588) (lf 78074720927756) (lf 125358554259588) (lf 125358554259588)) (node (lf 128108474212521) (lf 8191201130125690634266) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 46731190542357) (lf 3227975) (lf 46731190542357) (lf 46731190542357)) (node (lf 131403519221927) (lf 8855211866882985787432) (lf 131403519221927) (lf 131403519221927)) (node (lf 5839167571) (lf 122055186694156) (lf 5839167571) (lf 5839167571)) (node (lf 70926084186217) (lf 8560226086891635212320) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 18143888236557) (lf 3441009) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362543145) (lf 8855473093253559795784) (lf 4362543145) (lf 4362543145)) (node (lf 123160135106716) (lf 8191237152325639897102) (lf 123160135106716) (lf 123160135106716)) (node (lf 16443416757) (lf 127558113624156) (lf 16443416757) (lf 16443416757))) (node (node (lf 122608365609119) (lf 123156577386536) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362592303) (lf 8117288043145546956808) (lf 4362592303) (lf 4362592303)) (node (lf 128108474425541) (lf 7305757411287486660628) (lf 128108474425541) (lf 128108474425541)) (node (lf 2105473) (lf 7674737355146901635140) (lf 2105473) (lf 2105473)))) (node (node (node (lf 40134926082057) (lf 3440927) (lf 8781695135152958406748) (lf 40134926082057)) (node (lf 3959808045) (lf 136355548954736) (lf 3959808045) (lf 3959808045)) (node (lf 57729259986953) (lf 8559982881516640485388) (lf 57729259986953) (lf 57729259986953)) (node (lf 876643) (lf 8117504225823265783834) (lf 876643) (lf 876643))) (node (node (lf 7822230220957885309074) (lf 3375445) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 62126769446959) (lf 9372026945722454507560) (lf 62126769446959) (lf 62126769446959)) (node (lf 121510330785941) (lf 81373390077966) (lf 121510330785941) (lf 121510330785941)) (node (lf 141303419363561) (lf 8707908125872637149216) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 51129237020685) (lf 3539321) (lf 51129237020685) (lf 51129237020685)) (node (lf 1531963) (lf 9150666050922397696102) (lf 1531963) (lf 1531963)) (node (lf 15101321375) (lf 127552879132686) (lf 15101321375) (lf 15101321375)) (node (lf 8523833435) (lf 8117450194722365145136) (lf 8523833435) (lf 8523833435))) (node (node (lf 35736342732825) (lf 116559910174766) (lf 35736342732825) (lf 35736342732825)) (node (lf 17114325167) (lf 140746616209416) (lf 17114325167) (lf 17114325167)) (node (lf 61029808136231) (lf 8117504222524730900500) (lf 61029808136231) (lf 61029808136231)) (node (lf 70926621089857) (lf 8191345268403510935620) (lf 70926621089857) (lf 70926621089857))))) (node (node (node (node (lf 155655) (lf 9482770506747171569856) (lf 140750776959046) (lf 155655)) (node (lf 8265006124671624773784) (lf 125356808634426) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115557105825) (lf 8560172030501967134728) (lf 106115557105825) (lf 106115557105825)) (node (lf 66527500755017) (lf 7305631313796454940698) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10470137988) (lf 3375413) (lf 10470137988) (lf 10470137988)) (node (lf 59926672416781) (lf 7084324429206577840156) (lf 59926672416781) (lf 59926672416781)) (node (lf 1044949476249747592) (lf 7305703363693911605260) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 138554573168812) (lf 108862389141536) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 10330428900450345598996) (lf 3490145) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1080969475564863656) (lf 9372026949020989390894) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 6241869907) (lf 103363622961166) (lf 6241869907) (lf 6241869907)) (node (lf 958547) (lf 1605700) (lf 958547) (lf 958547))) (node (node (lf 121506572181645) (lf 116558433779736) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738221977629) (lf 7231763262812585050120) (lf 35738221977629) (lf 35738221977629)) (node (lf 141302345490593) (lf 8191048004439824875540) (lf 141302345490593) (lf 141302345490593)) (node (lf 139105067049149) (lf 8191345257408394657840) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 4630585349) (lf 3326217) (lf 129756331606096) (lf 4630585349)) (node (lf 15503532199) (lf 116561655005256) (lf 15503532199) (lf 15503532199)) (node (lf 1613893) (lf 8560280116893024223240) (lf 1613893) (lf 1613893)) (node (lf 128108608659657) (lf 140747824168986) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 5570256915) (lf 3408193) (lf 5570256915) (lf 5570256915)) (node (lf 26941189316623) (lf 8855446047466539712540) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071978771065127054) (lf 8560181039900245147660) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1144046262788341934) (lf 8781496943784004911136) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10404224882845128286226) (lf 3178861) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1564857) (lf 9298167925027583557696) (lf 1564857) (lf 1564857)) (node (lf 68725987057693) (lf 8781442890692871716878) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389566549) (lf 122059750096976) (lf 8389566549) (lf 8389566549))) (node (node (lf 52228882915343) (lf 125354929586206) (lf 52228882915343) (lf 52228882915343)) (node (lf 139101174472885) (lf 6936669400828223897608) (lf 139101174472885) (lf 139101174472885)) (node (lf 1876069) (lf 122055723565076) (lf 1876069) (lf 1876069)) (node (lf 14093889002893577404510) (lf 8781541995173441486908) (lf 14093889002893577404510) (lf 14093889002893577404510)))) (node (node (node (lf 2617368583) (lf 3277077) (lf 127558247841886) (lf 2617368583)) (node (lf 128104984289447) (lf 131956428636256) (lf 128104984289447) (lf 128104984289447)) (node (lf 12027664485213765386246) (lf 8117206980551277395980) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 136904835670185) (lf 107762474844186) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 83418980840616371454885892) (lf 3162443) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 855780697969049742) (lf 8412616109902717845544) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14295916691) (lf 140746884644876) (lf 14295916691) (lf 14295916691)) (node (lf 70926084186161) (lf 120957017227296) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 33537051025429) (lf 3391859) (lf 33537051025429) (lf 33537051025429)) (node (lf 8120639513) (lf 9372026963314640552008) (lf 8120639513) (lf 8120639513)) (node (lf 1826911) (lf 8117459183229922230286) (lf 1826911) (lf 1826911)) (node (lf 1693419988130267192) (lf 127558247841886) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 7010483411371519295630) (lf 138549740404776) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8523341883) (lf 9445453616455050592264) (lf 8523341883) (lf 8523341883)) (node (lf 134705812644037) (lf 107762072190996) (lf 134705812644037) (lf 134705812644037)) (node (lf 70927023841345) (lf 8560181070686570725444) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 9740205152083657170950) (lf 3326241) (lf 9445804944504986124382) (lf 9740205152083657170950)) (node (lf 7181131821) (lf 139654620758136) (lf 7181131821) (lf 7181131821)) (node (lf 57729796874249) (lf 7674566187574735667212) (lf 57729796874249) (lf 57729796874249)) (node (lf 68727060930667) (lf 8781587012478017601562) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1237015) (lf 3359063) (lf 1237015) (lf 1237015)) (node (lf 11216124826914795126824) (lf 8855247897879028072492) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 134705007206549) (lf 84671925010446) (lf 134705007206549) (lf 134705007206549)) (node (lf 141303419347177) (lf 108863462883376) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 88521223397517) (lf 3416479) (lf 88521223397517) (lf 88521223397517)) (node (lf 138001394393243) (lf 9372081028500401651824) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332690051153) (lf 8560280120191559106574) (lf 53332690051153) (lf 53332690051153)) (node (lf 16980598971) (lf 7674737344151785357360) (lf 16980598971) (lf 16980598971))) (node (node (lf 10625756950164884652056) (lf 131953073193006) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 35738356260897) (lf 8191147077034557440008) (lf 35738356260897) (lf 35738356260897)) (node (lf 128108608643271) (lf 120956211920916) (lf 128108608643271) (lf 128108608643271)) (node (lf 116061638510497148122693696) (lf 8707863109667572662340) (lf 116061638510497148122693696) (lf 116061638510497148122693696))))) (node (node (node (node (lf 548883) (lf 3162371) (lf 8560289158177139441734) (lf 548883)) (node (lf 1335331) (lf 138550948364346) (lf 1335331) (lf 1335331)) (node (lf 141300197695665) (lf 108860778528776) (lf 141300197695665) (lf 141300197695665)) (node (lf 62129454227529) (lf 8191075029336124031002) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1171471) (lf 3506485) (lf 1171471) (lf 1171471)) (node (lf 130304007577741) (lf 8855247889082935050268) (lf 130304007577741) (lf 130304007577741)) (node (lf 876635) (lf 7305757406889440149516) (lf 876635) (lf 876635)) (node (lf 62129856929895) (lf 122056528871456) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 88520954929289) (lf 3424613) (lf 88520954929289) (lf 88520954929289)) (node (lf 1387172460931514421) (lf 8855301945472603127860) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 6376087579) (lf 1163278) (lf 6376087579) (lf 6376087579)) (node (lf 2007267) (lf 130855037943876) (lf 2007267) (lf 2007267))) (node (node (lf 8117414157133615939732) (lf 139648178307096) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 68723839311901) (lf 8707502788712033533960) (lf 68723839311901) (lf 68723839311901)) (node (lf 141302345375905) (lf 87970862596116) (lf 141302345375905) (lf 141302345375905)) (node (lf 141304224522429) (lf 8781650074967428808752) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 9463472261) (lf 3260685) (lf 8781641085360360095824) (lf 9463472261)) (node (lf 15503581351) (lf 126457259802696) (lf 15503581351) (lf 15503581351)) (node (lf 11953940559313576148996) (lf 8560289124092278980616) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136904835915977) (lf 96767358402586) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10403111059) (lf 3178821) (lf 10403111059) (lf 10403111059)) (node (lf 7449468967) (lf 9372026939125384740892) (lf 7449468967) (lf 7449468967)) (node (lf 184724396580936) (lf 114358605185036) (lf 184724396580936) (lf 184724396580936)) (node (lf 62129856946257) (lf 8781532972581023940640) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 87421711769747) (lf 3342701) (lf 87421711769747) (lf 87421711769747)) (node (lf 1564823) (lf 9298239982621621616704) (lf 1564823) (lf 1564823)) (node (lf 12839492374438441861148) (lf 8117414147233648443406) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16712114405) (lf 140751448047696) (lf 16712114405) (lf 16712114405))) (node (node (lf 88521357615255) (lf 138549069316126) (lf 88521357615255) (lf 88521357615255)) (node (lf 139100905906333) (lf 8117261021547782684680) (lf 139100905906333) (lf 139100905906333)) (node (lf 59930430971973) (lf 140747421515796) (lf 59930430971973) (lf 59930430971973)) (node (lf 141304358985951) (lf 127555966140476) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 10134560903) (lf 3490073) (lf 129757942218856) (lf 10134560903)) (node (lf 128104984289417) (lf 131956697071716) (lf 128104984289417) (lf 128104984289417)) (node (lf 127008023044231) (lf 8191020978444014092300) (lf 127008023044231) (lf 127008023044231)) (node (lf 9150666052579047833768) (lf 9445615755937240875034) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 86321931657349) (lf 3293515) (lf 86321931657349) (lf 86321931657349)) (node (lf 8781505959783715618958) (lf 8855446054063609479208) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 51132995625029) (lf 9445732841830971326476) (lf 51132995625029) (lf 51132995625029)) (node (lf 62129454063665) (lf 130852622024736) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 51131384569883) (lf 3539315) (lf 51131384569883) (lf 51131384569883)) (node (lf 16711622837) (lf 9298240000213807661152) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701855) (lf 114358739402766) (lf 69825498701855) (lf 69825498701855)) (node (lf 1153058410180968632) (lf 129757942218856) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 8191210140627843072142) (lf 123156845821996) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953575611) (lf 108860778528776) (lf 12953575611) (lf 12953575611)) (node (lf 1062977070778040516) (lf 7674737328758622568468) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 70927023743073) (lf 8191291225207982391364) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 756688309476966532) (lf 3457321) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1342130966160048162) (lf 7379400274593406222360) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 110514274869385) (lf 8781370831999322030092) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129722662957) (lf 129752707727386) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 10671562903) (lf 3490135) (lf 10671562903) (lf 10671562903)) (node (lf 106114751783085) (lf 9297996777246626889772) (lf 106114751783085) (lf 106114751783085)) (node (lf 1098999269653364884) (lf 84671925010446) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 141303419347121) (lf 122057602613296) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 103914386186389) (lf 3441023) (lf 103914386186389) (lf 103914386186389)) (node (lf 137451705688218) (lf 6936606350433440595976) (lf 137451705688218) (lf 137451705688218)) (node (lf 53332689952801) (lf 8781650056275731136526) (lf 53332689952801) (lf 53332689952801)) (node (lf 68727732019293) (lf 8781541988576371720240) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10625756967207516209176) (lf 102266661453876) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 70922862567457) (lf 7305757404690416893960) (lf 70922862567457) (lf 70922862567457)) (node (lf 1071984270166999206) (lf 130851816718356) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 141304359002305) (lf 9445795923012080205892) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 8707908146763358076998) (lf 1204357)) (node (lf 1368103) (lf 117660629778496) (lf 1368103) (lf 1368103)) (node (lf 9445602264933595545776) (lf 8191291192222633558024) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 57731139051561) (lf 107762474844186) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 148437157003279) (lf 3473719) (lf 148437157003279) (lf 148437157003279)) (node (lf 129754184654988) (lf 8265006121918684200988) (lf 129754184654988) (lf 129754184654988)) (node (lf 1958097) (lf 7674728317161321299980) (lf 1958097) (lf 1958097)) (node (lf 62129856897071) (lf 140748226822176) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 101715631349897) (lf 3408231) (lf 101715631349897) (lf 101715631349897)) (node (lf 103366442524820) (lf 8855301948771138011194) (lf 103366442524820) (lf 103366442524820)) (node (lf 53332555817045) (lf 129751902421006) (lf 53332555817045) (lf 53332555817045)) (node (lf 1859795) (lf 120959567364166) (lf 1859795) (lf 1859795))) (node (node (lf 18144022454287) (lf 109961632350236) (lf 18144022454287) (lf 18144022454287)) (node (lf 95507501207548606221221916) (lf 6493920521460625080328) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9445746397716005126304) (lf 9445453623052120358932) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 9445872513900345131228) (lf 107764756545596) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13221601413) (lf 3211535) (lf 9445732879214366670928) (lf 13221601413)) (node (lf 31339370061833) (lf 139651399532616) (lf 31339370061833) (lf 31339370061833)) (node (lf 125358554284229) (lf 8707908112678497615880) (lf 125358554284229) (lf 125358554284229)) (node (lf 132506789388489) (lf 7231970438291049119770) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 15944596496403) (lf 3293509) (lf 15944596496403) (lf 15944596496403)) (node (lf 61026049777679) (lf 9371720695450234617886) (lf 61026049777679) (lf 61026049777679)) (node (lf 15101206729) (lf 8707800028486463782924) (lf 15101206729) (lf 15101206729)) (node (lf 62129856913457) (lf 8191246169420499304480) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 102265051635858) (lf 3285391) (lf 102265051635858) (lf 102265051635858)) (node (lf 4362543157) (lf 8412670170690432434248) (lf 4362543157) (lf 4362543157)) (node (lf 123709890928797) (lf 7305793436785970806798) (lf 123709890928797) (lf 123709890928797)) (node (lf 16980549845) (lf 1933420) (lf 16980549845) (lf 16980549845))) (node (node (lf 88521357582479) (lf 98967321215016) (lf 88521357582479) (lf 88521357582479)) (node (lf 9298023808194401632412) (lf 87970057289736) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 13134568226422340206660) (lf 96766955749396) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 1153061709118554302) (lf 8781641074365243818044) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 13355901063) (lf 3244315) (lf 140753327095916) (lf 13355901063)) (node (lf 1044931881915957384) (lf 131956831289446) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 57729259987013) (lf 7674539165976971395084) (lf 57729259987013) (lf 57729259987013)) (node (lf 893035) (lf 8191246166121964421146) (lf 893035) (lf 893035))) (node (node (lf 117110136316053) (lf 3244369) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737416622125) (lf 9150611973642008690728) (lf 35737416622125) (lf 35737416622125)) (node (lf 64327672045589) (lf 6936642382528994508814) (lf 64327672045589) (lf 64327672045589)) (node (lf 111225898279995991730552880) (lf 9445723845626832846880) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 33537319477261) (lf 3424633) (lf 33537319477261) (lf 33537319477261)) (node (lf 12416524441) (lf 9372081019704308629600) (lf 12416524441) (lf 12416524441)) (node (lf 69825364418591) (lf 8781587005880947834894) (lf 69825364418591) (lf 69825364418591)) (node (lf 2056315) (lf 103365904662576) (lf 2056315) (lf 2056315))) (node (node (lf 35736342749213) (lf 98967723868206) (lf 35736342749213) (lf 35736342749213)) (node (lf 12819325103) (lf 122054918258696) (lf 12819325103) (lf 12819325103)) (node (lf 1892455) (lf 8560181044298291658772) (lf 1892455) (lf 1892455)) (node (lf 70926889590849) (lf 127556503011396) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 900812294652502150) (lf 3309867) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 4094042157) (lf 8855337958876459368472) (lf 4094042157) (lf 4094042157)) (node (lf 128107132035269) (lf 108861046964236) (lf 128107132035269) (lf 128107132035269)) (node (lf 13429788191944845590572) (lf 8781641055673546145818) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10671546503) (lf 3244381) (lf 10671546503) (lf 10671546503)) (node (lf 106114751766697) (lf 8265105209906579554348) (lf 106114751766697) (lf 106114751766697)) (node (lf 1540282755446358038) (lf 6936696425724523053070) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 132506789224625) (lf 108864268189756) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 121508719730843) (lf 11677491246) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738222026781) (lf 8190984947447971807240) (lf 35738222026781) (lf 35738222026781)) (node (lf 70925010313249) (lf 8781713106670514438158) (lf 70925010313249) (lf 70925010313249)) (node (lf 68727329366109) (lf 8560226095687728234544) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 123705863954585) (lf 125356405981236) (lf 123705863954585) (lf 123705863954585)) (node (lf 96718788228421268019740704) (lf 8560136001704948105224) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1908841) (lf 8707863083279293595668) (lf 1908841) (lf 1908841)) (node (lf 141304224751809) (lf 8560226107782356140102) (lf 141304224751809) (lf 141304224751809)))))) (node (node (node (node (node (lf 155653) (lf 141303419248833) (lf 127556637229126) (lf 155653)) (node (lf 123708011454617) (lf 139650057355316) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197744801) (lf 107761266884616) (lf 141300197744801) (lf 141300197744801)) (node (lf 66528037642343) (lf 9445804903823055896596) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 147337511141389) (lf 3211569) (lf 147337511141389) (lf 147337511141389)) (node (lf 7315234829) (lf 8855193845887406506012) (lf 7315234829) (lf 7315234829)) (node (lf 936859236700815496) (lf 129751768203276) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 139104127590573) (lf 8781713113267584204826) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 18143619751945) (lf 3211615) (lf 18143619751945) (lf 18143619751945)) (node (lf 1080961229026328744) (lf 8855392014166615818286) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 122060220711062) (lf 8781370833098833657870) (lf 122060220711062) (lf 122060220711062)) (node (lf 9445818464106941382832) (lf 130854501072956) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 121506840682637) (lf 85772107743256) (lf 121506840682637) (lf 121506840682637)) (node (lf 33539064438813) (lf 5682236760618164142088) (lf 33539064438813) (lf 33539064438813)) (node (lf 123710025212065) (lf 7674539170375017906196) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304224768237) (lf 129754184122416) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 1089541) (lf 3178761) (lf 120960238452816) (lf 1089541)) (node (lf 11342766243) (lf 136352327729216) (lf 11342766243) (lf 11342766243)) (node (lf 581699) (lf 129751499767816) (lf 581699) (lf 581699)) (node (lf 108807456308923179341512744) (lf 122056126218266) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1204243) (lf 3309885) (lf 1204243) (lf 1204243)) (node (lf 4228259887) (lf 8855337961075482624028) (lf 4228259887) (lf 4228259887)) (node (lf 1958111) (lf 108861046964236) (lf 1958111) (lf 1958111)) (node (lf 13503584177088541573222) (lf 103364830920736) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 828750302635262088) (lf 3178857) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 466967) (lf 8855337980866691924032) (lf 466967) (lf 466967)) (node (lf 68725718605853) (lf 96766553096206) (lf 68725718605853) (lf 68725718605853)) (node (lf 8121131093) (lf 140750776959046) (lf 8121131093) (lf 8121131093))) (node (node (lf 52229017165839) (lf 105563719991326) (lf 52229017165839) (lf 52229017165839)) (node (lf 103916399665325) (lf 8781316786604770230280) (lf 103916399665325) (lf 103916399665325)) (node (lf 15369789603) (lf 114359142055956) (lf 15369789603) (lf 15369789603)) (node (lf 9445872510601273245884) (lf 8117459208518689669180) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 2617319431) (lf 3178773) (lf 129757136912476) (lf 2617319431)) (node (lf 89464347826477860678582280) (lf 138552827412566) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1630279) (lf 7305550241306580729868) (lf 1630279) (lf 1630279)) (node (lf 136905372803273) (lf 8560136011600552755226) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 46732801155093) (lf 3293511) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015240155279) (lf 7379562412976084877352) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107603027) (lf 127552744914956) (lf 6107603027) (lf 6107603027)) (node (lf 62129722695761) (lf 8707800039481580060704) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 33537319477275) (lf 3457393) (lf 33537319477275) (lf 33537319477275)) (node (lf 8120705081) (lf 9150620998433449492552) (lf 8120705081) (lf 8120705081)) (node (lf 138553499295900) (lf 8707745986390446866446) (lf 138553499295900) (lf 138553499295900)) (node (lf 2039929) (lf 129757136912476) (lf 2039929) (lf 2039929))) (node (node (lf 87421577519247) (lf 125355600674856) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362592287) (lf 8560009900915381501960) (lf 4362592287) (lf 4362592287)) (node (lf 130307497681093) (lf 103364025614356) (lf 130307497681093) (lf 130307497681093)) (node (lf 70927023841401) (lf 108864805060676) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 9740061028098481635332) (lf 3178785) (lf 8781713149551467921500) (lf 9740061028098481635332)) (node (lf 7181033517) (lf 138554572243056) (lf 7181033517) (lf 7181033517)) (node (lf 57729796874309) (lf 8781343810401557757964) (lf 57729796874309) (lf 57729796874309)) (node (lf 1007723) (lf 8191291202118238208026) (lf 1007723) (lf 1007723))) (node (node (lf 7822230218758660702340) (lf 3391829) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 62125695672361) (lf 8855220876281263800364) (lf 62125695672361) (lf 62125695672361)) (node (lf 117112149942421) (lf 8191020979543525720078) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192074417) (lf 8781695102167609573408) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 51131384569877) (lf 3187075) (lf 51131384569877) (lf 51131384569877)) (node (lf 4228358203) (lf 9372026979807314968678) (lf 4228358203) (lf 4228358203)) (node (lf 140202833862815) (lf 129751902421006) (lf 140202833862815) (lf 140202833862815)) (node (lf 8523833403) (lf 8191237171017337569328) (lf 8523833403) (lf 8523833403))) (node (node (lf 53328528777241) (lf 123156980039726) (lf 53328528777241) (lf 53328528777241)) (node (lf 17114325151) (lf 7231916385199915925512) (lf 17114325151) (lf 17114325151)) (node (lf 13208364209916567371814) (lf 8191291198819703324692) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 70926620958785) (lf 8707854102468317904964) (lf 70926620958785) (lf 70926620958785))))) (node (node (node (node (lf 286727) (lf 9482770506746634698944) (lf 8191345269503022563398) (lf 286727)) (node (lf 1008911880453079196) (lf 126456320278586) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 141300197728433) (lf 8707745983091911983112) (lf 141300197728433) (lf 141300197728433)) (node (lf 66527500754985) (lf 7674566195271317061658) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11543879812) (lf 3391797) (lf 11543879812) (lf 11543879812)) (node (lf 59927477723149) (lf 8855211860285916020764) (lf 59927477723149) (lf 59927477723149)) (node (lf 1044949476249731208) (lf 7674638245168773726220) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 138554371768492) (lf 114359947362336) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 10330428896601853558792) (lf 3514795) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1482805) (lf 7084387492795500675124) (lf 1482805) (lf 1482805)) (node (lf 8255152219) (lf 107761669537806) (lf 8255152219) (lf 8255152219)) (node (lf 811091) (lf 120959433146436) (lf 811091) (lf 811091))) (node (node (lf 121508719730837) (lf 123155503644696) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723839311925) (lf 7674485120582419595272) (lf 68723839311925) (lf 68723839311925)) (node (lf 141302345474257) (lf 87970862596116) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304224719069) (lf 8560280138883256778800) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1409392645) (lf 3178765) (lf 130855843250256) (lf 1409392645)) (node (lf 11745419427) (lf 117661166649416) (lf 11745419427) (lf 11745419427)) (node (lf 55531042054213) (lf 8707854069482969071624) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608659625) (lf 7231916395095520575514) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 10134659219) (lf 3440961) (lf 10134659219) (lf 10134659219)) (node (lf 34637904994319) (lf 9150593952646429409308) (lf 34637904994319) (lf 34637904994319)) (node (lf 1712209) (lf 8707754992490189996044) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 107762877497376) (lf 1974385) (lf 1974385))) (node (node (lf 10404368998033204142098) (lf 3195245) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1515687) (lf 9371954901322555981888) (lf 1515687) (lf 1515687)) (node (lf 68725718556701) (lf 7231970431693979353102) (lf 68725718556701) (lf 68725718556701)) (node (lf 7852564565) (lf 127557308317776) (lf 7852564565) (lf 7852564565))) (node (node (lf 52228882882575) (lf 126454441230366) (lf 52228882882575) (lf 52228882882575)) (node (lf 139101174472877) (lf 7231817306008113594376) (lf 139101174472877) (lf 139101174472877)) (node (lf 57731139264581) (lf 127553281785876) (lf 57731139264581) (lf 57731139264581)) (node (lf 14093889002893577404478) (lf 114361826410556) (lf 14093889002893577404478) (lf 14093889002893577404478)))) (node (node (node (lf 4764852231) (lf 3326229) (lf 129757271130206) (lf 4764852231)) (node (lf 128104447402121) (lf 136354475212896) (lf 128104447402121) (lf 128104447402121)) (node (lf 12027736542807803314182) (lf 8781289767206029213708) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9150666052579048063176) (lf 8191237158922709663770) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 86321931657363) (lf 3195211) (lf 86321931657363) (lf 86321931657363)) (node (lf 1071961176731410598) (lf 8486403086197690269736) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14430134419) (lf 8560280119092047478796) (lf 14430134419) (lf 14430134419)) (node (lf 62129722499121) (lf 122056528871456) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 51129237069845) (lf 3424627) (lf 51129237069845) (lf 51129237069845)) (node (lf 12953526453) (lf 9372062992111659581512) (lf 12953526453) (lf 12953526453)) (node (lf 53332690034719) (lf 8707754993589701623822) (lf 53332690034719) (lf 53332690034719)) (node (lf 141303956283625) (lf 129757271130206) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8191075032088930599054) (lf 139649252048936) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4228243487) (lf 96766150443016) (lf 4228243487) (lf 4228243487)) (node (lf 134706081079493) (lf 8191237155624174780436) (lf 134706081079493) (lf 134706081079493)) (node (lf 70927023808625) (lf 8781541999571487998020) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 9740205152083657170948) (lf 3375401) (lf 8781713156148537688168) (lf 9740205152083657170948)) (node (lf 7181033507) (lf 139654889193596) (lf 7181033507) (lf 7181033507)) (node (lf 12101424440460528091144) (lf 87970325725196) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 62129722712109) (lf 120956614574106) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 2080579607) (lf 3408215) (lf 2080579607) (lf 2080579607)) (node (lf 11216124835161333678124) (lf 9297969755648862617644) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 134704470204565) (lf 6936669404126758780942) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507057856721) (lf 114361021104176) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 103914654638235) (lf 3539325) (lf 103914654638235) (lf 103914654638235)) (node (lf 104466222637210) (lf 5682227753418909384712) (lf 104466222637210) (lf 104466222637210)) (node (lf 70925010329693) (lf 8707854072781503954958) (lf 70925010329693) (lf 70925010329693)) (node (lf 17114816699) (lf 108863462883376) (lf 17114816699) (lf 17114816699))) (node (node (lf 87046201075363972919820312) (lf 136351119769646) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 70922862583857) (lf 8707655911099364409352) (lf 70922862583857) (lf 70922862583857)) (node (lf 131407277777095) (lf 122055723565076) (lf 131407277777095) (lf 131407277777095)) (node (lf 116061638510494949099438144) (lf 8781650085962545086532) (lf 116061638510494949099438144) (lf 116061638510494949099438144))))) (node (node (node (node (lf 548899) (lf 3195139) (lf 8707863110767084290118) (lf 548899)) (node (lf 319523) (lf 139650460008506) (lf 319523) (lf 319523)) (node (lf 141300197695649) (lf 8191246156226359771144) (lf 141300197695649) (lf 141300197695649)) (node (lf 62129454227497) (lf 8560009910810986151962) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1215997190170861574) (lf 3359031) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 130304812884109) (lf 8264979100320919928860) (lf 130304812884109) (lf 130304812884109)) (node (lf 181426532859970) (lf 103363488743436) (lf 181426532859970) (lf 181426532859970)) (node (lf 69826572574827) (lf 127554087092256) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 88520954912905) (lf 3457381) (lf 88520954912905) (lf 88520954912905)) (node (lf 11363716799950966136852) (lf 9298023803242437673012) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 6107586587) (lf 120955809267726) (lf 6107586587) (lf 6107586587)) (node (lf 2007251) (lf 140750642741316) (lf 2007251) (lf 2007251))) (node (node (lf 8117414155484147122316) (lf 94568469331996) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 33538661785629) (lf 8781289765007005958152) (lf 33538661785629) (lf 33538661785629)) (node (lf 1153045214564942032) (lf 8117288049742616723476) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 139104664527069) (lf 8781695110963702595632) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 10000343173) (lf 3293453) (lf 9445723872015111913552) (lf 10000343173)) (node (lf 8486285992611741450374) (lf 131954818023496) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953940565910645915652) (lf 8707863076682223829000) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136904835915945) (lf 8191147086930162090010) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14161240211) (lf 3195205) (lf 14161240211) (lf 14161240211)) (node (lf 4228243471) (lf 9372062967922403770396) (lf 4228243471) (lf 4228243471)) (node (lf 184725470322760) (lf 8117504218126684389388) (lf 184725470322760) (lf 184725470322760)) (node (lf 62129856946225) (lf 7674737335355692335136) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 837756402579759250) (lf 3162479) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1368215) (lf 9372026958916594040896) (lf 1368215) (lf 1368215)) (node (lf 12839492372788973043740) (lf 8560136005003482988558) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16712114389) (lf 1802332) (lf 16712114389) (lf 16712114389))) (node (node (lf 88521357615247) (lf 139648580960286) (lf 88521357615247) (lf 88521357615247)) (node (lf 7084401006900703232156) (lf 8191047997842755108872) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 64328745918533) (lf 7231916391796985692180) (lf 64328745918533) (lf 64328745918533)) (node (lf 141304358887647) (lf 129754989428796) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 11208302727) (lf 3522841) (lf 130857453863016) (lf 11208302727)) (node (lf 128105521160329) (lf 136354743648356) (lf 128105521160329) (lf 128105521160329)) (node (lf 1035945575462789254) (lf 8781316788803793485836) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9150666052578913616040) (lf 7674737332057157451802) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 99516339658901) (lf 3342667) (lf 99516339658901) (lf 99516339658901)) (node (lf 1071961176664227982) (lf 9371954888128416448552) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 46734814781461) (lf 8781695091172493295628) (lf 46734814781461) (lf 46734814781461)) (node (lf 70926083956785) (lf 8191345248612301635616) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 18143888187405) (lf 3252619) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526441) (lf 9372026976508780085344) (lf 12953526441) (lf 12953526441)) (node (lf 69825364451415) (lf 8117504219226196017166) (lf 69825364451415) (lf 69825364451415)) (node (lf 140754200461496) (lf 130857453863016) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 8191210140077751713934) (lf 126455380754476) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575599) (lf 114358336749576) (lf 12953575599) (lf 12953575599)) (node (lf 1099005867797004484) (lf 108861583835156) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 70927023743041) (lf 8781587035567761784900) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 900803497552822404) (lf 3506473) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1342130966965370924) (lf 8264843990133075312664) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 128107132035271) (lf 96766418878476) (lf 128107132035271) (lf 128107132035271)) (node (lf 13429788193594314408036) (lf 130852219371546) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 14429659287) (lf 3539287) (lf 14429659287) (lf 14429659287)) (node (lf 132503030849709) (lf 9298023798844391161900) (lf 132503030849709) (lf 132503030849709)) (node (lf 1098995421161226388) (lf 8117261024846317568014) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 132507057660081) (lf 129754184122416) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 121506572230805) (lf 3473791) (lf 121506572230805) (lf 121506572230805)) (node (lf 1548349) (lf 7305541231908302716936) (lf 1548349) (lf 1548349)) (node (lf 70925010329633) (lf 8707908115977032499214) (lf 70925010329633) (lf 70925010329633)) (node (lf 70926889492573) (lf 114361021104176) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 88521357631641) (lf 105565196386356) (lf 88521357631641) (lf 88521357631641)) (node (lf 70922862469153) (lf 103363220307976) (lf 70922862469153) (lf 70922862469153)) (node (lf 1044962122311188646) (lf 140747421515796) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 141304358969569) (lf 114362497499206) (lf 141304358969569) (lf 141304358969569))))) (node (node (node (node (lf 1335429) (lf 3326211) (lf 8781695123058330501190) (lf 1335429)) (node (lf 3154452519) (lf 123158187999296) (lf 3154452519) (lf 3154452519)) (node (lf 9445602264933595545760) (lf 8781587002582412951560) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 66528037642313) (lf 108861986488346) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1215997190170861574) (lf 3506487) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 129754989961356) (lf 8855301932278463594524) (lf 129754989961356) (lf 129754989961356)) (node (lf 1712271) (lf 107761535320076) (lf 1712271) (lf 1712271)) (node (lf 69826572574767) (lf 7231916398394055458848) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 720660063086346376) (lf 3424615) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 134153036562613) (lf 9298023806540972556346) (lf 134153036562613) (lf 134153036562613)) (node (lf 68725987057755) (lf 130851414065166) (lf 68725987057755) (lf 68725987057755)) (node (lf 137455329886418) (lf 122059079008326) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 34636831121435) (lf 116558702215196) (lf 34636831121435) (lf 34636831121435)) (node (lf 95509714830349899919622172) (lf 6936642379230459625480) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1153045214564843680) (lf 96766955749396) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 9445872513900345131196) (lf 8117450201319434911804) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 13221666949) (lf 3244303) (lf 8781695128555888640080) (lf 13221666949)) (node (lf 57727649128457) (lf 131955623329876) (lf 57727649128457) (lf 57727649128457)) (node (lf 116561655931012) (lf 8781695088973470040072) (lf 116561655931012) (lf 116561655931012)) (node (lf 132506789388457) (lf 7305757414586021543962) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 46730922074131) (lf 3342661) (lf 46730922074131) (lf 46730922074131)) (node (lf 61027123585039) (lf 7379535385880762466334) (lf 61027123585039) (lf 61027123585039)) (node (lf 16174948553) (lf 8781587004781436207116) (lf 16174948553) (lf 16174948553)) (node (lf 70926084202577) (lf 114359947362336) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 102265185853586) (lf 3309935) (lf 102265185853586) (lf 102265185853586)) (node (lf 3825639465) (lf 8486529204579442917448) (lf 3825639465) (lf 3825639465)) (node (lf 139103322218653) (lf 7674728318260832927758) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980549813) (lf 1949806) (lf 16980549813) (lf 16980549813))) (node (node (lf 122606352326807) (lf 102265856147496) (lf 122606352326807) (lf 122606352326807)) (node (lf 9298023808193998979228) (lf 6936696422425988169736) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 13134604255219359170628) (lf 8707655917696434176020) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 1153061709118423230) (lf 8707863105269526151228) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 13356032135) (lf 3277083) (lf 140753461313646) (lf 13356032135)) (node (lf 1044936279962468488) (lf 136354877866086) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 40136939708425) (lf 84671790792716) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960547) (lf 8707755000186771390490) (lf 7449960547) (lf 7449960547))) (node (node (lf 117110136348821) (lf 3260753) (lf 117110136348821) (lf 117110136348821)) (node (lf 62125695688749) (lf 8855473075661373751336) (lf 62125695688749) (lf 62125695688749)) (node (lf 64327135043605) (lf 7231790287708884205582) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107241) (lf 8560289137286418513952) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 51129505521677) (lf 3449251) (lf 51129505521677) (lf 51129505521677)) (node (lf 16711622825) (lf 8855473108646722584676) (lf 16711622825) (lf 16711622825)) (node (lf 12913288357932669026390) (lf 9445669792535699652622) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 8523849851) (lf 7305793455477668479024) (lf 8523849851) (lf 8523849851))) (node (node (lf 53328528793629) (lf 102266258800686) (lf 53328528793629) (lf 53328528793629)) (node (lf 12819325087) (lf 127552476479496) (lf 12819325087) (lf 12819325087)) (node (lf 57731273482311) (lf 8707754996888236507156) (lf 57731273482311) (lf 57731273482311)) (node (lf 70926889525345) (lf 129755526299716) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 900812294652502148) (lf 3326251) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 3288702989) (lf 7895918118056491204636) (lf 3288702989) (lf 3288702989)) (node (lf 114912455598217) (lf 114358605185036) (lf 114912455598217) (lf 114912455598217)) (node (lf 13429788193594314358828) (lf 9445723842328297963546) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 14429642887) (lf 3277149) (lf 14429642887) (lf 14429642887)) (node (lf 132503030833321) (lf 9371909854331165917228) (lf 132503030833321) (lf 132503030833321)) (node (lf 1540278906820018198) (lf 7231844330904412749838) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 141303419117745) (lf 1540156) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 88521223348365) (lf 16107044931) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723839311931) (lf 8559919828922833928200) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010214945) (lf 9445804900524521013262) (lf 70925010214945) (lf 70925010214945)) (node (lf 68726792364093) (lf 8781587024572645507120) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 123708011454623) (lf 126455917625396) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691421873) (lf 8707709954294892953608) (lf 106115691421873) (lf 106115691421873)) (node (lf 62129454243941) (lf 8781650059574266019860) (lf 62129454243941) (lf 62129454243941)) (node (lf 141304224686305) (lf 8707800060372300988486) (lf 141304224686305) (lf 141304224686305)))))) (node (node (node (node (node (lf 286725) (lf 9482770506747171700960) (lf 129755660517446) (lf 286725)) (node (lf 864779649745649816) (lf 105565599039546) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115557171377) (lf 8117450172732132589576) (lf 106115557171377) (lf 106115557171377)) (node (lf 62129454243913) (lf 6936696432321592819738) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1206988891270258692) (lf 3309873) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 33538393350157) (lf 6641602571436743295004) (lf 33538393350157) (lf 33538393350157)) (node (lf 8560226109437932765320) (lf 130851279847436) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 138554573168868) (lf 103364830920736) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 31337759285257) (lf 3318163) (lf 31337759285257) (lf 31337759285257)) (node (lf 1080969475564880044) (lf 8855473078959908634670) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 999917328870719638) (lf 9445453619753585475598) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1007733) (lf 108864805060676) (lf 1007733) (lf 1007733))) (node (node (lf 121508719763613) (lf 95667712540696) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570860077) (lf 78074452492296) (lf 68723570860077) (lf 68723570860077)) (node (lf 141302345490641) (lf 84672327663636) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304224768221) (lf 130853695766576) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 872488965) (lf 3211529) (lf 122059750096976) (lf 872488965)) (node (lf 11745435815) (lf 138551351017536) (lf 11745435815) (lf 11745435815)) (node (lf 680003) (lf 130851011411976) (lf 680003) (lf 680003)) (node (lf 132506789404901) (lf 129752707727386) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1812111379) (lf 3350935) (lf 1812111379) (lf 1812111379)) (node (lf 3288719375) (lf 8265105201110486532124) (lf 3288719375) (lf 3288719375)) (node (lf 1826959) (lf 8117459182130410602508) (lf 1826959) (lf 1826959)) (node (lf 13503521126143666995246) (lf 8117414157129253093408) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1269787) (lf 3228009) (lf 1269787) (lf 1269787)) (node (lf 516119) (lf 8855446067257749012544) (lf 516119) (lf 516119)) (node (lf 68725987057749) (lf 8117360104038119899150) (lf 68725987057749) (lf 68725987057749)) (node (lf 8121131061) (lf 1704016) (lf 8121131061) (lf 8121131061))) (node (node (lf 17044242358287) (lf 109961766567966) (lf 17044242358287) (lf 17044242358287)) (node (lf 139100906021045) (lf 84671522357256) (lf 139100906021045) (lf 139100906021045)) (node (lf 15504007331) (lf 1212436) (lf 15504007331) (lf 15504007331)) (node (lf 2089087) (lf 8191246184813662093372) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4764803079) (lf 3195157) (lf 130856648556636) (lf 4764803079)) (node (lf 10920940896786848227336) (lf 125359358771296) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 56630687899719) (lf 7674485122781442850828) (lf 56630687899719) (lf 56630687899719)) (node (lf 136905372803241) (lf 8781496940485470027802) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 83417800140907063963435012) (lf 3342663) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 131404458762415) (lf 8265006128515753967656) (lf 131404458762415) (lf 131404458762415)) (node (lf 6107619411) (lf 129751768203276) (lf 6107619411) (lf 6107619411)) (node (lf 62129722695729) (lf 8781587015776552484896) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 51129505521691) (lf 3482023) (lf 51129505521691) (lf 51129505521691)) (node (lf 3825541145) (lf 9150666034429723279432) (lf 3825541145) (lf 3825541145)) (node (lf 138553297895580) (lf 8781532962685419290638) (lf 138553297895580) (lf 138553297895580)) (node (lf 13872528070710125199416) (lf 130856648556636) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 105014032031887) (lf 131952670539816) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523358271) (lf 8707583853505326350344) (lf 8523358271) (lf 8523358271)) (node (lf 134706081112293) (lf 8781496937186935144468) (lf 134706081112293) (lf 134706081112293)) (node (lf 70927023841393) (lf 8117459212916736180292) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 9740205143286557491204) (lf 3211553) (lf 8707908159957497610334) (lf 9740205143286557491204)) (node (lf 3959791651) (lf 139654083887216) (lf 3959791651) (lf 3959791651)) (node (lf 44535120437257) (lf 87970325725196) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941613) (lf 8560226083593100328986) (lf 1941613) (lf 1941613))) (node (node (lf 7822230220957683957892) (lf 3473749) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62126769446953) (lf 6862999537914772619308) (lf 62126769446953) (lf 62126769446953)) (node (lf 134705007206597) (lf 8707529813608332689422) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303419363505) (lf 9445804910420125663264) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 51131384569869) (lf 3219847) (lf 51131384569869) (lf 51131384569869)) (node (lf 4094124059) (lf 9298276037806919712880) (lf 4094124059) (lf 4094124059)) (node (lf 1144037465621446814) (lf 130851414065166) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 8255266875) (lf 8707746005082144538672) (lf 8255266875) (lf 8255266875))) (node (node (lf 53330676293661) (lf 125356003328046) (lf 53330676293661) (lf 53330676293661)) (node (lf 9371810785588751483038) (lf 96766150443016) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 13208337187768711561254) (lf 8707800032884510294036) (lf 13208337187768711561254) (lf 13208337187768711561254)) (node (lf 70926084087873) (lf 8781641078763290329156) (lf 70926084087873) (lf 70926084087873))))) (node (node (node (node (lf 548871) (lf 9482770504547611443392) (lf 8707854103567829532742) (lf 548871)) (node (lf 1008911880453079192) (lf 131953878499386) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 141300197728417) (lf 8781532959386884407304) (lf 141300197728417) (lf 141300197728417)) (node (lf 57731273269289) (lf 87971265249306) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 11544002701) (lf 3424565) (lf 11544002701) (lf 11544002701)) (node (lf 103915728511117) (lf 7379481341585722294300) (lf 103915728511117) (lf 103915728511117)) (node (lf 745539) (lf 96766418878476) (lf 745539) (lf 745539)) (node (lf 1135039063399366828) (lf 1310752) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 88520954929301) (lf 3375461) (lf 88520954929301) (lf 88520954929301)) (node (lf 33538930286613) (lf 8855274923874838855732) (lf 33538930286613) (lf 33538930286613)) (node (lf 6241869851) (lf 108861181181966) (lf 6241869851) (lf 6241869851)) (node (lf 1666398940121808978) (lf 122058944790596) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 121508719730829) (lf 131951596797976) (lf 121508719730829) (lf 121508719730829)) (node (lf 35738221912093) (lf 78074452492296) (lf 35738221912093) (lf 35738221912093)) (node (lf 123709890896033) (lf 6936696429023057936404) (lf 123709890896033) (lf 123709890896033)) (node (lf 141304224653533) (lf 8707854091473201627184) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 4630618117) (lf 3195149) (lf 140751448047696) (lf 4630618117)) (node (lf 15503515811) (lf 123158724870216) (lf 15503515811) (lf 15503515811)) (node (lf 11953940565910847266882) (lf 8781641045777941495816) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 136905372803303) (lf 7305703371390492999706) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10403094675) (lf 3522881) (lf 10403094675) (lf 10403094675)) (node (lf 61026184060943) (lf 9371954881531346681884) (lf 61026184060943) (lf 61026184060943)) (node (lf 62128917192777) (lf 8781541968785162420236) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946281) (lf 8191237162221244547104) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10404369013426501156891) (lf 3244397) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1515671) (lf 8855464081656258527296) (lf 1515671) (lf 1515671)) (node (lf 12839492374438441861204) (lf 7305757407988951777294) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 7852564533) (lf 129756331606096) (lf 7852564533) (lf 7852564533))) (node (node (lf 86441664369572614550798358) (lf 131951999451166) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 139101174472861) (lf 7674539163777948139528) (lf 139101174472861) (lf 139101174472861)) (node (lf 59930162520133) (lf 129752305074196) (lf 59930162520133) (lf 59930162520133)) (node (lf 14093889002893577273406) (lf 120958896275516) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 4764917767) (lf 3375385) (lf 130856782774366) (lf 4764917767)) (node (lf 101716705222793) (lf 138553498501216) (lf 101716705222793) (lf 101716705222793)) (node (lf 12027736550504384708614) (lf 7674512144379207122956) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9150666052579048063144) (lf 8707745992987516633114) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 99516071190675) (lf 3244363) (lf 99516071190675) (lf 99516071190675)) (node (lf 1071953480082833550) (lf 8855337967672552390696) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 117661972979858) (lf 8781641047976964751372) (lf 117661972979858) (lf 117661972979858)) (node (lf 70926084153425) (lf 127554087092256) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 33537051025421) (lf 3473779) (lf 33537051025421) (lf 33537051025421)) (node (lf 12416622761) (lf 9372026969911710318676) (lf 12416622761) (lf 12416622761)) (node (lf 69825498701911) (lf 8781541969884674048014) (lf 69825498701911) (lf 69825498701911)) (node (lf 141303956185273) (lf 130856782774366) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 8191210140627843104918) (lf 95669054717996) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523341871) (lf 103363220307976) (lf 8523341871) (lf 8523341871)) (node (lf 9003074085041039229124) (lf 8707745989688981749780) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 70927023808609) (lf 114362363281476) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 110512261111943) (lf 3408169) (lf 9445795942803289505896) (lf 110512261111943)) (node (lf 7181131811) (lf 6420169582758764707864) (lf 7181131811) (lf 7181131811)) (node (lf 114912455614661) (lf 8117288045344570212364) (lf 114912455614661) (lf 114912455614661)) (node (lf 68726792478821) (lf 122056126218266) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 5838675991) (lf 3424599) (lf 5838675991) (lf 5838675991)) (node (lf 11216124835161333661736) (lf 7084387488397454164012) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1098999269653364932) (lf 7231817309306648477710) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132507057856689) (lf 1441840) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 121506840682651) (lf 3359103) (lf 121506840682651) (lf 121506840682651)) (node (lf 137451705696443) (lf 76974940848136) (lf 137451705696443) (lf 137451705696443)) (node (lf 53332690051105) (lf 8781641049076476379150) (lf 53332690051105) (lf 53332690051105)) (node (lf 139654890217658) (lf 8117459201921619902512) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 10625756967207516225564) (lf 138550143057966) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738221944865) (lf 8781442887394336833544) (lf 35738221944865) (lf 35738221944865)) (node (lf 128108608413863) (lf 127553281785876) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304359002361) (lf 8781695121958818873412) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 9518817198302440767492) (lf 3227907) (lf 8781650087062056714310) (lf 9518817198302440767492)) (node (lf 811043) (lf 109964048269376) (lf 811043) (lf 811043)) (node (lf 141300197630113) (lf 8781541966586139164680) (lf 141300197630113) (lf 141300197630113)) (node (lf 66527500738633) (lf 96767358402586) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 148436083138566) (lf 3408183) (lf 148436083138566) (lf 148436083138566)) (node (lf 103365905588364) (lf 8855274910680699322396) (lf 103365905588364) (lf 103365905588364)) (node (lf 1712327) (lf 8560136003903971360780) (lf 1712327) (lf 1712327)) (node (lf 62129856929839) (lf 129753110380576) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 101715631349909) (lf 3539301) (lf 101715631349909) (lf 101715631349909)) (node (lf 1387172460663054356) (lf 9371810779537410097204) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 8255135771) (lf 122055320911886) (lf 8255135771) (lf 8255135771)) (node (lf 2056419) (lf 114362497499206) (lf 2056419) (lf 2056419))) (node (node (lf 1302559) (lf 95667980976156) (lf 1302559) (lf 1302559)) (node (lf 68723570810925) (lf 5903624711100845686792) (lf 68723570810925) (lf 68723570810925)) (node (lf 1013431976714698912) (lf 8707583860102396117012) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 139104664395965) (lf 8781713125362212110384) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 13221568645) (lf 3326221) (lf 8707863116264642429008) (lf 13221568645)) (node (lf 1384489) (lf 136352864600136) (lf 1384489) (lf 1384489)) (node (lf 125908377215173) (lf 8781650052977196253192) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108608430249) (lf 8707655920994969059354) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 945840594210685075) (lf 3227973) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 7449600047) (lf 7895981169550786134046) (lf 7449600047) (lf 7449600047)) (node (lf 184725470445649) (lf 8191291194421656813580) (lf 184725470445649) (lf 184725470445649)) (node (lf 70926084202601) (lf 108862389141536) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 86871888846994) (lf 3211631) (lf 86871888846994) (lf 86871888846994)) (node (lf 104465954029718) (lf 9298276011418640646208) (lf 104465954029718) (lf 104465954029718)) (node (lf 12839492374438441811996) (lf 8707709957593427836942) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16712114357) (lf 1818718) (lf 16712114357) (lf 16712114357))) (node (node (lf 105014166282395) (lf 94569274638376) (lf 105014166282395) (lf 105014166282395)) (node (lf 9298023808194401697964) (lf 8707556831907562078216) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 107598678076773038304280644) (lf 7305703368091958116372) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 141304358756543) (lf 130854501072956) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 13355786375) (lf 3162395) (lf 140753058660456) (lf 13355786375)) (node (lf 828759099802173576) (lf 138553766936676) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1646665) (lf 5903651734897633214476) (lf 1646665) (lf 1646665)) (node (lf 7449976939) (lf 108861986488346) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108525703317) (lf 3178833) (lf 117108525703317) (lf 117108525703317)) (node (lf 1450033) (lf 8486529186987256873000) (lf 1450033) (lf 1450033)) (node (lf 64327672045637) (lf 81373390077966) (lf 64327672045637) (lf 64327672045637)) (node (lf 111225898279995991999184944) (lf 8560280130087163756576) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 33537319477269) (lf 3375481) (lf 33537319477269) (lf 33537319477269)) (node (lf 12953526425) (lf 9298276029010826690656) (lf 12953526425) (lf 12953526425)) (node (lf 52232909938719) (lf 8560226076996030562318) (lf 52232909938719) (lf 52232909938719)) (node (lf 136905574121656) (lf 130857722298476) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 1318945) (lf 131952938975276) (lf 1318945) (lf 1318945)) (node (lf 12953575583) (lf 1114120) (lf 12953575583) (lf 12953575583)) (node (lf 1099008066820260036) (lf 8117459186528457113620) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 70927023611969) (lf 120959433146436) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 900812293645844612) (lf 3162411) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1342130966965354530) (lf 8264952076524132401176) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 114912455614601) (lf 103363488743436) (lf 114912455614601) (lf 114912455614601)) (node (lf 13429734148749317144620) (lf 140747824168986) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10671546515) (lf 3178845) (lf 10671546515) (lf 10671546515)) (node (lf 106114751783081) (lf 9371810775139363586092) (lf 106114751783081) (lf 106114751783081)) (node (lf 1098999269653250196) (lf 8781343811501069385742) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 141303419314385) (lf 130853695766576) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 103914386186381) (lf 3178881) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738222026805) (lf 76974940848136) (lf 35738222026805) (lf 35738222026805)) (node (lf 70925010313297) (lf 8781695092272004923406) (lf 70925010313297) (lf 70925010313297)) (node (lf 70926889492541) (lf 8117504237917893689392) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 106113677910173) (lf 109963242962996) (lf 106113677910173) (lf 106113677910173)) (node (lf 96718788228421268288241712) (lf 8117414143935113560072) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1071984270166769830) (lf 8191345242015231868948) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 141304224751857) (lf 8117504250012521594950) (lf 141304224751857) (lf 141304224751857))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 9445777909713082318918) (lf 1204359)) (node (lf 6912548903) (lf 125357211287616) (lf 6912548903) (lf 6912548903)) (node (lf 9445602264933595480224) (lf 120955406614536) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 66528037642281) (lf 114359544709146) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 96217938911367) (lf 3522871) (lf 96217938911367) (lf 96217938911367)) (node (lf 1062952877965025420) (lf 9371810766343270563868) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1827015) (lf 8191237151226128269324) (lf 1827015) (lf 1827015)) (node (lf 61030076833839) (lf 96767761055776) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 828750302635278484) (lf 3457383) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1098981675520925844) (lf 8855464078357723643962) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 53332555816989) (lf 140747018862606) (lf 53332555816989) (lf 53332555816989)) (node (lf 2007157) (lf 127556637229126) (lf 2007157) (lf 2007157))) (node (node (lf 52229017165851) (lf 123155772080156) (lf 52229017165851) (lf 52229017165851)) (node (lf 95509714816837451367415836) (lf 81372987424776) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1153045214430625952) (lf 103364025614356) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 9445872513900345000124) (lf 8781532987974186729532) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1105927) (lf 3260687) (lf 8781713142954398154832) (lf 1105927)) (node (lf 57728185999369) (lf 138552693194836) (lf 57728185999369) (lf 57728185999369)) (node (lf 125357748953220) (lf 9445777875628221857800) (lf 125357748953220) (lf 125357748953220)) (node (lf 136904835899593) (lf 103364428267546) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 46731190509587) (lf 3162439) (lf 46731190509587) (lf 46731190509587)) (node (lf 91277957943850287122137102) (lf 8265006123018195828766) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 132506252353737) (lf 9445669791436188024844) (lf 132506252353737) (lf 132506252353737)) (node (lf 70926084202545) (lf 8117504229121800667168) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1286173) (lf 3342703) (lf 1286173) (lf 1286173)) (node (lf 3825639449) (lf 8855464086054305038408) (lf 3825639449) (lf 3825639449)) (node (lf 139103053717661) (lf 107761669537806) (lf 139103053717661) (lf 139103053717661)) (node (lf 16443547861) (lf 2097280) (lf 16443547861) (lf 16443547861))) (node (node (lf 105014166282383) (lf 105564391079976) (lf 105014166282383) (lf 105014166282383)) (node (lf 1564735) (lf 7674566185375712411656) (lf 1564735) (lf 1564735)) (node (lf 13134604257418583777348) (lf 8781442893991406600212) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 1153061708313116862) (lf 8707908141265799938108) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 7305658333200028598407) (lf 3293467) (lf 8707863122861712195676) (lf 7305658333200028598407)) (node (lf 1044936280432255112) (lf 138553901154406) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 57729796874311) (lf 8117261023746805940236) (lf 57729796874311) (lf 57729796874311)) (node (lf 8255299691) (lf 8781541976481743814682) (lf 8255299691) (lf 8255299691))) (node (node (lf 6641530511650192507012) (lf 3293521) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737416622121) (lf 9150620980841263448104) (lf 35737416622121) (lf 35737416622121)) (node (lf 12544308438262509879316) (lf 7305577264003856629774) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 141303419363565) (lf 8781650066171335786528) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 51131384602653) (lf 3473785) (lf 51131384602653) (lf 51131384602653)) (node (lf 16711622809) (lf 9150621013826612281444) (lf 16711622809) (lf 16711622809)) (node (lf 12913153249393756520478) (lf 120955809267726) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 8389615707) (lf 7674728336952530599984) (lf 8389615707) (lf 8389615707))) (node (node (lf 35736342749209) (lf 105564793733166) (lf 35736342749209) (lf 35736342749209)) (node (lf 17114325179) (lf 129751499767816) (lf 17114325179) (lf 17114325179)) (node (lf 61029942616135) (lf 8781541973183208931348) (lf 61029942616135) (lf 61029942616135)) (node (lf 70926889525313) (lf 130855037943876) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1155085) (lf 3440943) (lf 1155085) (lf 1155085)) (node (lf 7315267629) (lf 8264852999531353325596) (lf 7315267629) (lf 7315267629)) (node (lf 128106595131529) (lf 1146892) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104396091621) (lf 8707863086577828479002) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7895918115861830975622) (lf 3293533) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132504104607917) (lf 9371954890327439704108) (lf 132504104607917) (lf 132504104607917)) (node (lf 122060220809414) (lf 7674566188674247294990) (lf 122060220809414) (lf 122060220809414)) (node (lf 9445818464107210014896) (lf 120958896275516) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 103914654638229) (lf 1080956277062393896) (lf 103914654638229) (lf 103914654638229)) (node (lf 33539064504365) (lf 8707493781512778776584) (lf 33539064504365) (lf 33539064504365)) (node (lf 12987084341976450695200) (lf 5903651739295679725588) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 114852675792889672658419772) (lf 120958090969136) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 106113677893785) (lf 131953475846196) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115691421857) (lf 8781496930589865377800) (lf 106115691421857) (lf 106115691421857)) (node (lf 66527500755045) (lf 9445732846229017837588) (lf 66527500755045) (lf 66527500755045)) (node (lf 141304224686273) (lf 8781587036667273412678) (lf 141304224686273) (lf 141304224686273)))))) (node (node (node (node (node (lf 548869) (lf 9482770506747171700928) (lf 130855172161606) (lf 548869)) (node (lf 1008894837821505688) (lf 109963645616186) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 106115557171361) (lf 8191237149027105013768) (lf 106115557171361) (lf 106115557171361)) (node (lf 62129454243881) (lf 7231844337501482516506) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 94568470126724) (lf 3326257) (lf 94568470126724) (lf 94568470126724)) (node (lf 59927477755949) (lf 6862963500321660567580) (lf 59927477755949) (lf 59927477755949)) (node (lf 1044945627757707400) (lf 140746884644876) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 131957302001836) (lf 107762877497376) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 31338296188937) (lf 3342687) (lf 31338296188937) (lf 31338296188937)) (node (lf 1080969475564880040) (lf 9298194936729743179822) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 6376104027) (lf 96766553096206) (lf 6376104027) (lf 6376104027)) (node (lf 958563) (lf 114362363281476) (lf 958563) (lf 958563))) (node (node (lf 103914386137229) (lf 109961363914776) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738221977645) (lf 6936615357632695353352) (lf 35738221977645) (lf 35738221977645)) (node (lf 123710025113761) (lf 8117261028144852451348) (lf 123710025113761) (lf 123710025113761)) (node (lf 139105067180253) (lf 140749300564016) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1409359877) (lf 3227913) (lf 127557308317776) (lf 1409359877)) (node (lf 11342766215) (lf 139650862661696) (lf 11342766215) (lf 11342766215)) (node (lf 811075) (lf 140746616209416) (lf 811075) (lf 811075)) (node (lf 136904835916005) (lf 130852219371546) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1812127763) (lf 3375425) (lf 1812127763) (lf 1812127763)) (node (lf 7449485359) (lf 9371909845535072895004) (lf 7449485359) (lf 7449485359)) (node (lf 1958031) (lf 8191246158425383026700) (lf 1958031) (lf 1958031)) (node (lf 13503584177088541573166) (lf 8560136014899087638560) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 50029859676187) (lf 3309929) (lf 50029859676187) (lf 50029859676187)) (node (lf 1396149973103722518) (lf 9150593972437638709312) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 53332555767837) (lf 8707655914397899292686) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389566565) (lf 120960238452816) (lf 8389566565) (lf 8389566565))) (node (node (lf 34636696870927) (lf 123155906297886) (lf 34636696870927) (lf 34636696870927)) (node (lf 139100906021037) (lf 6493947543058389352456) (lf 139100906021037) (lf 139100906021037)) (node (lf 126459139874978) (lf 120956211920916) (lf 126459139874978) (lf 126459139874978)) (node (lf 70927023726687) (lf 8707755018878469062716) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1543626759) (lf 3227925) (lf 140752253354076) (lf 1543626759)) (node (lf 97318121824393) (lf 126458870415456) (lf 97318121824393) (lf 97318121824393)) (node (lf 12027736550504451858498) (lf 78074720927756) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 132506789159081) (lf 7674728324857902694426) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 83418980732527781374738436) (lf 3375433) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 131403519221903) (lf 8265042157312772997160) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430150867) (lf 130851279847436) (lf 14430150867) (lf 14430150867)) (node (lf 70926084186193) (lf 9445669802431304302624) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 15944730714125) (lf 3359091) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120639529) (lf 9298239987019668127816) (lf 8120639529) (lf 8120639529)) (node (lf 1135030266232471708) (lf 108861181181966) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1693423836756607032) (lf 140752253354076) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 122606218076303) (lf 136350717116456) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228341807) (lf 8781370829800298774536) (lf 4228341807) (lf 4228341807)) (node (lf 130307766132933) (lf 7674728321559367811092) (lf 130307766132933) (lf 130307766132933)) (node (lf 70927023841377) (lf 8191246189211708604484) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 9740205152082650513412) (lf 3277089) (lf 8781713150650979549278) (lf 9740205152082650513412)) (node (lf 7181017123) (lf 138555109113976) (lf 7181017123) (lf 7181017123)) (node (lf 57729259970569) (lf 7305631306099873546252) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129722712165) (lf 8707800036183045177370) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 7822230220957885309060) (lf 3490133) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11215908654132681343016) (lf 7084360466799689891884) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 121510330671253) (lf 8781316789903305113614) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507191877809) (lf 107763951239216) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 88521223397525) (lf 3375485) (lf 88521223397525) (lf 88521223397525)) (node (lf 105016045559963) (lf 9372063014101892137072) (lf 105016045559963) (lf 105016045559963)) (node (lf 1843297) (lf 140747018862606) (lf 1843297) (lf 1843297)) (node (lf 17114833147) (lf 8781532981377116962864) (lf 17114833147) (lf 17114833147))) (node (node (lf 10625612834976808796184) (lf 126455514972206) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1581121) (lf 8117360100739585015816) (lf 1581121) (lf 1581121)) (node (lf 13208364209916567142438) (lf 8781587009179482718228) (lf 13208364209916567142438) (lf 13208364209916567142438)) (node (lf 116061638510497148659695712) (lf 9445723865418042146884) (lf 116061638510497148659695712) (lf 116061638510497148659695712))))) (node (node (node (node (lf 286739) (lf 9482761497348356702400) (lf 8781641079862801956934) (lf 286739)) (node (lf 1008911880453062808) (lf 136351925076026) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 106115288670369) (lf 7674737322161552801800) (lf 106115288670369) (lf 106115288670369)) (node (lf 66528037642341) (lf 8117288053041151606810) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 94568470126724) (lf 3473717) (lf 94568470126724) (lf 94568470126724)) (node (lf 130304812916909) (lf 8264952078723155656732) (lf 130304812916909) (lf 130304812916909)) (node (lf 876611) (lf 8781442889593360089100) (lf 876611) (lf 876611)) (node (lf 1957999) (lf 120957017227296) (lf 1957999) (lf 1957999))) (node (node (lf 84122774184073) (lf 3391845) (lf 84122774184073) (lf 84122774184073)) (node (lf 1387141674337476628) (lf 9297996781644673400884) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 8255168603) (lf 114358739402766) (lf 8255168603) (lf 8255168603)) (node (lf 2056437) (lf 129755526299716) (lf 2056437) (lf 2056437))) (node (node (lf 8117288054694580748428) (lf 138548666662936) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 68723839311917) (lf 8190993954647226564616) (lf 68723839311917) (lf 68723839311917)) (node (lf 141302345474209) (lf 7674566191972782178324) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304224653501) (lf 8781641067768174051376) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 4630683653) (lf 3244301) (lf 8191345275000580702288) (lf 4630683653)) (node (lf 11745419399) (lf 125357748158536) (lf 11745419399) (lf 11745419399)) (node (lf 11953868501719538221060) (lf 9445723832432693313544) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 132506789404841) (lf 7674638252865355120666) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 14161191059) (lf 3547567) (lf 14161191059) (lf 14161191059)) (node (lf 3154436111) (lf 8855464061865049227292) (lf 3154436111) (lf 3154436111)) (node (lf 1513271053890756680) (lf 9445624755439914237964) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 70926084202605) (lf 8560172043696106668064) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10404369013426366930962) (lf 3309933) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1564839) (lf 9150666030031676768320) (lf 1564839) (lf 1564839)) (node (lf 12839366271999406669852) (lf 103363622961166) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980582645) (lf 130855843250256) (lf 16980582645) (lf 16980582645))) (node (node (lf 86441664369572064459407374) (lf 136350046027806) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 139100905971869) (lf 84671522357256) (lf 139100905971869) (lf 139100905971869)) (node (lf 64328745951333) (lf 130851816718356) (lf 64328745951333) (lf 64328745951333)) (node (lf 141304358985967) (lf 122058407919676) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 9597689991) (lf 3408153) (lf 140752387571806) (lf 9597689991)) (node (lf 128105521225897) (lf 139653010145376) (lf 128105521225897) (lf 128105521225897)) (node (lf 15503794375) (lf 81373255860236) (lf 15503794375) (lf 15503794375)) (node (lf 8855486620552901755048) (lf 8781532969282489057306) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 117108525670547) (lf 3260747) (lf 117108525670547) (lf 117108525670547)) (node (lf 1071961176731410574) (lf 9150485872852442087464) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1744981) (lf 8781650055176219508748) (lf 1744981) (lf 1744981)) (node (lf 70926084153393) (lf 129753110380576) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 51129237069837) (lf 3506547) (lf 51129237069837) (lf 51129237069837)) (node (lf 12416622745) (lf 9150666047623862812768) (lf 12416622745) (lf 12416622745)) (node (lf 53332690001951) (lf 9445624756539425865742) (lf 53332690001951) (lf 53332690001951)) (node (lf 140754200461544) (lf 140752387571806) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 8191210140627843104910) (lf 109962706092076) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8523341855) (lf 107761266884616) (lf 8523341855) (lf 8523341855)) (node (lf 1099008067021611234) (lf 8781532965983954173972) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70927023808577) (lf 8117504248913009967172) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 110512261243017) (lf 3424553) (lf 9445804952201567518828) (lf 110512261243017)) (node (lf 1342104577880981538) (lf 7084252369413516525592) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 128106595147973) (lf 8560009903114404757516) (lf 128106595147973) (lf 128106595147973)) (node (lf 68727060930661) (lf 127553684439066) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5838725143) (lf 3473751) (lf 5838725143) (lf 5838725143)) (node (lf 97318524526761) (lf 8855274919476792344620) (lf 97318524526761) (lf 97318524526761)) (node (lf 990909030104334484) (lf 7674539167076483022862) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 141303419347153) (lf 120958090969136) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 86322065875085) (lf 3383707) (lf 86322065875085) (lf 86322065875085)) (node (lf 137451571470490) (lf 6493884492663606050824) (lf 137451571470490) (lf 137451571470490)) (node (lf 70925010329681) (lf 9445723835731228196878) (lf 70925010329681) (lf 70925010329681)) (node (lf 2072701) (lf 8191246178216592326704) (lf 2072701) (lf 2072701))) (node (node (lf 10625756967207516225560) (lf 139649654702126) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 70922862567473) (lf 7231970428395444469768) (lf 70922862567473) (lf 70922862567473)) (node (lf 1071984270166999238) (lf 129752305074196) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 141304359002337) (lf 8781713136357328388164) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 9445732873716808532038) (lf 1106053)) (node (lf 15167963299) (lf 116561118134336) (lf 15167963299) (lf 15167963299)) (node (lf 7121298999747529801888) (lf 114358336749576) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 66527500738601) (lf 103364428267546) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 148437156880390) (lf 3424567) (lf 148437156880390) (lf 148437156880390)) (node (lf 129754989985965) (lf 7379562406379015110684) (lf 129754989985965) (lf 129754989985965)) (node (lf 1827025) (lf 8781496932788888633356) (lf 1827025) (lf 1827025)) (node (lf 69826572574823) (lf 130852622024736) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 101715094446217) (lf 3359079) (lf 101715094446217) (lf 101715094446217)) (node (lf 103916265447573) (lf 9372026952319524274228) (lf 103916265447573) (lf 103916265447573)) (node (lf 1810525) (lf 127552879132686) (lf 1810525) (lf 1810525)) (node (lf 2056403) (lf 1622086) (lf 2056403) (lf 2056403))) (node (node (lf 18144022454295) (lf 98966515908636) (lf 18144022454295) (lf 18144022454295)) (node (lf 68723570745373) (lf 81372987424776) (lf 68723570745373) (lf 68723570745373)) (node (lf 1153045214564941984) (lf 8781370836397368541204) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 139104127525053) (lf 7305793462074738245692) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 10000375941) (lf 3162383) (lf 8781650092559614853200) (lf 10000375941)) (node (lf 26940786663433) (lf 138551887888456) (lf 26940786663433) (lf 26940786663433)) (node (lf 125908377182341) (lf 9445732839631948070920) (lf 125908377182341) (lf 125908377182341)) (node (lf 136905372803301) (lf 8781442897289941483546) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1220629) (lf 3260741) (lf 1220629) (lf 1220629)) (node (lf 7449468943) (lf 8264916051025648255006) (lf 7449468943) (lf 7449468943)) (node (lf 1513271053890756680) (lf 8560226075896518934540) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 62129856913489) (lf 8117459193125526880288) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 102265185861787) (lf 3244399) (lf 102265185861787) (lf 102265185861787)) (node (lf 1515577) (lf 9372062987713613070400) (lf 1515577) (lf 1515577)) (node (lf 139103322218709) (lf 8781496933888400261134) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980549861) (lf 1900648) (lf 16980549861) (lf 16980549861))) (node (node (lf 122606352326811) (lf 95668786282536) (lf 122606352326811) (lf 122606352326811)) (node (lf 9298023808194401697948) (lf 8781343808202534502408) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 13134604257418583777378) (lf 7674638249566820237332) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 1153061709118554334) (lf 140750105870396) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 10134610055) (lf 3195163) (lf 130857722298476) (lf 10134610055)) (node (lf 1044936280432255142) (lf 139653278580836) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 44535120453701) (lf 7305604284502109274124) (lf 44535120453701) (lf 44535120453701)) (node (lf 8255283307) (lf 8117459189826991996954) (lf 8255283307) (lf 8255283307))) (node (node (lf 99516071190661) (lf 3211601) (lf 99516071190661) (lf 99516071190661)) (node (lf 26941189365801) (lf 8855464068462118993960) (lf 26941189365801) (lf 26941189365801)) (node (lf 51132995510293) (lf 6493920524759159963662) (lf 51132995510293) (lf 51132995510293)) (node (lf 111225344864161882050265136) (lf 8781641058972081029152) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 51129505521685) (lf 3408249) (lf 51129505521685) (lf 51129505521685)) (node (lf 16711688377) (lf 9372063005305799114848) (lf 16711688377) (lf 16711688377)) (node (lf 69825364451359) (lf 8707800029585975410702) (lf 69825364451359) (lf 69825364451359)) (node (lf 140754200363192) (lf 140753461313646) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 18144022470681) (lf 138550008840236) (lf 18144022470681) (lf 18144022470681)) (node (lf 17114341567) (lf 120955406614536) (lf 17114341567) (lf 17114341567)) (node (lf 1099008067021611204) (lf 8191246162823429537812) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 70926889590897) (lf 122058944790596) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 7379454317793297612932) (lf 3195179) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1417261) (lf 8264979098121896673304) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 107761535320076) (lf 128106595147913) (lf 128106595147913)) (node (lf 13429788193594314407980) (lf 8191345245313766752282) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 14429642899) (lf 3195229) (lf 14429642899) (lf 14429642899)) (node (lf 132503030849705) (lf 8486403088396713525292) (lf 132503030849705) (lf 132503030849705)) (node (lf 1761367) (lf 87970459942926) (lf 1761367) (lf 1761367)) (node (lf 141303419314353) (lf 107764756545596) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 121506572230797) (lf 3309953) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738222026797) (lf 8117197971152999383048) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332555735073) (lf 9445777878926756741134) (lf 53332555735073) (lf 53332555735073)) (node (lf 70926889361469) (lf 8191291214212866113584) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 106113677910169) (lf 123157382692916) (lf 106113677910169) (lf 106113677910169)) (node (lf 96718788228421268288241696) (lf 8191201120230085984264) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1071983720075411622) (lf 8781641052375011262484) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 141304224751841) (lf 8191291226307494019142) (lf 141304224751841) (lf 141304224751841))))) (node (node (node (node (lf 1335443) (lf 3547567) (lf 8781713137456840015942) (lf 1335443)) (node (lf 3154436131) (lf 126456722931776) (lf 3154436131) (lf 3154436131)) (node (lf 9445602263833815416992) (lf 122054918258696) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 62129453998121) (lf 1261594) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11745353871) (lf 3195197) (lf 11745353871) (lf 11745353871)) (node (lf 1433647) (lf 7822320292945868685340) (lf 1433647) (lf 1433647)) (node (lf 1958087) (lf 8781532961585907662860) (lf 1958087) (lf 1958087)) (node (lf 69826438324271) (lf 8781442900588476366880) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 828746454143238280) (lf 3506535) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 134152768102548) (lf 9372026955618059157562) (lf 134152768102548) (lf 134152768102548)) (node (lf 68725718605909) (lf 7231916388498450808846) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389599349) (lf 129755660517446) (lf 8389599349) (lf 8389599349))) (node (node (lf 18144022421519) (lf 131951865233436) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115557187757) (lf 8117233999950018412552) (lf 106115557187757) (lf 106115557187757)) (node (lf 6913040483) (lf 107762072190996) (lf 6913040483) (lf 6913040483)) (node (lf 9445872513899808129212) (lf 9445615774628938547260) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1006706695) (lf 3293455) (lf 122060555403356) (lf 1006706695)) (node (lf 10920940896786848227366) (lf 123159664394326) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1026937276696404100) (lf 8781713103371979554824) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 136904835899561) (lf 8117414153830718210074) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 29139004497941) (lf 3211591) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318524477583) (lf 9371954882630858309662) (lf 97318524477583) (lf 97318524477583)) (node (lf 131956429430984) (lf 120955675049996) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129856716849) (lf 8191291205416773091360) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 18143888236565) (lf 3375473) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120639541) (lf 9150611991234194735176) (lf 8120639541) (lf 8120639541)) (node (lf 138553499295956) (lf 8117450176030667472910) (lf 138553499295956) (lf 138553499295956)) (node (lf 16443547829) (lf 122060555403356) (lf 16443547829) (lf 16443547829))) (node (node (lf 122606352326799) (lf 109962437656616) (lf 122606352326799) (lf 122606352326799)) (node (lf 4362592315) (lf 87970057289736) (lf 4362592315) (lf 4362592315)) (node (lf 130307766132963) (lf 7231970434992514236436) (lf 130307766132963) (lf 130307766132963)) (node (lf 1148555359906676926) (lf 8781695117560772362300) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1122313) (lf 3326235) (lf 9445732885811436437596) (lf 1122313)) (node (lf 3154485283) (lf 139653412798566) (lf 3154485283) (lf 3154485283)) (node (lf 44535120453641) (lf 8191048000041778364428) (lf 44535120453641) (lf 44535120453641)) (node (lf 909419) (lf 114359544709146) (lf 909419) (lf 909419))) (node (node (lf 7822122132367603810436) (lf 3342673) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62125695688745) (lf 9150666016837537234984) (lf 62125695688745) (lf 62125695688745)) (node (lf 121510330785989) (lf 7674512145478718750734) (lf 121510330785989) (lf 121510330785989)) (node (lf 132507192107185) (lf 9445732852826087604256) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 33537050976269) (lf 3506553) (lf 33537050976269) (lf 33537050976269)) (node (lf 9150449853405299277976) (lf 9150666049822886068324) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 12913288357932669026334) (lf 122055320911886) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 8389615675) (lf 107763951239216) (lf 8389615675) (lf 8389615675))) (node (node (lf 53328528793625) (lf 109962840309806) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819226783) (lf 130851011411976) (lf 12819226783) (lf 12819226783)) (node (lf 61029808365639) (lf 114359142055956) (lf 61029808365639) (lf 61029808365639)) (node (lf 70926621089889) (lf 140750642741316) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 147336437276676) (lf 3522863) (lf 147336437276676) (lf 147336437276676)) (node (lf 4094009357) (lf 9371657643955939688476) (lf 4094009357) (lf 4094009357)) (node (lf 128107132035209) (lf 120955675049996) (lf 128107132035209) (lf 128107132035209)) (node (lf 132507057823917) (lf 8781650062872800903194) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1253401) (lf 3342685) (lf 1253401) (lf 1253401)) (node (lf 864788446912544936) (lf 9372026947921477763116) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 122060220809366) (lf 87970459942926) (lf 122060220809366) (lf 122060220809366)) (node (lf 8892402629997261095088) (lf 127555966140476) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 121506840682645) (lf 1008911876090257472) (lf 121506840682645) (lf 121506840682645)) (node (lf 33539064504349) (lf 8781280757807751200776) (lf 33539064504349) (lf 33539064504349)) (node (lf 123710025212113) (lf 84672327663636) (lf 123710025212113) (lf 123710025212113)) (node (lf 114852675792889672658288700) (lf 122057602613296) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 123705863938201) (lf 136351522422836) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115691323553) (lf 7305793433487435923464) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731273498697) (lf 8781695095570539806740) (lf 57731273498697) (lf 57731273498697)) (node (lf 141304224555201) (lf 120959567364166) (lf 141304224555201) (lf 141304224555201)))))))
set_option maxRecDepth 524288 in
private def p36556 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x120c32751e3a3c605040ad8e3ea3c73a940a78e04a3c308ec03451df904a20b64b2882c9f3f0fcc7db49399f361dcc7cf48fb91f624e445b51dd80ba00828edc1b3232147663bd8676a197432c1754c6d809e00cc0384c5da352150a62acc5502b2050c0ae8c5c98ab31b40b2815118a931b6636814d1c1d475e3bb9042a3ab289c50d87cd1445474e3ba877b1add0c2e18580e2a3a3047419582caa39f0fb4175491b92b6246a443c8a5110d4736097800f04e9472e3ba8f30a393131c38d474d8e9a201a8e3c23b215925264a4870ca38b00dc0b780ad01c9225644a8326a387050c62c51c188fa45d28dfc14302aa360a8dec02d0b6242e28b8c0f122e146ee29791b9a32e235a495c92b12ca235a422c82500d72594422406980d600040344b738056009c5b9484792a6211a8dbc0a5025d215642a8963116123b64ad88eca36b089416551b390aa258c43151b1809e00c403a51af83e2237c434c8a510d146b61f681ec91c705fc2738546909f213c47151ab8e5e1e828d4c76906d9469e0188088a34b0a94175489f92ca227a8d1c56b0a6146860898072a33f045419a519d88f645d28cdc12b001e42aa450c939114146661438285195520d6452883490cf24e4433488391060baa8cbc96511ed225e44b8326a32b1ce43cd519382ba14c28c8c0ad0269463e0c18088a31b0094040518b8ace150a493c927086146262bd9046a30f0094033485b9272216a8c2c03500ed460e1449181a2fa02028bfc77b0516059433b8325010523f633b8413925e23f2201c40308260cd28bec3250ced45ee81f85771d9522164828884a2f3237c258513b805a44ea047c019011d45de129811700ed45d601d84e7087545ce015815300fd45c603a807306b204728b7c1b9037a0cd28b6c21d20e145ae2bb84b6a2d300ac04283250ce924be482892ea2cf03dc27f47bb87ba1eea8b2c3a70ed21e6a1d1c3a30635458e0328837906e258c41141d3865a0ca40e951618b06150a469c8d30925457e45988d6a2bb00b48adc08122b312c48abc835114a237a8aac3db06d54486040882f00ce209e4a9882692db44844b651538cee454641c914f92ca24aa8a6d1150625452e1ae90a883930cb419481c8914f229c4b7c96f12d945261ad8750a28f14440d4812aa28b02940955143907222ce4b288b2a28304ac89fd087105544ee89d807ea27b131c280513b885e44e641a88a5117525ae4608953107522b645688af12d522364ad888ca26f08a42f9513585ea0b32899c5bf0e3544c60e78312a25f0d6c888512d8c7e1d42895c22505a5426611f8327213221aa894c73b063d437619390dd10c1449e33f829aa24b1d9c3db512392d2238a4afc95f021544864b7895490e32514438511f915625664ad895892bf20744af41cf9116255a0e5c1cb0662073a88ec1e9223720b44a3c96510c91e6638a8798903f207c45648ef91de24764a2891c909f25a442748219042251c38651199116213a88bc5a10be54456454888b92d2222a3ddc76b0f75224e4108893064d21be455895b10dd245e4b78916a227042419390991099427e84f9080a2231cbc3a84943928a250a6bec15b1af9443e39f831e85830b0419a510d81fa0cd2428c14f0282364a40ec81d10a1442e22b8bcea2133bcc1418c72a20f245c4b7886aa20b0a0c32c867691d325bc47442cf8ece1ee2166c2cd065e0b3a424c17f041d1e8e49c88488f3f1e8c387879ea2071da41b7510181e6131c27f50ff8e62435a87ec7370f4243ee38a85ce8baf0f041fc83272132229a2e8c22d0b4a17c220fc70f0e2e13c2091c5d10e22175a08dc123065a046a20ec41f0652107287cc35b0e661d5287bcb2b16a61f845ab4b6586520cbc12d4b2f965e2d943e48b66a1eb05fc2738540a1e7060c878c0390111173639e85cca1df0f5c3dd50ed8242047c875c17b21cd43a606a90e7806e0222493c8b90c46206640c8926a1cb24b445ac953116910661978418a1c700dc0c48088a1c30d5c3ab50df807210f243ec2bd064e21f486ec95b112d436e01c808aa1b30d6c3ab44f5a1b20cc43de44ef89de1c4c27a50d989fe1c5c3db425d845217d212cc2590656097286bc35b0ea943561ae8756a1a70d743aa50d1846216842f850cf8e621d3a866c2e9219720b44b28882a15b118485646c58d8a431a43ac96310e9432621085b1005210c2863c5b10ce9431628381650ef6020c29890c39062430649c88faa17f066485ec04b012921e640c8878a1770d4c12a50b98862205e40b88b4a16f126424d82d290ef259443b50b5809642ce1568096a163025c841d08310ed42be3bd8678a15b011403350ab8cbe0a9c13850a98e5e1d4a853c25100e9429603a807321470d6412b50a189f2427e38688eb12d2252240bc817105e020245ec963117942763598674a137196433a488986220c9c444909992de224a84bc29f0d560c0a84ac10303d1424e2d89054a123012c04b508f805a0202846c82b2117258c41b508982220cd2843c96310a9421642b908392ca20e2192c92f120a20ca191c323064a0fda484c90b1211420626084f881a3032c0688020a0f31cac3389078a0ef03cc280849d20ed41fe11885f6a0fb17ec2ff8b44a0f708a42f850798bf6167c2db507781e613fa83ac24f04920cd2839c33906ea0fd2838c59f0bc5) (ReplayFast.packedGroup 6 0x4aa0e2c153258e4c220e1c1c50385234647388d0a65b13042cf84dd0b6e244c4725123843a441c8b648eb898213e426e912311d54cae8d981e8a4f314340cc927902554ca608b9204a64f028c0635325820e22744795323a63207a4433883ca643043c19a531f80b60cd298ec19901294c6e05280c6a633068c04a5317809606640a09315812a423403f44e98f2613a42a253138a8a04e4988c3db2351039e073871aa61f0a0c4a5530d807e0192985d2e900fd4c260818064a60f112c4b58094a60b171c86f53038bd6193a980c29101194bfe89c923ea5fb17b422952fb8f1a42a2968c73525a14be60d4894ca5ef171c91052e7a5ce424297ac35304ad4bce0d48098a5e303743a080dea51b127c94652ef8b1e150a976c5dd088d4bae04092e9a27210c2973c83925cb20b404052e381ba037c3a0831aa5c31cfc19052df814a051c8a352dd8de24b6e3c68688a5b31dbc29652d78cbe232296ac8c912054b4e11a80668bd31c6c2d3c5e90b4d4b461a8875281cf02bc26640e181ce006407052cfa31a477c8c352cd8b3e08742f1872b2597246448785b6a593051c8a252c7a3be01fa962c16109ae44ea961c1a901294b0641592bfa1164a8295ed08d21214aee4168084a50300d494052b98d4a24d449b8877118242ac95bc00b08954ad602781f3037a06e4959c96500e14ac63c6868492b720cc41588792116256a946c055006a11c49409221087601d42e185c7048e17c494652af89ae10ba956d2a1107220b404152ab8522436a954c82b01094a9e407880d254b1d9c3df513387ba1dac3df45c58b8a44ca951c5b712262332950c2a521214a7e15b91da90272474409529d8dbe1a1a94dc85b09254a662d48686a52f1b6c343521d8476119c033921d085d4a563768480a527141c297508982324222948c83500fd4a3e45e88b0a51b254422951efa3de22fa945c7390f394a2626780c6a50f22f441152858dda171c34352838d1614f422050e5805e4392940c47100aa01ca93fc0a5029604aa93ec195116249ee8458094a4f3216c41e8094a4ef06d409c927586da46a438b92738e1e13cc2a252718ee61b2433d466d8cda14ca937c8b10a1a2262936c43b24d71cf42e752698ee61b2433b5267854a499441c8096a4cb21dc32c82a51192004c13852639036234a930d21d0861497e06f873f069e0c6a92dd25b04e149769028070a1cb19d4872923ea4b721ec4695259807e42ca92bc415041949564a48918a4a718443098066a4a3059c8c8524f84a20c1a926c50711a5492e286812ca493138c38d524782c200ac042524580761102921c677092214c28a0c167228149060d5889ca47f135c219523d8c4e16842e7470d903e1c3291dc11112c948e649d86a4a46f141c44c5235a10e14340978011113148ce28691b6a4631774225522f88961a94461c93b118548361ff920ca45b009403f522b8076139c2205229a0ea0c1a913c46f22e94896288894ca3ff00fc04a519f85124632086c10d233d476e01f8096a37b155444c5177915a1dfa8a0c0ad01bd42e60408001012d41f61528272a0ef1dac1ee836ca0e706a48a38977801202524b4c655055a1a9a4b2c247049a0cd24b1c03f1056422c04b495b812e002c1384953804a47fa493c421124d25462639076929f00b485c494d805645024a5c42123792516019917690a3051c428442f884210ba219c421086510b6210842c88631084218444d88461132223c423088d112e211844a922317f483e444988461122485c3bf20e522be0b391da90ff22bc43f4853915e214a467c95b119d225e4ad8896914b256c488481b914a206a43dc8a510f5217e452885e909722944254841914a2102464c965119100564b2801491e3242c47848e79216239a489c945122525264b48948921f25a44874905920a25da451c905114520564a98814924b254c49248c192a6230244cc963113120464b188109267258c499490192c62402386c9510e1923464a7870c919f252c38648cd929a1c32249c8cf0925232e46684929193232c249489b91a2124a44cc8c909250c9e44d83269027226419340159026005240dc81b0029205640a80149023204400a522382d20222910c0350879459e2659166a25b0d6c89650c988ce432287fc63f21fd487e2678540a283051c0529141010948764598824a43717a438d521983620cd202bc11318da0934123916f00ae081290bc2bf066924ee482893aa42b17042e4871aa427122421e52118cb20a0c8b4520f8f4e1a9a02bd16f07fe0bd419a80570141480e0899202a41b103c902520b8096108c4128839117e01940338095012e112407683cb043647fa904c8251072019404a80ff032a081a902c05124090b161ff82c5060d481e2ec864ea40b014c19a5203a3f6037a900c6550d4d47fe8c3806523fb0d1484c51fb803a01c2883d107047d47e68728674a3ef060c8d351f588ae00b48f884b2a3e700948f94829914a20a28f9d1eb23e3235c8f7c82d00fd47b622e84b2a3d7117c259407b84a201e603c801700f5470e3bd85308cf301148c341c383860cd2209c4130cf1094e129833498d331a40ac91c298d331a40a68e0aa35721e442e489d864e22bc44e4947901646ac406485792ca215a47bc94711ed47a632986510b4217da8f3c86503e11d2e3a5880ea3cb)) (q (ReplayFast.packedGroup 6 0x52a646a84b2a0e7421c8459072a94f216c46d54a5905a528e46b84b2a94316c423184308dbb1b7434452bba5e6520441c800325754c2e016930aa93f22d421840f781ee0082a4ec741063d524e77982851e01320ea498c82a93700fc049486f87820b7410d886e8baf0b7410d85d6a933012c04d5497a2be12ca56bc02f085d2b2656b8ac8a92b08ec5ee549385120a1c63a535f8e4a4d7aa48c95912812d0e30e86071685523e302861b0c3e2b72a46c02d102e10baa45c45d08b23f32a44c03f00cd4876014921c929f10844a7548788be3082a42c2eb27124242a41d08b21215206979947fa10a451aa3ec46308ba3f0a56bcad728fa187c3088ad8a8fb2b5c56f861916bd2b5e30d86210c2a2b5aa3dd20500ed2b26564947b167a185c5a2547b8c26187459f4ac9959a2b3c3078ac8a8f31b448f654778caa2262a3ac6cb096949ee01f927b105551ce14486b30ced4c9e07f9326a8e30584a16946fa18614baa36d43508ae51ae46b946991664abaa33c507119151968ab9424a8c720bc41688b511ae10bc25884cf0ace151aa30c04b0895517ea1b918ca86320b4845943100fd03e607c80f100e5517601693cca8b7430429a545980624d3aa2bc7a70abd51560c69453851a0232a28c019011145f68be8084a89f1024182544d82da04d2a25c04b0891512632f920e819348cc06483810a65511e3bd8532a4ff143493f544591f614caa21c85f11fd51061b288d310f609caa1fc8fb0a5d50f6089803307fe102420792e3240a02ac959543b857e4222a1cd157096949de93b8134a86f009401f91db012a461c03283cb01d60b5c10d8952a86b115c9d45433822e0c5c06e543180020252a17c65904e950b6015816100fd50ae0228448a853457c2175427829e5096016807ea84719b42194843820604fc05280c71086422c2d2511980e601d4078896490df0d04437410b862a446408554218f7a1edc194870f0ea5507e32490d6a83b115c22d8c1684570084115833490df090c43783f8879b0f343d5541b854e09caa0cc4570961505e0c18540a1f343fc87c843ea82b2034405872f21ad504e2108465129d50463928748a81f1f241e283f6a81b0f0c1fb540ba8162b3c56585fd1591502ea0586170c162ceaa05cb430c022cfa88fc7d906861d1c88f83f6a8131b2c8f5540789664ebc04b51a38a0e468aa02c1a90a224dfc04a5123905e20b445a91230861500e35b84b29197108c4655401a75e42429ffc569095d4ff602292310d6e4fee9d291eaa7f31e9c5a953f782b647c49d453f58aea4fce35d84aea7e309dc04253ef8ede1a229f6c51b0ce54fae0bb808ca7d322644948676a7cf1b544a093e5923623b4385c5e30e1613e29f1c213044209c29f0c215042621b2891c045104a22fc032806708960d14891525f808a141c92f53df90e2223a9a8d351232121b611f886d0b6d4f7602281c50052108441288bf11ae019422484b1020215c40f1807f227620bc47588b50e5610c2989d31302694f6e28c842e837f06fc10653d982da15029ebc29f212121b6487886ca7ab00dc0c48086a493009c98444eb89d649229e3c6ed00720a442e393c6a7a705bc8c853d1a79e455c9d453cf804a4f360ad807ea7974e9c25853c983064c029e3c087088214f434653c5a4f6208a9e1c493218214b29e0c167036e46429dfc871047d4ef62e3922aa77305b49dc53bb8b8e4a5a977c78d25dd4ee60db820aa76f423494f53b5882a0c229d9d27b11a94ec62bb8199275612c29d7c84111bd4eb644c88d4a757235484591fea75315dc25848cba462195446553a79052237a9c5d38b08954e869d091f28617028c185539f808a071601281c4a72f1e3429f52e5804a4e5c972939ea74b230446c539f808a209445f939ea74746e429a53a1808a01fc415882f117a209c9cfc44b0c0e19e29cec6590cea24ac8f6539b925e23742595399864a02029cbc02523da4e568ab8080a72714344645391804e209c984538f805602029c6c027271718048565389a11622029c3c5a30b420084229849d22cd4e160059368a707422c85e5381803a01da9bfc84111a54df6014845b23fe450e8a18430838f071c8c851c58072471239fc73f063548e691c889aa6f74a6c09753798912437a9bbc76f0d151b1613e86c4a6eb08d418153739052019a9b8c6591131232e46088caa4bf142c284802908b6112403280ed085e10c4224844b09aa167c85051c5815a497c8e2536f8cb2232297bc47d25ed4db62449174a6d70ab404c53698cb209f413853678cb209c29b2c139262204d29b1c17701114d8626b92af11f64a4a9afc33f0e894d7615b9090a6b722dc45d87a310524d66063800900c94d5e267842ea6ab029496347b98ed60f743dc535387ce0c1a9a8c3db02714abe01792ae947f28b451f8445148d4d3e148808aa647131c27850dd834615b499141afa1ba06ba9a6c5c30b961c6a9a5c045004e1184918928726114d268608492a68f4a4c98c9345908223fa9a1c93b107d4d06013803f2612208c845931ca2e345c403945a5833247fa116c22d0b4a085a99fc47122e94cf619a811718d9427632a909c84a7092c129533b905a45ca362c6590d894ce62888898a66f0b0c05052938ada4a4a99ac173266702b409c5331904a20b4916532f90ee09d2963c19d0a22) (q (ReplayFast.packedGroup 6 0x578689c9246abbf1d4c38887310bee193aaeec35d0ea5576e36582892a8a455caac49278bba249aaecc03508fa429aaebc6d1280157562ee8a58aba7199c44c5481855a52029c2c8d52116235c43b82a5270a5442ae8c29f23b5482601f9208ab9f03ac4a955cd8ad212c2ae5c4cf2919572601f9318ab8f141c298477f9042259c3bf55c58512252a9b9c46704764dcc8645355827e4d528bcd3770a61212e2bb84650052135c081815722f220a44259358ab8705bc0e3531b827e4c6aa75d4eb23d55706399874eab7f1ac42595375853e4dd2adec423246d56ee23088caa42700ec90955b988f2171c21e54bd8a5e4304a5e55b7806a11c421d53aba7564ea2adac8b1117622d4845882911b2025c03382df096556ce9578108ab6315c425855af88b6512aad6c037010d4dce9b988baab571be425f55a9898e13f2ad3c45d246156962309230ab4719543568674ab431b0c8f65561814a5582a5ac1f729690c4618881cf26bd4dee1b2865f26f5470e2b4947711ea470a3ddc7bd0f760f5c1dc557b8e5a0c4aa0fc54f263d22b6110869920e11df61e4957a85930f64164471f8e66507a1fbc3430e3e0dec3af83f7115a1df2188c7250621567e1a5959d8e760c6aacdc7f906ae42a2accc72f0e9d565e34d87d30ec60f32acac2030611564e1f087bc8f5b1f243ad87acab2306ec0e092b2ab1f49ec916412f90ea421c139826f0922003c097558d829a057c6c2558b85063ce288fc71f223d56262a285a9099e10caac3c7910a85561699d88d6ab071d8c3d65581834639b2998c025007e4cc4033510f869a443aabfc4671f0155f62d4930aaaf71d8c2a887acaae71cd4ab95579808e012444b557787aa106aabac6d109650c761a8831caae70d443aa48a186a21cd418d439d829a0d94042839d114220c2ab8c29f060d55beab68e0d029e3b22ab6c14102b639aaab5c6f10f1e1a22931c92b0ced09a61ec836a84cb09941349262aad355a467f819d1abd55a60d481991d95559e3cb8688869f0a0c04240d9869e0362956c27b2559559639990d292d725ac9185563946a436686a90d900f1241e4208906aac306a48a390852931557e28683652a3a46aca0d555d81324e24175555b87de1ddc3f4555982b6020aa00d40123d9555e174834105d5555614281650105191e039864700e11e563ca871aaaa7029c075812aaaa305bc8735549a4b20ab4aa4554faa2252a684594a8aa9b0a94aa5d5112a934e241745547854a0ba2aa2c5770969550e08191aea12b055c84a541b8cbe506aa93c04508be549c8f547fd8ffa083aaa0c34f063154bea978096aa7f015403a553d809648c2a9dc04f234e07cc050523586ca197c91a5539814a01ac42b889f018a04a40ee8398aa6f46e429855358e2e1c3c27953ada75a12baa99c047033e02529e2d3c500c954c60ca80ff041154be41f893b0d4d54b62d085eeaa5703fc2b3820caa5300fc2599527a74e019aa92c45f23d64e9c33c55238062022a943c04508c242b49439230aa43013c126824722de028242ec839105a50b2247c1b5040912362468011091e54741b2885d10f209d2a8fc181051a021aa8ec36502a204baa8dc177234d54661a68318aa2f05748d6551582e2071aa89c0ab021e038aa88c2a5012d533632f94ccaa1f50e4a16550d8ad212d2a85c2b722c5542601a843eaa0f0cfc18a55058916125424355038ef619548be53f5a55e457c9fa5501843a167c2f2538b8052235c46a88d9116622f4413938b086153fe35884b4a9fb1b4425b54fb84f6020232ec6550cba4a8aa7cc9710f59525e2319497294153de32c828106ca124c44d885b10f204bc007942ea9eb0a4c04642ed87da0bb2a79c50d028a04aaa78c15d0ada470e28391c2a9df056404254ed84fa1b2c32c84b529d724ac33a54e98052119421754e7805a10baa72c47d2441195e2cf85b10cae495483854e3a7c641c2a70c0450895537e1448080a9bb04f490f54db917224bc33954d982b64a46298929111fd535e07f820ea9ab44fc03f54d38f1e1a329cbc581272d5346a378082a63f03bc84047a98eb61ea297ec0252989016e02d92fc80b3016498f54cf82ee1502a66c7a70d45532e37c8652a993119401f882b105e422c4138097012a019ca568a9381d60f2c10d834522252a3e5498a9906ea2a3aa63c0390881531601f93cba7960192a61c56f20955306022845b00c952fe26084dca7bf08fc9ef8314a97b236c25854bb87aa0734196841aa2b3456403f54b9807e47fc41b94aca96f0504a1254b586aa106aa59c331065204823a4c749121e255aa49c4650961265e35f84b2930700d422040c39306265c061899a968706a48ff4aed82be01fa573c1830119158e391874687c7158c1f187bc959f342c68b85b11a312a260c680868a03140424e84fe950f0d24075889693a3274425689ce950b2a1c5678a8506ea2a22567ca8706f20dfc5734acb96862b3c3018aca95cb00fc9e28066957706a41b28aba950f2a1c572838915d9320ea498c8295e740147ed845720511d2e3c5874a95e306141dc4aeba9662bcc575837515e152cea598aed07022b9aa59c37b07162b92a58d4af1fe611947e154af88b6117c7e6549d80524984a5640d981b25272a56c465005201928b1c03f22c6025aa55c1850f22151aa49c2892925) (ReplayFast.packedGroup 6 0xdec261870d281d4f8e4cb88d711ba236445988851276209ca7484310e5616b444ac655116653a443b914f0d96108413e82a726d209ccb5188c90cee555c17593e300161d7c1df84c3295a25240808894923f155446448e7805247aca9388d711aa23649c58237116622f4413842f08625384a1592490e5641c4a5f88e7123d0c461888f24adff40946ef936120455bf611a862286235b042508c7d06223ce2b7dc50d28ed0c461888e8cada724bc33d5507854e27a28e8c5b11d25190e288937a86233bb402784290d96541c25296fb0966190c46f886901fe17e436591d10652047487191a72da21654b69813d01a607c41888a2ca3a3237c43480ff0062013c25391a72dfa02848e88117019608aa321c331066603c425382cb01410c464fb864307da0fcc1888a4aadfb04f40ca81cd03d205dcb6856fb894a10a436595070062013c32396ed2da71654b6956f9831a3beab7bd2af1e65541e2409506adeb00bca4b55079466129c37f41cf839e541ab79d3a920855bc635f9056addf045c19a56ed8062469c04596eb831a0a5ab74c5dd2d455b9e32f86a4adcb061c04356e38066043c05580de85db1b4cb0b404d809a427a151c27905d90a8615082a311295b860b88138888f112c22386a3009a51dc3b08553213d0906449886b0481473e14391ceadbf22f491856dd821e02ac07e51ad833a46b2b6dc65523f15b6628694f782a253dab6bc50d2d595b5649796c8ada72924b68c57122f55b3e2b884aead5709e4b5556a38cbe5a8ab66c02f2c3d46b60a191acad970a1c8ec56c984fa426a8a2c13f22895b0e28696c2ad8f119461056c5854e1a9a9f4c6550d664fa2b61c1450a5d5b06b5c8f24ad7f0fcc2b981ec8eff16cc3bf56bda8ee2352b5dc45719455ae622b96b789423c5ab5ad33911a95ace0ba8296ad6305540f856af84f2050c1b2941b235659622aec19d0a221572a78c51125364d5247ed4f10ef623f2b56c14329ed5aae1f6814306ca0bac0978880ad4f055cb5356a9815a05bc06f56a789ae4a4ab52c177026d5a8e15386a4ad43115c801569f87aa105a65bccb708b23282b4ed66108ca118c610569b82b207b2707c5791afb0fc40f6485190a235f40a981611c1d35f64288d7d1b0d478e83f84730be1315662a91e2ad3305640b28ebcad2f430c042569584fe2ff2b49c40907755a460d981369d4b3a940b281611b193a96752815f1b255a3e75481651dad50fe26b943f255d5a3626384eca4e706cc457816d026a04dc00e80b32d120db48d49272a273021489c842ead1709fc7815689858606f40505687a55e215493f5685a11201e2b41c409082a3edab40c40f049e0c22b3fc11318d959f6147967b8f2e1a32af0d5e1255d4e560168bc9a72a12ca5e0cbc90aea2f02b3ccbc70d762f22772cee50ade3b7276fc5690aea3b7ab3bc04f0066120403a56759b2259ce0af8ea2ace30a3cab3566f984a1aec613566d82b64a4ab35c6b7095d59a6022938aaccf09fc5fc566584fe2fd2b0fd61f2b61598e32f9338acc3409c2338c16acbf141c32f8898acbb0114b10565b8a1a141c73156598a22067409650a7809e00cc85356578a6a10ac25856558ae215ec82f557588c655d2b29c457096559462d48684ac9f013c8d0564d8ae212d2b25d5ed085d59268ab94faac8f235ca865645846242a4326564390f6237ab20d43900fd5616ac284b686e30ed40b58370ac7f1c3c38a85d2ac7b27ec34b8a02ac772364ae653218b36150a92ed32124b958e63cb818522c158de49988d4ac6b177435a87a716c558ce0878c6cac631e9c532562f805a115cb1255d58d6a5752acfc43122be5732a81c0f102390e7613f839ca46b054491a45d78516540a1a0c3410bad042e19e810aa4f3051493c526584fa49923ddd1250f75557e13c955e87ef1f641fb549d88ca527297cc51125f14e8601293a0a7fb11a49fe51c5a38a531a4b4c6b312d1547623f90a686230cfc18854ef8a1a5472246c01309192bb60178aeca91f0094a77548788ba521a421c02710852b2ea478acaa86700cca1952e588c24b92962c421258948fe017923ea96b0f54a5a48ad8bf622b2a89c0332a251eb61e287acab070f24ac155018c025402a83c7252a0d52ae2c794aaa8230cfca085233829648ca8b6c60122d947e68fc843087530ea4acf562d8fee452ab15c039087544f6079913ca25b1cc489656298cbe09d2b13ca69144e1f645355625ac3e12cab11c4090611588622c9230ac3f457c218561d8b521a2ab0dc16d0a8558668a58652ac2f0fcc17542d187a60b42af7c7972bdd5856231843122be500ab09c1b1040958462319402ac1f147c339560d905624042af560b8d36157a247c0332342044c0b395eb241a123ab04c03302264502acac47f00f61be41289595097d581e0da83ff041558162d0862b20f5580e2c18540a5ff00b497f942ca92f1b0ca4b56018aea12d2a6ed4e729ba5092affc421227557f601c8086818b040c06255fb82e64642afcc471244157de23d9220abeb0114a5655f3a8d64ea2af8c45f29c157be0bc8544abdb457c257536182ae4d82099c16b06ce06d409955ebabd601cc91d8074abd7014c028908912ca01e2af4c1b702d604d2af3c293011557960c391a6abc7141ca384c5d8afe31728d0c033234125ae025896b2169)))) (q (q (ReplayFast.packedGroup 6 0x1764a3055d3832a082aa9fc4772a7d212608988488baf05942eb409381265e04ae9577daefe1cdc32955d3aefa024c6888283007e00b4210918d129e5234415882d11ae3c94b7184b12ba65e1428c8f44aba7574c2595785a11612cc25880950cce226428c854b2f07128c81f577d85065df2930c03f04ee00b48a1829f060208d4a9480670ce2498293ec58f082a3eac0c2879129565a4c26780d9085e49f41045143807e00b4a0391db0ce2450abbec0932efa5e062328f24aeff194c32885a10ba95df668884150dee163c01680811056422c4178827007e019407f8067046a0834183949b832a0a7ca4d577b832a0822bbcc0eb07960ae44a95123805a448abbbc365029a04bc9545775905a22cca6e5571807e209441c918723b608d4ab8577385060202049c4990dee164425f8415012609dc18283090c92203440783e10ece125c3df40938dee164425f8455082a00b40408d11105620bc01f908b104e461c032823501fe0c1c106829f032a024aa11c02d02c2135c8729423248d5afe0a0819d2d7d508e2488831218220bc45a9422a27300b429f8543099e04f489c577182f2150abb7c45920a505ce0b98544aedb051c03f431186223bb2bb5c1b304155da624f8ef4adb71ac4b6d56e38d622f22a89d6dd0e2713f438984c72dc6544c0be831aaecf051c99c92a8aecb127c78a575d894a1504bae854486230c4479256b9910a5c42ae3c56d2b8d0c46b5c8310aec70a2479c5761893e3c5a188c3111e721b2c016828917915d7e0b981c6aebb1e442cd575b8caa1ab486353bf91ca041c9df575982da04daa23c4d70a0e511a3d4c40d02d60822055c0ab0f515d5e1e883a123515d560bf8546ad2305b4b48575382c21dcc8be575188b619e2999d33300c95d2eba7894e8a1f143c41054d582825354ba5574f8b623caab0bc6c92c2d5d2e0a092c6ae8f1dbc88250cda19a537a32ec8bd2be1196e32d865cae8315ec25b573b8ae24572b98d74124450c461888f2495e7002c9b3470d86ca506a188c31118fa2bcc38652398caa48e2579c46515e65bc60188bd495e7119422b84a5094e11542149223231e2bccb78804f2342128421090011ffe401c72a8dd30ad25bec47a971e95e712845795443ae3e510c93f57158caa1a92b78c4a118211c361888c7d2de23bb479c870d2e82129436584211e6a12cc46a973b1c3d1c3679c97310e1a3ce4ba3973124461084b8a974d2e96265aba6c4a1200d5c5679c974724461084a0497152e972354b7d9749894a39b2ba3d7311e721c348c7973f894a40fab98cf390d961084b98973f0d1e5c54b5b5731a31e488c79c86cb2e8e12cc46b84212e6239aaba3d747231e3cfaba3c68f231e152425097151ffd5c660bd80868e1b00a436584b311ae22cc21885ad29d21cac46a88dd127622140ea84212446463cb8c8877229e1c34b988e78ae8b15a4ba1d2af11f65c7aba0c019036605a409a5715808a5c52b9dc65926715c56365802923d6235c46a88d9116622f441394e92e2a10c2b8fc50d09ae052c29756f1862231f425396f117aa129401891f724465cec7be8f7f2e3e10849ff88d51c625bec7c2573b8062488cba186cb094a5d048268e6d054e1434b9d5743a3ee3ccab78c4a718463e0c8fb84a52086412c2b497432de212baba1c42111aa597c82b5735a6de5cd2b9dc27d0cb21b2c210936f1132496c46b892911620014257973b2e255d06210973f8a0e5c6c9ff573d82462942491c9230c455cee292842eae730a1c3bd867aae6f0004465573591ae5732b42c2532d0956ce464893491e723cc42995b2ae670114b8ac0292e2a019ab98c51126dd5c56a15844b2bea03b4b8a572f83665132b96d5ed255d5cae1128256ae53567407042cb87a60b2a188c3111e4946ce0ca95fa91cf050c47391b323595c9e0818ddeae4b108445e925f11315c8e32a88c891e323c498f535b8052040c95784d702ae4d6a401c80308391d7e44293e28a570f5c3de431186225b04295875eae4315a4257946711ad5c7e3588f84ae3b00a4a4b571ba6de235ab8cc50726dd441e8b6821d020e441a295c52b1dd95c5e84088ef29c5516e95784d702ae516c45b5669833a4b36288855ea2d7050c473c3652cb12256022802911ae235446c9669116622f441394e90862538496680668a5714ac74647a9815a0732295cbd511ce3ce4365852b22d63cca295c02911ae237446c88b3110a24ec41394e9219210c439585ad1e66212c44a8577232e453c365970309a2453c36584210cb209f4b89946724d21dc42958f3b1b4a3bec79a8f371e7a061c46787b30dc225c43d48ab0ae2b4204477916cae0353bc7d948e79e721b2c25984a117aa3ce446b88b329d2133c28b97152e0200a446b88b3086216b4a74872b11b2209c46e893b110a1b2c44a88e6ae031b2cb808da0ae2b09f446b88d9104e21dc08192492bea002c25390ab1e415c068a797130ede5c02473c04511cd5c4e32c827d0ced5c461f693e2ae1f0a9cb55570d828607c2b85c4c111a32344a5f57098caa19dab83d60f08595c1614f96aaae070a1c3bd924382ba490ab80c1890a894f8e153827905d54cce05d8810a59705bc9994c658b3e4b2c2f1475f991a319466283112d822db401484a727c63212386c65504fa0a9ca0d88990cee0bacaab86a70ebe) (ReplayFast.packedGroup 6 0x24c16397c308aa10842c384a5214e128424d976105065dbcbdf8655246e20ac9238da308ae374a2c3c0932f8611542c38d552e11161e04997c30b0e126c5f084651e615f0e04984a72f863ceabe4c165029a3982a0ad2a7282a435c38787beaf8f19542d886ad23f15f16b2f816525515f0e049849b05063c943589394925b105437d83048b0f024c24d892d01265f0c2c384a10a8d5f0e049892d2f5a0a0c3639394af5b118c250878aad431dd4b50509385065b8a496c093093624b4849809322fa5eb4bdfc0930942129cbdf517d89421294bb0492d8126129c84982831e761dcc01684210caa1abcb50917d125224b444c88b50a4210babe0c4a71e75424e049849b0126129c849809305065c24bb7c4550126013c25284a104a259fc03a80192ec25dbcbdfd02b2f7b115c803576f805a108432a976f2046377cbb3972f1cbd5dbe016842108ae3ffc6e9972f2ece3952bb0d02508ae4002b84c4a1283952c6815846518495076a0e842929623042b1bc04f2d12422415f924f03ee0282a11d637241d424e049849b0b0f024c25382831e761abc9ca8f24823315bc2574093aec212642c381190126416c84986ad20a9424e04981190b0e416c14190932f850466bb0849902311b06360942308b23042a11cc210d83119c22d90028233161c08c86af0d82414a08cc1190b0e5d8422a9423097e0a0c2c68f330ee65c2432a97bf27334e6433d5423af7a161c14181190d565f0422a97c52e121954bb7900700aa4684a1b94231be15c263b99708af8b1dcc61293992d415f0635582830232161cbb097c11e655f0e32a93990ce95f0624a97c1027a0614be186552ede401abe1c02d010a20cc497917d218e1dd477f57c1af4a1dbc9cc867b2d425efe2d88f52af7b161c08c84671e6d5eee27e80fc969b1e9c5a64587aec2046422a86f9097e161c2c682830cb200b4040842110563ccc91b8f34af73422cbdbd29f1e755ed63b996a0af27127c80457619e4a046422b97611e760a0c01697931a215ece24997b1a18214ca94dc51125364b7abd7c05508a55eb63b98655084215ac2839237278624a421597a6af571e9ca97526fa4de4ababd4d6c700fd5e9e32a86af0ce55e962c68542af4719543568672a93700fc986918701fe08d4102949b05fd4f1601f93c482330464bd0c2832f3b50dc4a7579b8a0e14b2a1bc5b11e6d47ee0898033041e103c17c91fb25c54d5eb5e95bea5d7209441c9436a403159c25841198506046278ec4b3275e026208ccd1101264bac79e86f905aa126408c92011e3a10249ab5571892214b29abcbd5231a20b4ab84f1d8bf21994016879f2f3a5e6c78e8bcca4031be416a93568233126437c825108fe565425f80790b1a07fc08881130232080c927829f2f4222e4497893b2f461abc32a920116461f2433b57a39b5e57847a257a18df21994016807d086216a432794cb04624b44854833507b20edc14d579fabc23cca981c47326055e6e357979aaf3b3ed42fc8775184a463451b912308e6401a9abc5f90b1a12fc24a847f22721dbcbce802d0d5e195433b917d125a04f445a93570a815e76612918d2246401abcdc77514c5228e357865511455e660bf9202ae971b1c5e4439b829a0e6a9a9c11300f5228e3ba815f22f90e6e042883311465ddc1b2829f26a60e6ab84c02d23015a863579708acc316340bf8540a5d70a0c0498f2524fb00b45e486c71e7949860af8084a4af46348ef930c9e3b5b1c8c6494b91ae453cbc642c18b524baa049c2c101263cdc23184551aaa3c923c5d6a10a8f409c291c4591fe50b06291809324c2252c14184150df616446aa8475005a1e2c2d88431116222ec8458835010a04f4ae7820f0416044c08c806f032a0c1c160829f0a8e526478c95e11b411e2e6aa84750b221bec20a802d0f1601bc183829f010220ac84590911e390b0620a86fb05820c1a3c5c415005a083c92b813d032a0214415908b217a3c722a3c591041e082c1ef8547092e1e2c3c287bf21a62032930c09305065d2c01694971e6d2e2e02a84808a47024c9308b8b2cc2148c6aa84292a09148eba797990d561b945e9802d086222ec41a88b9125e22c4210803f231a4c2c13b828b1e5e49f432a8f271132148c339579997a600b4ba78431117620a441a88b12116105401f918d00ce09dc11a95d106014ede9db918caf23422c94f577985064632b63c03f105620bc8458827012a025cbbc8064a73300b49cc55cfad8e083a2a3d5cf0a8d598622a8d552cc10b0616282c0ad8f03c41054b8b812649845c5894b8506252a5c5c4551716355637d9780971735542338b8a9297024c4a58d60ab9f5594407524b86ca492a930c093082a00b4bc894972b9e2f6c2329260ab9f5e44049802d292e5b1c16a95cea4c300b4a4b92610d5612ccbcbc8d511b25e568458827286d5e4e15b8af2ab9f00b4040882b105e209c845949715e60abc1598c21007e0254ae78064af23024c0169791117620d4bb953ed8caa59ac9f69476af2300b4a508d60af1f408c26b8dde8127105404986f704a20c2413b924f053e00b45798d10af1b19543588676af17195435886748127024c5ea5789853e0c02bc3c2b712b7256c04057859aa2115c6a357818b2212fa579c081106620ac43c908b15e550a6a1484b295e72bcc04b577f8c9e)) (q (ReplayFast.packedGroup 6 0xcc0a0815b1c42039445888b521162364258857b03b6026414f8547208d03960568431085e16a4267868d02720e94072426397822a4c131851d1dfd23be79888ee8a3b14747954561822600cc03c8b8b00e114765e28ecd04ee00b40be81130812081410781950ace12c446b88d51166422c21880990b520a7ca0983050de215842c9426384ee09441318f010dda3a8c019802d02260c0c038829f007a025c41c882d116601fc217813d099e480a131c25104ee15f4131851d0dda588c745451d80663b0c0be811308120bfc0388205003a014c02883df28660cd2131c25104ee00b469a86ed2c46098c985807f0b5220b4a0f868d11ae1e3cb84426384a209dc69a86ed2c4600b4210813d2f3a3a3c0a7975d2efa235c25885270a3a10bc458826311315df609e825104ee1bb4b118421116610bc29088c904c7098c04c819523223832baec839211622cc46a842f0a4e12c269acd3504a215f413b802d00fe20b446b84b30d563c76b118e949a6b094413b857d027a3b3c08984092c46081417f86ab032a0a7c78e4bc19a6a345c5e08d2e9a6b2a4c68b803304ee15f4128975d19f234d408986ed2ef701c49068308aebb15f413b82511a321bb4614d62319ed2a4e0168a932eba30a47d58bf91a66595cbb74c29aeba2a4cbbe8f2b04ee5decbd6802d261601fc2d4882b105e20b4845882711ae4ea425986ab2cfa4dd461457adacae2f6abbecd172ebb2a4cbbe8fab04ee00b4684975d0dda5eb4985807f0b5220ac417882d0d1a422c41388d726ea4ea42588bf50af65efe3c68fb6af5b2f34b2bc02d03ae595ca49575d9f5615f4bae8bfaaf4315ec258577d97823c9413b802d2ef61bb4b3b977d261601fc2d4882d283e1a3446b878f275212c42bd8c2eaefb056cbce8bd6acef09dc376802d03ae4f44b8b84b10862595c2d4807f283e20b4b3b577b8afa2f74baec57d005a075c258975d2caf076c0f193c4978309dc2be8d1917824c2cb2b85a9283d2f060ad86ed2ce2344a549cbc115263a12b8bc8b11176422c414937495272f047d58d091e022f3405b802d007e5c5c218949d116222ec845882923b602545499488ae2f00b4b8b813d2edf01fc41692eaae2f526c01f802d1dfa4bac41688b300fe509c2178e170a4e5dbc8c8549b8b5209dc977929d1f6e5a2cbcb8ad29e0315f47804bc197823cdaa2bd30d0962025407f85672ef52f162be8f5097835df4a2b8bc5293600b421888b511b222ec41488b1211609dc74586ed005a12c42b3967126ea2f04205878f101e0c2431f868ca6eb52249ba91daa93709dc3768409060a0a7c016817d086222ec41488b12116526c45a88d917a6574e25880990ace574a5e2c02d086222d446c88bb105222c484582770afa5c5c5e28ec3212f00fca4484b3012e08d484b5717805a10c445d88291162422c13b857d02fa1024a4d8bdca8af00b421888b511b25c5c9858cf71a1e5e74a2b8d132782573468a579d8dda59c2b84ce992e123a3abaec07f105a5d72bbec5a904ee5d2cb3d576f896206549d9575da5d62f72ba5c6ed0d0d5c5e2be8d18ae1315d42585657805a01fc41688d7106243042d482771a321bb4346876f0f1e343c6898d1d0aea595ab3dc57d1e7119e64118678acef4bac5eb545799d2053c6894ad38d7612ca568c5110352515a562cad115a61f4c562541f8dda59eaa09c7970d154ca60d190bca0e300cc03a932900f133661ae811c91df5184a2590bd2122088483888ef283d24260a9815919b115f62be849b12123c92988c4052a0545f60c5975c921315f4141802d2dc65f02439cdf1093e374a2bec57d2f4119be0b891908afb21cc2be82830cca10a437c847f04a212fc03c917d129e19bc519457d85065e747928283005a020441588bd211620cc43c948d129e15f42fc96e31a222f243338f3b093e242478b527d805a5e1a91bc40b061147562509676a2fb58b4bbe5143a752448e8ab945ca243127c68650a982a605645cd4f31a1221a64a30490980965184a25935d2a664c64b8b487397aa146698785188f6742a43a987330a891aa6afd9335262205ca337c66f146d17ae94f8df08a333cdc28c849b0a3200b41418081129e16a437c882f104e20ac45e908b05aa344401f9187046a1aa432785d928c23c5c94f85eb1e751aa601684731e2e5b1c89145198a325e822c3c081105a235c415908b24ae47fc0ef84b08a33146479245478dee151a28ccbd5050600b4b7182d50bf202048918f17094214622bec0931d19152e1b2942f001e04a22a3c40b060114667928bd50bf20b5401684210b0e00fc2a382832826495c8c6948d17925d2c8ae9121068a20ac41a8667043608fc84588d310e6025428c89090a96077c2be41d791ae235446c882d2116209c91691ff03ae4c322c3c5870bf20b5401682832dc602048918d0d050600b4040882d11ae5b8c0498cf71a3656c437185eb1a2a1aa43d9927c92c7102c18245878b0e305c2c3829f1aa20a0c4b1918c8b0f3cc45c2802d053e161a798c29f0a8e34422c3c28315e5151e016914312c60202163c7a523aa1f3c3ea8a4a8127024cbe184a10936151c04982c70b0e013c05081b309365f0c22a91a1094e00b421082832ede45f4bdf8655246e20ac0429247029e35fa163c0930936024c16397c30942151ebd68546858f) (q (ReplayFast.packedGroup 6 0x113e19482d2822b4a7c826410dacf6344402e80b7021a04545428c17089e2a160168081105a235c1d08c1d27522efa08ad67b1a22017408a844f182d03961a2803f23b6025410d80e4889f00b48c6882b105e209c45a84310b52522411a88bd0dda113c21484832efe3fca227d18d1056422c94f849f20550456086967b1a22017405b884f0742113c016808122ba159c41688d71056422c3768c11022a105424f8a8502ce581cae995cf053e48a2542c02d010220ac5428baf17e648d46124a85950a0adc6164a85805a2ec4bbb8bf4889f00b4040882f116a10c42d4915d0dda2b9408acc270aea3072086cd112cf60174016810d058238fc37680b700fa1ecc08a8fab18d2113c415882f2116421c4138a85175a2ef45e2c365033225dc0944a858dda00b4a448685046a3eac376876f005a0e6c72f47a5805a0e6c70541158dda1a143c6915d07422efc2bd8c26821b017401682c100ba59ec6888e3f0dda00b421487b31cf63eac227882f116a10bc26781150492093c54282ef05f200b471f8fab089e20bc45a842f099e2f14415890102fe15042a2856722065ca407f810d03f2495c1f28c19175a1e940d492cc950b1bb43d9817f0d1a150488197292b3a080c542444f805a4634042814d1759045637681150c9a194c227848281cf13a42a2878701cd39ee0bf805d291a457426785670a8138fe0c587972b96151262ac47f2a3a54fc24c935300f212fc00e805323d2125c08b962d097a1a1434485970b520a3c4008431060e22ec85b883507b20f7c042813b18a934d6019868d2b361934118925c9a6709443768d17851e588a614c17f0066044c12883fb0dda59f4bbd91fb0a6e1a125fdd505097d2fe61478686978b05fcb014bc3805a0594b4b8bb4978305f4204820e819b52fc07680cc90a7214c0844bb58eee468a3d9d3352bf60f6c3d94b8b833a33ba3d9d67d23521a1208ac17f25de2e2c08a87b297171bb407088a125a22b9614794d2952716a4903484f805a020441788b5086220b446b882b117a422ca468bc911de12c21e8c3d1060d12f625f858b0932577c8f444058cbe49f21fdc0332f310e868c6802d0b0e5322131c15902822fec5da933502e60d841d383a12f1209ba072c0eb0796444a066c84f0211017613f8efb04ee098c072805d1e6e1bcc01982510199098e02e80e504ee15f41318f50875f04f4abe426384a21be423f830907f641c202ec05d01ca09dc01682d504c60ebc3798405097a4c2c03f85a9253a2f6c01696c71ea512f60ad96711e8110161318d16875f2f14131d58b1a222f5402e827701ca00b4131930b00fe16a4415929d2f71098e131815b1e65035e2bf854080bb039413b805d01ae0ebc75382510df211fc181830907a641c21d7c2772b2a3bfa093c0ad02ce037206bc05d075e3a140728fb1046a09dc01686f909321254697968b179a00fc06b806710463e8484588bd28c2424434e802d084200fc998806715ca5c5c09e8825032a10bc4649191024e148471f43af80ba0ebc02e8e84875f039413b857d005a0cc45fc8d331f7a1bccb8b929908610cc613b86f9061210541ff8303053e5a040168f011a120c5c2d484311162422c8ed8bf2862f4a74346964505a5035e0169661099e5c5c217405d81ca017406b8317048e0ebc0be8277022610241028bc50de60cc4182431784ee0ebc0be8316875f035c749431782261024b118079097a083a06bc03304ee094437c80cdaa3a0c241fd840524090176072805d019a05f474940cd81ca01740668d1700ba09dc01680d7046a0c5c5e19489104a208c459908b086216a494e929f1dc50c5e21486f308120c141128b6504b60d6418b820f01c25a4c2c6873909da1c6416985d32539035e37982772c463a4a066c0e5178a017606680d700ba04f40be930b04ee0b542d4929d005a2ee4bd48e9680bb035c06686f904ee2a4c1d782490df20172549c0d7019a1be413b9623075f00b45dc83af0b5210c445992ea875f09dc34342638df259c206bc57d01ae05f474a40d7819a1be42be826301ae08d49988bdc84c70ebc2be8263152602b474a84090266092483a810d2c252a4e2be8e25029e3d0a1d7c6f90afa098c12482771d2a10242c6830504160cc61ef90b684c71be406bc2770afa3c72066c0cd02fa33da066c2630afa346437c8277049233dc02ec409092a126418282d306620f7c1ec805d040a0ecc06b80cd0d0e16fc10b802084c71be413b8c2881cb2a4c5e0826301ca0ebc7d8454795a63eda1d7cbc5075e409a28ec19929e50ebe13b81db074b450c82041db805a504c2d48431116a236425986ab2ce1039613b857d005a03947d591431f661bb40ed813d261601fc2d4882d0d1a235c258857b1f6e1e347d641dba2863eb4016842103b6385c0a0913b00fe133c41688d7240215020edc6ed04ee57ec99a83db03b616a421888b511b212c42b3857b2f7e150a0edd1a90d190396128803304ee00b4210958b0dda039409e8171031644ec985807f099e16a4415882d0d1a422c45e88d70f1e0eb41d78301053e42441d281db01c6007403b84771fe50e969d484b1013215ec0cc8e7a81cb039479241dba296194c32684770bb251847f940e58dda09dc016979d01ca4c2c03f85a9105a1a3446b878f2752462425840e5805a09dcbce82510dda) (ReplayFast.packedGroup 6 0x368c427840510e5071637696810d1a0c0c184878d07fe0c5a082c2512c3201ea05ec22b045e0cd205ccd11017202f408292c518390416962967b0dda15f401682d5007e0714082827709d2097c0af85a9086222ec4149489046a3bf4b118e8e820b00b42108081291a20bc082949e84bf00fc0e292c52cf601742be82d509d2051c0af8fad027a09dc94e86ed0d1a3b2413b96232d0210241249129060a0ecc710836705a502f6688967b017a017412f8b9d005a020441788b5086216a441386ed291208d42028df1260623c212fc05d172e02e4688967b017a1bb4016825f0b5210c401682772e2d097e13b967b00ba315494e802d08420b5412f8da71b1636bcb6393ce84bf1bb4b118497046a36a4a448da71b5e597c41140b99a2215f4016842105aa0c9c05c8081291a20bc45a8431020a2f5205cc3271a2259ec05e86ed00ba09dc05c825f0b524c2c5cf815f06162eea12fc6ed2cfa2f1205cc2770afa00b421082d5007e13a4ba585a9086222c445d908b10524c3405c825f10350c9e688967b017a1bb402e8331173a00b4040882f116a10c42d48827105622f4845948d24ae5224193823507424c0c6e943a1a11617aa198c05d2cf609dc5cf8c5486170cc42c68641097d02f61858c1707420c2c01680bd010220bc45a8431291a01742be842105aa04146ef43a19aa20c2e05e857d05aa34445ea802d010220bc45a8431291a10841d081058e5602044178827020a20aa05ec0bd178202f4b3d8b9504ee2e7c9628f26817b2e54b3d8547017a0c2c2928bc584fe2f325ddd0a902be2eea292c57d05aa00fc27481c52ce50c2e962830b2cca4b142be82d509d2057c77e44e9805a1084292430b84ee59ec376802d061613a403f930b105a16a446b868d253a1e34b4a881195a630a2274c15f17990c2e2be802d08420b54292803f005a108409e815f061616a4218949d116202e4845881104bf097c8ed430bacf64bbc7db8277253a00b4a4d968b0862457c56940bd972a4b14b3d854704ee076c5eb8277017a076c96296771d1d02f613b81db258a102460e82770dda00b4210803f1c1604f4185842f018202f498684e922c5151e96285471aa62f045c3c277173d151e5e292c50a8e09fc69845478a8e09fc5c3454784ee1bb46c6922d261620b42d488d70d1a4a743c6827f0a8e34da6c6c15f1a112f1696282771aba2e7e376956697370c04227c32b089d2e565e2967b00ba37a46ef86ed173e2e6c5ca8e6522863a9471f4b9b84ee1bb40168b9b2e2e10c42d4868d0f1a30a46c681d72f41363613f8d8c973f09dc0ed8d99172b2e548a18b9e9b3309dc0ed802d2e2e10c42d48ae52f2e12c473291430aea3662732cd932cae38fe016976e9c174cc4916823510560c0484595d09bd3075460c8e0b1bbe00b46e18b9d1bd20594a64922c9c1730646ef840903aa00b45ce8de929925e5c03f84b1027a149c185842e9833306462ac27f1b850ebe34683af0a8530a613f8fb6973709fc5cd4c1984ee076c6d14bc580ba338244ad493005a235c46a88d91166209c44a8431085e5c9439584d10cb52f0613f8faa82f305e42a0494584fe3eca082d257007e0414a444525a61644ec03f882f104e20ac395803f26624c34082c105266513a6412825f0029041608293e0861700fc45888bb116a422c41488d928ad0436060842e80bb00b402e967b1a2204344a282c1061615f424a948d005a020441788b508621cac41588bd2116400ca3090910442101463243a580aa11d48d0439d829e41ca185c30b073a409c1d28ecc873b0c2c60c967d0f6600b4040882b2116421c1ce8ec11f5639940ac8bc4873b4574342878d1d9a15ec82a430b89d22f04813948d099e582401680811056421c089803322ba41042928fb11cde30a4185839c98533ec473794ef20812f060898bc1204e159c8ae44e99832572c0bf967d02260fec070824d09d20c6a60cc02d0d561b7c5e48405207525160868d1100ba25125fac1992495251605b8945005a0204a46882b105e422c45e8827184202dc0169257064e2a1624a8f16928b409c1d08c208f4b0a3ca09410dacf60174016807d0dda0434019825118aa0434b3d8d1100ba00b43d282c1005a25145428bf518323eacb4c808510561bb41288ff3117a51842ec864d2116424414f83072b361a1260cc02d010220b446b884f1ffe4ea475a4bf5950a251412886ed051e2b94346802d010220ac84588bd17ea3fcc8489461053e1764180959b0c992fd64278c191d692a1612880332a7d251637682510066044c038803d005a0204415908b241a493c14f80968f4b017401682c12cf60434128805d128a30a437687b32cfa344401680811056422c54286850ede1e345fa804b109e3eac25187a507364c647314bf5805a2fd460c8fab0736394a60cc02d010220b446b84b10af640225fac02d1d420e6c7044a85805a0204415908b150a213c9ae8ec5262e39a25dec57b209d2a160168081105a235c342878d1fe6401c5699008928b1bb4128847700aa194c4a292fb0d090436688805d021a2a1424a802d010220ac608908b09322ec69ae8c24975b452cacd820e950b0434688805d016e1254478c02d24ae52348c6882b211622f441788271e2e0c9e0169489068a00fcad794e1217a4244076821d07960394193931911e1))))) (q (q (q (ReplayFast.packedGroup 6 0x102ca4684cf01850e6e0168dc307363612205d58d028e38f21aac7a7149d07ce0f9885084bf00b4459810483e712940f982771d1a102c161811d13a200b4214825f06aa128424082510dda31b418481172ce234d42d48431116a2364792886fada212c21aace8d13a20d54b7f83551d1a2744b6884b111ae20b4a2e91731b4d0d5612f81f304ee04744e8842906aa206e250848086ab1e5c12886ed0d42166c1d7425f83e63a3420582c3057e04744e88429009e2f0412f8c55094200cc240825100e258ccb77425f84be57cc799425f82a645cc985882d0b52235c1aa825e83e712940f98e8d13a200b42538f25010220b446b95b11792412435b904c83e712941288e8d13a207cc3508a8c84c358cc99e41f3894e274474681f31e4a09848ae878d0ace44e20f9c02d084207cc7d5902b1e4e5f1479a41798b0205e2350c28f0d412046b198c6d022e0b0c90b413b813e04ea205c11d0852128454b840a8b7f448ca1a440b95da21bc13b84a5094227442be830305fe3a54355857d0b7e204440d840b096647d446b815b0b3620b445994dd1e852bb6250811d08522a5c43782770942047421492950605258e14786f112c52a5e1288480951b3c94130c79522b907ceb68915c823b27442be807d009e129c08e8261094a5a248d081f304ee2a341268247152e0bdc17a908900e60064270916f040a083479c86890a76164c3c7819295431adc3668f56952f09840f99521151b09dc027968900f250ec0fbc04f014207dc17f41f384c207cca9082f505de0bdc027968913a215f4016923b013e081409e8085105e22d421885a90d0e3ce2270d72f036608342c98a8102761c3c3b4913321ae201a0f9c26100f207cc02784e0950304ec09a816b06d907ce13084a5023a128403c804f00ea006c8d0968913a2129c05081b303f207cc540823321112a0621485ef0e321c4427985411b4a57847a2802d0842578479f8aed1c41098608e89d1094e098454084a104ba0bdc79b8a31146617ec3018a2f21fe28d2540c11d13a215f40168429094e47547468f391e6e3c944df8a811b5e1adcb0a8a330c2e1bc4ab14a8182a645cc985882d0c26528a350c6f1246d151e087807284c304744e8857d005a10a402784a709420284252886f04ee3ce47928a8104ba3a342a389df1462098479d86b72c2a1a8451985a914721bc4892868a84c3013c1308dab140e00cc1ed91189503013c050807906060bfc54086f129692a0602780a123aa01e498882fe90df12944e888511e4a3a34a46915d099e159c2b8857b2da214fc3c6904e90a32744b3d454782a645cc985882d0b52235c34383558d5612ca14dc7972ee105e63c69138823b013c1288079023a5a24a1d811d094a094403c804f03aa429c2fc89d10afa129c02f80a1036607dc0fc81f305fe493c13b86ed1bde00b42108b951ce2051c5408aa1152e530c4378a8c823b013c1288075003201e485389d10afa129c0bc82bf1e721bb425084a5013e47a41ae811d01e60d5413b829b0a8e368c8ae89a51456153c6f54547805a57840a98085105e20b445a88d7086216a4792868525f656c481f43558612566c344429b9b22578437682bf005a128404f91e906ba0a6c042813d028e057c09a8e052ce2214214dc82f116a3a3c21892fb2ca105e61288079214e27442be802d00fa013c0508547094a03c437686f70b3604741948355039a0bfc13b8b9f05363b3c0a98085105e22d421784cf02f20c9a5cfcde51b2a5cec6fc4b95a07a40d47338aed8cbe5d9a4e8c49b2d8125de3c89770928b19548b448f18af63cf23cac57117791e263c4879490e727444ea481b85063c7a408c2831e591e2e2bb96548ca315e4817460ba87202022e6c541232a150a2dfc2831289151e02780a1060e03c41aa811c8a47135c6e944e1ad1250ea06fc78b08c6148a057c4e1015e037a292cbb902b62f5a276cacb168a2d043058acc89d320e441d908b1166209c46a843124a612ca1d0c73d09da1c642e9412d825204b4007849104e90d9e01f92488663173438c84f2864f135c82143178656047a185c1b506ce5d62160c19912ee53ca063d2af116e43043d184d72d0e0294b8f81952a56031a02ec05d1e6d08be13f8fb0820b587421840b9830a10241478797077659f4887962280bb00b4b3d86ed0172094402e847f092a126425f8079020a09dc16081c483b70ccc195811c838b1bb4342962d2995041637683032e961a242df962d20fe194202ec05d020a07141178ddf1b22450c6d341c5820a3444b3d805d038a1bb40ed8f25005a020441788b5086216a4342878d005a020441688d70962213c746857b2f26101482d41db83b62f0413b941f0b524c2c0a98e8a83b71bb40ed425f84ee097a0edc27703b60c2c2d4930b02a659d2185c27703b6097e94e868d2d161e3412f9173105a235c408425f84fe3a8a0e2d67b020a3444376805d005a3064040882b211607146c784051bce127c6e8804b2632128c6f141c5805a020441788b5086216a441688d709621a143c68d910af637ca082cd11017259ec02e8105038a08be9628f32838b34cc62a822e820b59ec05c8d1104be0714792802d010220bc45a84310b521bb442786850f1a041423b8f16838b34cc128802d04ee07142d48431117620d4169caed1df5097e02e8da4845f) (ReplayFast.packedGroup 6 0x98412e82f284c302c4250804f094e58cc13085490b2a0734179832f0be90bd642881170a92126c21180b10066139c8ba922b0456093403782bf1f561cfc0ac80e30146190c72f422ba456013cb1982bf0456098640880a0845707341ea809f06be449c17f413b809e576476685490936013caec80b10942129c813857102761154ad888d711aa20b4130822a857f126c11742618936013caec8423045e597c820422f89ce45f2115c22f010605647d8413b806645d403a80730b2a09740798a3e822f214402780b1006602b401095d9094e1744252849b022e09847a485dd1d96165481296d1148d045e02795d9094e02c401980ad00421744252849b027631b4b198075022e08ac22a82610b2a0afc1798ebb03271adc2118ec903264ffa179c5dd1e4a15c452342bf9d9a165421190270ae221bc4f18a4711ae1a74a33904084c3139c8be86a8848f108cb5a966a838717e42ee948b0d6e120457b413b848e0934019804f015a070c050813b058600848c8821702e21c541b64131809e04c425280a10066128488c81cd09020944b1941318066128402782bf0586098412889650902151a058c04f02625a24058803118de3062058c49b016107de2a686a281635adc6d28f2505e604c4252881b0186013c784803501620bd40509521032a4ad403880ff03ee07e413b8c7d0056274c71180a5028e2534042850d105e3cfc42392890a81274e9128e1e85eb117435b85dd009e04c4b44829f057e4224959807103720bd410685672cd6237449d96e689c31a042a140b1809e5a2425284a70366028415f9089256601c405882f505ee1382098c49b196e516440d80c305e6274c7968f0f0d6e128478f85dd094a04c24e9c4a11e2e32dc42884a105e6206c25285dd0d5a04c2179c81b1e6d04c686d8031009e129c17980a113a604c403882fb14b10bce86d8277094e0afc2fa82f2826343c4018950301e20cac19481cd2a3604c401082170e321c442d184f1088132de24d8c7d196e5ada6c7c4a11e0934d62bd84b4996f206c7928f371d1a1adc8f688d7105a45cc6d24c9589423fe257bc07504ba2d0417d8af693a709742fa80710656540a179ca5905e6274a614c6b708ba2f240008bbd89664e949184bbb88ba3c5a576c4550b524882493ceab1f3223f47ea40f381e6140a492c59b16a5248e13f8ef690a3030c784481b8186013caec8f08842300ac6cf41eb92565e2a065c28d2dc9030e57680c301a22eec06597c081a305ec8d340cb81a2030c40d80cb15da438c25081eb046a129424d84212e9e3cac7938f151e521ab42ee965f124507ae576842909364752068c0c31036032c2148aed21c6128425591d5046a129406886b10caa10840f585b1042215dc25788d7229e22ccb83936e8c47147c21642119d123a4449385072e6d07ae7a48e9328ce235cb6740d18d623d047478f191e7e16c42ee862281972bb41288c6d022e03fcb1990a708fe206c32a80c321c600cc02784a50112022caf2813d02de032c0688277045608440508195039a0d7c35581eb1e523c9c74588fd1f5507ae32a8e8d2da212bc46b88df229e21dc4348677285e07ac1bd8efa9037126c0618aed21c6206c21089251e863a547968f51094a15dc4288f4a924b206c81480c315da094463681172c6600cc02784a50112032c0b7822b124a0282115c2c30455249657682512c66438c40d81cd06be1aac82584211d9e5b3c46a965f2085188e31196cf124a2362576c4a7177a2bb479d4bbd81862eee22a91b10942094424d80de95db2bb4061849b2e6200c4a8f91f7094a206c2108bbb177a36a46bf8da71b3a1444a7b4bbd90362bb425280c323ee5cc424d8bbb18522ef2637c0312a420bbc0454bbd9e4a108435896f7177a22e445888b51e923cfc49788d90b624fb2614caed018600c4027968904a23066038943b2a752ef632a84212dee22c499c8e1e97773cb46d68f4b1c4a5d147a14b9f8d5a23f2576caed0185249e8e88e89124e3a4a576cda515da19542528b9e977346ac0944b9f88423cd4746936129e23ccc5cad51b1c3d2bb640d8f38952f115c231901a951b14447384a8190ae240c2af49d1996e115c2318ca890a3597c46a966a8187030c63e481b81861d36a2c8c7c8c531aec9fc45cdaa8201e2205cc95028631ba1afc04f058602841ea83068187126c06141f38d76416208ec5cd2a6a1502061c85103e6047421480c309422a5cb3f4193acbe2352061c429023a030c40d40fd84fe3bea061c1f3094a274401684a704a234cc37680c304ee5a2c5e0830901fa1aecba585a9086222d446c81191e6903f613f968281871bb40f9963703e60474699802d01860a7c0c980fd1b3a5ddc6c240fd857e0944027807100321bb469984772d1212940d9813b150246a438b870f0d121a1427e832105e218f407e835f066908ce20a858f041d064e0618251009e01c400c84a703e6129408e84770dda34ccb4489d10466103c04f8205041a064c0b68a810276164c3c191330e990e6e35d8f3c84670afc128804f00e200646999689094a274404f819315021c5cbdd833483271bb4016807d0816021441788b5086216a4ba5868505e20814106853b0325030e128804f00e2006c0f9811d0dda34ccb4489d101420c1c0dc81b3081e07d418c8335046618a4342876f0736)) (q (ReplayFast.packedGroup 6 0x13742f093be8a1f197c22d804d0846143c8718037269e038c2ef894b1df9177e32f845b0846177c4a5d3a911ae235446c88b3119223f645e882724bd177e05b85df1e852386140894a8a1f143c47088eb0b7e23f413f8efc91d7197c4688c7e91c3197c2118fab18f62f04a47882b105e22f444c8827116a497c79348d188b638fc9d4450f8a2e143c63e80fd11f9177e14088d08a1f145c32f802908b6011402680b708463eac63d815922765094985882b105e1cac45e8899104e5384a1584c300ca177ca5f810111c2143c47548fd8052116c040882d27b92346014845b08465b6cadf85b30b5a235c46a914f11665c8c45e978d29d250ac3ae84c311a10bd60bb9363003204d409c83db24e901360268e8c838716a49bc404d9e4a366417a81c311fa015c5ed8b971cce0134b0848fda7fa3cda0e1c2f51e4a070c6cc45bb91ae56fa0e1c5bb03861ac432a842300ae2e5c5e788fd21e205dc5d294f113a516ee358845f1c7a4ff46d541c385e6115c35881c31c7a36aa17acf251b32015c17a85bb1c0a3994733cbcf25562f72732ce651b3e4aac6d64e6588be0114924882711b24ea472dcf0b1c834aac7a14e0580ae38145cb8e051e4a115c17a805717ae4d844e94e059e4a0bd470284571b4e4ea432f8e3f91ae235471f88d89c0b011422b935b2492209c46c95b12e7d16ee17a8f251b32015c32a86b11c0a16ec22f88fc8b77015c6cc8f2505ea39045cb8e050d6217e48f588d711aa22f4af885df229e19542118da71b3e436c96b82770a1216ea720c0571c0a1ac432a8e3d11f9252e35885770ef6252c25748fd80ae2f3c5eb90db04ee0a345e684a511fa2f62702ce05172e1ac432a91eb11ae235446c8da71c7f22cc41397249c0b115c3588e3d1c0a2f5a71ec04523d64e9c92442f59e4a015c17a845f17a9382e22b845f1805154e1b291b685eb0bcc6cc8f2505ea154c7058d9f278e37ba705cd991e4a0bd42a980291c16235c4598dad08620a442d4974a9c173c946cc82f50aa62044ad88dad0522129496e8dfc8aa7515422180570d6256fc46b88d5229e22f4af885d91c1643c4046808904ee008cbc595270b5208d42a98d9d2d4236c2705d5bf11aa19540bb8e0b094a37aa705c4232672361217acf25008a3664924882711b256fcad882f5278e12947a542f58206015c17a4e0988ae11746044c2f8af615dc6174e058aee5cb22d5c4cf2c55154e37b91e4809b197c35b85dd005e115c21188d711ba235445992d7127622f4217843109861a8cb1092ed09b616ac3b085530099111e45e86b10caa108c2234df3a4be4dba6f4c6f11b2932de46c8cb68b771ac4bc586770eba1c9c410890d0b7530e635886b718713796adf8c22929b015c5cf894d18053666792805717aa31f422f8e8d273e36926cac78d0d1932deadf8cc4992b0114ad24a81833a4d542888a8098df160429f880b09be1ec438d4c6dacd62354211965f183312945bc4b9fa752307257bc05716e9253602b894d2b62274e2528c1e929b521c61389278b8e1bb4958486faa8a3072428c5c70871206e14785c7283d206602b8c16902315ec9f945478af61aec25a43e388be4e7a1afc45b273d0bfe0ce855e85eb110c08d8483295e261a179c05717a90afeb6b8e1c84c30114add42478ef63eda115ca6507c626b20e1d0c9251e59720c9c7732f4d04ee0ba808c82631dec29a40e389363c9206ad65f11ea571a061c6550d4a24d449b887711824adc9b340b182de43c202bd7c10186013c05884a10066129402b80e321c6516424d80cb02623c1487895d921b6035409e816f04ee115409d81931d72402c8098e591f4a143424696ac8327064c80c900d1f4e396c35b81c327fd064e0c98e091d6e3a84288848d2385064e35896cf11ae465c8a7978b0b52531c26792931e3104ee7598ff71fea3fec64a8fab0caa2e7a098c0b101c6126ca2c90e300ae1294027813121e25764af2816f01aa1154792813b22f6388c0c9906520ba3eecb3581c3a46a23520c9c4230d6212bc46a96fb1e7d04ee02780d508aa5764871813b03263b3209dc04f01aa1154aec945921c65b4409d8511038608ac82841c388461ac4b5e96ce827743c40b794591ce2013c06a845521b609dc878816f027a438c35896cf11ae465c8a7978b0b52531c26792931cd50356878803300e60354b1541318162038c24d945921c6015c25280330942030c02784a7027604c47e691a7030e022c13b81c31fb209441af86ab1fb619544938fd6827705bc8d340e38162015c07196b6822f14440ce814129aa01fc008882b105a240499c88d70abe1a4cb264057894a00cc250804f2d1259fc02b8965049a4ad4a8940e3894a038c66084a501c63b2c05884a5022e013c42895d901c6412409d845d2806235c46a882d117a48c4000807f0282056c0ac8e77057e390209dc49b01c6129479440e381c631ac08b88510936038c09d8cb10ae2117462d822b8cbe091a09dc04f2bb2330a071c851093604ec13080e31d7611740c940e384c2214408b8549084602c401984e722ea48ac115824d00de0afc39f80e101c604f40518e0d0c863a8a130c851022e04ec2ee85490936013caec80b105e615c435b845d2cd6098446e922b045620642d496fc85e7214408b813b0936013caec82f504c3152425084a70b2a) (q (ReplayFast.packedGroup 6 0x453cb8146dd85261e3c36e4e85abf249acadb4b37829e48b253bc6bf09690fee27383fa9003015c02e47138e26140a3abc73326451d4e30e935e8c5b0d5c39888010ea517c6316874f0eae1c4419585f094eb18dc8674a7394e629dc1bf8a748fcb3a143f28b270fa62d5a3f2c7d10fca2cda742c7e10fbe1f2c5954e7b8ade399a73bce77208e15a48164e778ad615bc8114e67a09e40942ba903e862f0ccc18b4e658d8e3eda72dc04508ca4e2caba4e3f8506101271ec45912d5382635f90b31c0b4ebc25b4de58f1a1b726d5c14f00fd366622f93d0996f1ccc3a942e1938a26f417089b690f7217c43d91cc98db4fecaf8412b90ae04aa61ec9970d7e235c5e48877187300148554c3188ca265c9d79258985f09ec2024c29830253d226dc4db18c9306602b8310942b05a48d349f5940e27d41ba8a14981319fc4e24bf98b8e11bc21e4bf7851e513a5f7c6190c262f225f0c46909652f6e2b495e2978b28c434b8a3885330a644ea4bc191ae2354416908b21712ebe15289e8975300b49858081027a518a5cfc5c70d090b9e9c482e696fb00fca884b7b8062579a5bbc45f1c792dc6211936e96d709dc86d4af7804e2b96368823b2a4d2b4e22f924892a727cc5028381144925369c491ce92970a94aeb4913892214ca475c02508d21b0c5e448e591ae50c446a48e18066094403b48d1851a0642437d1970aee05142869545119219a42984863833247fc84588d51072465c01f8577028a143493c95450a62004433488c890332354a7f476584fe10122aed383105513ee2378850815314440ce8571004a045ca6a8141002202a4053922d105620c4416908712024ce443388d72cb215742af876503da56c4b2683bf0fa61eac22f897111da13ea32ec037269d18e601591588c530dd48a6890a8bc30a4c04345df814a49e2192c3252f1516b62348cc28adb11a48204535801a51da292c4650af91466415945c89bb218c0f4443f8b52133c21f4363815a0da4b70413182ba04c215fc00b2c5108be819856d2071071e33b877b1df505e62d481c681c7013474640cb804a5b8a026c04d00ae038c0bc90e3006e032c11780b1057e108c60e8bf32dae2eba15ad6fb11a908be0bc804d01c608bc15a82bf806e4d3c22342b58846015c88586b1006e032c02b82b50aee12bc46a96fb11c22ea4b2f95c317ed0ad6871826380ae2f5a0bcc0e3009a015c0bc826308aa2064a43917500ae2bdc15a82bf0b8e308a15fc03b08790ad602b82830d62146441688d710dd098e0bc80e3009a015c1178263056a0d8c5ed940311ae235441688bd24620004292807e856b015c5bd82b509ba2dda131c03b00ae098c15f85ad17ba171c3768441173e133c46b882d232e146413b868d0ede2f142928ae5185e14d45eb45adab7e235c41682830a3355645eb42bf84c6108c02b8b77057e2df42e386ed04e62dc40ae86850ede035460c42bf80ae098c5bb85770d6212bc46b82bf11c22dc215fc057057d098e02b917509ce48ac31c85a90b8e19045ba8de511ae20b48a7887704c60a0c5ee42638102020cbc5800504c513762bb8c6c82f3038c02b8bcf01c605e440c805709ba16fc5eb42bf8cbe108c96b94670a1a2de4a8a8b6a82f3038c02b822f057e2f3c7048b7502f215f413b8bdd0a3258bc8fa85a902b2504c5e645198d561adcb38966682f305e46148c0882f300b48ae8bc90af615c435b8c39187a05e4618450faf8e5d6c00096df12510afe11780e300ae442c02b80e3045e0afc2878af72f3a2f12287c05701c608bc15f86ed09ba143c28c979d17dd1466376915d0af615c4b388fb702f22fda287c05702b2020c41688d715a6253498585a90d0a1e345f044dd81c62bda15fc2bf088f015c5ee42bf80ae442c02b8b6d0afa2f3a117c0e31031071e32a850e81c7071c0268037269e032c87180e3045e436c0588277057e111c22f96f311aa396c7d992351ce1111e22f95bf11ae453cbc68efb0ef63cca15fcfab0162438c2118f2d057e3c9a117c1c7009a00dc9a780cb21c6038c117845f1e1e3c2c4708ef6845f038c78341c7809a3c9422f844718fa4f449fe81c7056a41020e3cf2518fa117c22382d5045e171c37681c70a3108be7928c7d08be4f447998f2518fa0134223822f004a117c79c84dd1df514665fc8efa8a1f1ac4a7544479e4a038c22393fd1fb1111e0718f25088e117c64d93d10a1e5e74785450f9e4a038c64d80e308be0b540e38ef6888f111c64d44dd85165b8a223c02508be424c7ed436388864db215ac44300ae4db2139c5c70dda2fe20e3c65f008a009413f948f106620ac4178879117a209c64a94e100ca17840808953056a0d8c13940e3809a143c071818b806e032a071c50f0cbe00a422d804d0d1e038c9fe8447051e062c4688c7f27ba3d0441688b30dda01fc218813d2ada16a40e38ae51e7e1eec2cc878b0c523d1a0c5c02903161e5c08288b511b2462ca49444788b6015c22388eb0b7e14647a144478cbe4ff4014845b016e108c02b82d50a2e111c28c93dd105a22cc464807f29d210c40a084c30e56389426e975f11ca3d2c48995b10b6e23542cf865c888f116c22388b5196d111e28b802908b602dca748431198a1cac9fe865f0052116c21186b12b7e16b4a9388d711ba235446c88c91276209c26184472bea) (ReplayFast.packedGroup 6 0x207c43889550116062c0698a5d0d321a5c4f68a6b05de41dc4e48a11043a242c1df8893048628041fc810124bd034e16a84ab033e17e437c8a63006e02240678a6706d625744a186d912c2207c24a95510116062c0d289ed05de0864508890b077e28041fc80d3131e077412241a587ce1a3c53182d5053e1a6c1838a6b0492093c83b85f714221c44485831a833f033c53380370112022c9a782d5033e12ec53181a513920bbc17c89ed144a0d0c3f083d10c1e180c52a8a5d02461684114846d0be50f4653184ab057a2974114836b12ba250c36c868f092a17d21b5c74526be1c8c50080db14790af6110869905790c5624b8596857b1b644a0891b12b2178c3838744834b067c25d80cf034a299a122d253136108661b583d907a10696531861d1e6d067e01b808b019e299c51b849924ba298c24b849b092a554487581cb1362067c92b89c8833f186c16a84ab05de0be412e89ed144a29741e583430fc2088434c8244819f00dc044808b03164d3c87588a1140217c451b819f019e272417d90ff14c629543088f36819f28dc16a80cf0df6069453a8a54834b186479b40cf846a28dc05b8a630c3e126c24a821914aa048c398843b0b9e434c3aa80cf0b4601e4196832b23b9067e2f88a370316228450080372aa2022c87182d521d612ac05b85f90df2125453184bf092e126c0e589b1033e295431f86271392297419d821d034a27b41788a250786165c3e087f314d61a5c122c6d90bce25042228897148603a428141a5853e18b4183419f8936125c0e589b10df2298c2fc82d50432272417782f90c6627b45128a5d07820ce41108699115a248443f889d057a06940cf81ab1c210866396833b062a223c4388245047e017c03082190436263c4f694b3216d17c60c588a114020b5405b85f10c7a18c43968a548be3062c4508a01006e022c9a782d521d612ac05b85f113920bec17782f90e3e298c4f68a250672184c52e869921fe2954a6385fb115a246448b888b127e55ec36c86d707e24744757461386b608a412d8475226e1c4486b45f19e6e48f452a86130c02298c52e86fb0dce17c291ec1230e6248f483a8a5d0df6181c53146318bf2192431889c914ba0cec10e93dea4bf034c4c7525d806e022c17d89c90df228dc92bc6211e6d494eaa890eb0936125c0e541cd892e073218dc31b1401475e0c391d6a48b0cbc1948254a3eb00a49b942c185824ea2477d5ff261647d441688ef2489492e85e93af2831491646b941881cb039403251ef804a47bca30523b827a57f291bc03b17f142160a09084a44b0004a4b41178ae200b408b4819a8ee2062842d073105652da40ad2df210a2d0a133c81504ce124a90bc1eb29fd44a60229112a14303b485048ef905622f4845912911dd475e14995ac95772aec7db45e78db2179c48d8940a263524436c4b0f84360b5c11f4b0b8e2a1c5c28283330bed2bee1a6959c95f30d3419a4ab987c24a921cac3951f661dcc7d643958eea475a1c2c395070a2c2a55bc72522624d7a55acab515f22adc2ac8afc956b2bec55a854d15712bee2a7855115f50dde1bb838f070e2c3a906c05508e200d4940807522025814bd75207ab624ebc98c4e85806a3a12901d31924034ebcb2651fb806a11c402a8076a3cb08ec79b5143833a450a7dec7cf1f79143e22c850e809b075402651e388464ce28f0c1d52da13b7e2bb8ede846308c48f143f7877e0fda8eac469274147160b791c4a39f108c96b51cd8b06505a8e1c0ad26a1084601682108caf0144b6e45b38b66195a8d4c1552a71468e0139358a32b119c9c545bf8b7e4f728c4c27d24cd45f641388b524a610c288dd11b28493ade75b90b4a2df00ec27395fb21ea07e48a0515f833245328acc0ad02de065409a514d807e4ecca495143a6aa15c409f8103265544fe3589714a277108ca3b5129905620bc45e88b528c217ec218484f88ae213a893c02d08ae2f22160c8d705822352891c19914f9447601c8bf8a23312cc9d3930c8b0f00942c3511388be4f2a887d09d22a242d2864c4bf0cfe437a854c0392b71429e32a947299b3014c028807919b247a2849c7190e2213c283ad0cf2b824912838c47922e94196379967aa09f119c8f046238b621954210914f1166232431197a2a073525c0009406a06b11fc37a9780818f00bc063503385123c7a816c20300f1406626b816128de491a461d53d1186402e35685dd2e293fee7158f630352347a7fcd6d510651e6639b87990ba9007600c801d00e93fde26b8da4966b0a247a1420d87a60f7c1064b2fac4e2cd45978ff71ff12cd63e587d30f8a2cd27fbc7e10f9e3fda7fcc7cb0f862cc27fbc7d916d13ef63e187cd16510bde17b972a85cf0a9417395109f771af4b184fa782ae43727d2c1a924fe421485e4f53a67620e247fd66d02b64d1c47f8001106a4f32742d5f908e201549c38e849ea300ac964913f2ed93d260a9911d22e53d060bb90f09e5705dc14895fc9e3b16a4a634f0182c6511a77fc4cf25b13b16145815f22d12bce14482a515e53b0e35f970e9d830a4c5444eb9ac7e1a1275bc6bf21162354aa242c190ae422c1604eb3a11642ca752c02d0842143444c882b1b553a8e415908b24b25b1a750c18721cd3a4e32a86b32d953a2e15b8365013242140944e898aee1b2caa288d7232e)))) (q (q (ReplayFast.packedGroup 6 0x4ba48c643378e9e433c3978684865f4e14a3a431b82ee0a4436f808f26ca1a2218ac19924f20254008883921162354437430f83464daa178c8b1116a422c45e88d905df42f4a25854f09610af635b8bbc8447088c010424f8f1a4e5c2a184cf027a57fa124c4212cbd091626b947084871adcaa2423188da3042116c4570af9031e0a580c6842f1e345cf41dd8aee4e8c9d441cf864a020a0e6d5691c1a560467841a59dde47945eb419f90ae21dc2a5406d81b601b40cf877b21c63cca0cfc037269e3ce2090d0e92c5503a615b88c281b7062c77d40d39dee0d9470c40cf8e1e43ea055c5a3042d027638787150ba901b6aa880370116438c0c5934f05aa43ac05b80cf0f3e440c3e086fb013a01b406987a10ece02ac5308a650fee125c24d8a49141a072c4d6855111423ebc1ba89fc81570b543cf87c101a61e8437d80db05de02aa069c7370e5e07745078a530672073a055c79f0e2a1d9c06980ab092a03a2055c7670eb21c540908499092a02aa090c3bf0782276a055c7c1095604840558a6913de284c3fb869906ea12fc3248fbe824306940cf89eb0242279a0d2ca6914be0486319913681d31e7c3e085f921fa44dc09085fb1416279c0748a5e824328244f28a5701d3242c453959681a71d9c3ac8afb0f3e1f0425589d901a6280c1e083cd024225c424c84950bf2246c12e90fd13f622b44fc40db87ce1e7c37d87c105aa0c1c0e681dd0f421c5407483bf01b61fdc45084bf1372069424c82310c0e27ea06dc0db13fd0776397873b13fd07363cf87c1067207343d087370e5e283c52981cf92160dd488a957a839b0ce43cf87c101d2242c1ba88ab111a0c3a074c7670eb21c543e084ab1376283c50987f7078a12fc24c82311416181c055c697024101b604e83e721c6062c01b934f0f3e1bec3e0955122060b5405b806d060e03a40e680ab1376073c3a941cd816e440c0748343039a0efc1e289f114261cec3b387a0839b1e7c3e084ab01b626e430e81a50f421c74388874512ba250c36c868f092e125455c907f2c79069625587150eb21d9c5018499092a048483f869713f503a63cf87c1141a02ac4fe80dbab3a0cac19490b681570d0c055406d813a0d0c871818b006e4d3c3cf86fb0f82554488182d5016e2bec0368a0d015627f2036c18b15f602741a190e3006e4d3c3cf87c12aa2440c16a80b700da17e430790fd141227e4055c7250c5101b60c58afb006e022c177809d0686438c9a7879f0df61f04aa8910305aa12ac05b806d01561fbc3b384bf0f4218d438e874512c2207c06d890b13b20af44fd40db93b60af450540ab868602ac0698ab706ea284c34d89da81a7276434d8a0281571b644a0893f12b225bc3a2935f0e0a27641e68a0280db062c57d809d07ce438c01b934f0f3e1bec3a183430f82554416a84ab21fa01b440680ab0db225044ac874526be1c844fc40ab892a1a3c12e90e3031600dc9a7879f0b0a43f404582ef013a0f9caa8910321d6126c25c81cb178a437c1f280a312ca043c028807281471b047ec406d86861d0c1f3879f0f82022409e84ab0fde1d9c24b84bf0f42126424d871d0e224a9c3a2832f077a2d944ae8961042e01b44a1881f00421b641fa83f91ac239bc82480a303463a2a04ed0e3031600dc9a7879f0df61f04aa8910301160b54255809d05de0be457d89dd144228144f980ab14460cfc069935f057a257450f89430db21a3c34d8a270fde12fc24a863504b9034e2fc860f21fa2872055c3c714421e7c3e084ab0fda1fdc51384bf0ec61a6c24c84950c92048487e825d143a17ec50f409da1c6062c01b934f0f3e1becaa89103011612ac055809d066e0d1c19d959d13fe1fe44f940ab8f3e1f0416a89bd138a26ec3f882f10ff2272c4db89c707921d8c34d81210bf2183c87e89c2813b438c0c58037269e1e7c37d87c12aa2440c04482d521d612ac0698a21140a0c1c0748a230c3a036c4aa895d12de250c04e86d90fde0f843478497254d027651087c10956289c40683c90ec616140908697143e08b4ac181a5143215644d181cb07be02740558020834b459c010845101f6140a06dc61d0ea61d144f9872301b6285a074ca210f3e1f0425587ed0fee289c24b8a1b128e126424d84950e2a072c83f89a3143e1df4303869701d1034e871818b006e4d3c3cf86fb0f825544881808b21d61fc417887ff07521fe420884970932126c0e580d314c226bc53489eb14961a6c2a88d711cfe066476e40d3892e5544875849b0396034c4ed89e91342278c4ec89ef0efa25b43a940d385aa12ac0698a13141a27c434d861d22621d4a069c21b092e5544875849b03960b5425583c701a629244d68a650efa25c44ac8a870ac626348748a3a81a70f1c10d861d01a61d8c0cfc69b02431eac074c6d9128625ca069c61d1366280c3a9895512ba224c43880e901d6090c4c8805f0241033e01b808b21c643ac0678a67033e1be453181a501a61f043ef8315149906961a18347144a0be44e440d3833e1be453184950bf2033c533803701125544045818b05aa43ac255836b12aa25744a186d90d1e034c51282f105f227b44e48219057a1a6c10d8a1114ba29ac1e383d7112603a40e689b1092e03bc3df8b0b1485034e16a84ab033e17e437c8a63006e02240678a6706d625744a186d912c2) (ReplayFast.packedGroup 6 0x29f615b809894f7132427848498b06212253ac16b036e04da535c15d1769294e01f921c9487012cb1049cd8a0e273251ec6cd1f0d28de234895d23d528762ee91ee9433511491f49cd8ad64a424dad78f1f9925667b382a51a8922a67db82851f0d224e4ea89b505be2732448c6c318d9222e17c80788e4b141c8c444478d660a2439282ad000243321dec3bd22e50e268a791970aea1dccab8926885cb0f9c35582e505c10cc639e833086473e0c2238d62862702fc1c48323062520761e18892844f088411343239122222c40e88a906460422455d2d50abd1f8eb158709a12649aa1a1c4c926c90766077854f0fc607641a188ab12b223b43844a17a25a1a324abd4a501051c2627c87090e8d1a564ab941083930724b4f4693851a548a1e4c5070aee0f24a3386950d26284e04c89070abd1e0e3748d948e0f1ba43c186848b7b0a241528af30cb200140008271210654422dcc5b90e0e16f2309c61318f9284601a843a8ce315d43389270941f2d3c5a887d91649282e2c786f7101d28262c79586940b433cae084409407537c8ab9474940300d423e94e50876170426f87890a8510ce267843293ff592425a49fb926a483a4fcd08b0caa226400690b293e7116cb3d49cb8f2e1e4437e49c9a9be423485949c7828e387a4e1c8d704ee097a4ded531012926ee5ab8b590fb22caa4dcc6df0d1126ce3c786e90d1926c6196832903a122de45b90c1117224bc0b1877b0a661e8e24886728db31b2c36c40c9814a143426b92af116222dc84387a3218203224d1c45f275126460ba828d2bf9263e23784df08710f561ea81d087830f0488f49738a0e4f0a4b7c095275e4ea24b6c8b511b222ec41488b12116425a47cc4d70a5e23e445a9299247d25968cb93ef0a612586148808692bb00a402280670c0e57c24aac5690a0e52f2371c8db2b990b163718251058a01424a3c65505060adc4ad8005000242c49b34943851242744948931211620d4859800129bd1cbe94f883f127620ec012803f0cbe0adc233872f22fa1a9249fc277080924e6afd91c303a1246602a847700ed2446bc888d49217159c90448f3807e00a423295b491a742f49d795a091a351fc5a148c3a37651d2095cb4303521444052812b107122b62ee8a46849f1604127489d8d7208ecaa44897807e47d2447d1bb095d223623195c48187177415380c290ff265c63295f090e3146c853486f807e522441b90b2903f0ab43658929126224bc1e28933110e23744b482eb0faa53fa40bc65905024762406d0db11a243c23ffc6f904a23364aec47f988f210f2294c27b187253ea0ecc34303b250320f2c1e50a5245dca0747358e66577218ec0350446461207dc735063903de07d80f68fef131c28047f3a24a1a223f8c46928051fbe35d96008fdb0944a9f47ab899e3c723bed0db2dd643c23b3c18d0f2e150a3b1c18d29e918362fc868f0f821ad43d3912516922d8c304860d16ce452457040518ec6014c02896848ec701cc03a824b211110ce2d484328eb7197c469475985221a1a3a9c65511a51d16283856925211d0e9a083f910851cbe0148467253e20e441d88b3104e1cbc218473b856e501a398c04b2b4d1cbe30094888e4b0ab4aa5453588ca54a21e2c929126624c4443908b055a25a4859809905d6555c1e285350aae55e43b094f88e47422c15689692166026417595570eb60f1429a85572af253e238fc42327d11c760258eb28e235b248a895108e0b11a436046fbad9224acad046e7830243c236cd38509651b5e878869b21b51b060128bc88d37060414b469994020dd45084671925651d210dc465005200fc33884b3280e4464a9488d504360d148458b0f012a21ac1e580eb11251a5e23291188d2300fca4e4649949629343e18a4e8c7b014c03a4433805a205c2194635946e29742228a428c630514891462d88ca4f12314c031010d189e1ea83d30be518861888f648c3b2cd463f461bab1631f230cc0311511184ebb191088c23152c79b460f8352510a302c4d71cd517fe7a78f4d1e7e3c346d493f51e5117d623293948be7013c05045f1852e021a2f3d1e11d9117467d5816302a2360a2e7cfb71f5e15bc7d545ab84fe5dda2d1ce771ccd16860ac814d1c0d16160a28cea8afb31c40718c668ac731a47d545599f6639947d54551af5e127c2e8440b8aa2102c63045518aa2390c0ac8e128aa305340a08ea68a9b153449c8fb28a9b1ddc3ba8fe289db15342768acb0c12188456d454d89da2b2c5b0860d15bd152ea05854b0bfe186430a8adc8a97152c304860d15b1152e56a862116b914b626e852d0a962d6c30d8b5c8a9718243028b5e8a5b2cfc59d8603167913764888a310c2218545b044bb8aea3eb2228c45109762a942ac8aac897715442a78aa688a329f453d854d14fd089e34c8c648447089c11143f988aa16aa1fac16123a90f9622e91ed274a512a1f0c5111ea10f66283856904890f5e283856909ae4abc45888b7116a56f486088d90a5a19a49ff43d1833241cc26e43cd893a48320ebc02503ad0f260d185070aee20e446b89030132582caa241eb83d656fa1e3c7a71f6d0efe02582bd88ba0af21ded08d26310dae34894e0868f00a422d80452832444c46b88d511b222cc45e8827085e50ac03384d101da0d1447984f88677181c85643398052)) (q (ReplayFast.packedGroup 6 0x129c22b8d110096481c2518f348b3b3cdc2ce8b2116f631f2920cf451dde44646894b219d1a2c8463e943511aa51b45b78f591b72482e7c291fdaaa248d47184b6fa86a23744428f3b1df61afcb884b219d1a3df492088dd110a28b67a2920b23f9167674692530b3a475c590459d895610a424184571d1a32fc2bb9435145a16743748c6516de28ca929cf3328da3692590ceed1d1a12ac21484831e6650d42bb845716421ba45ea8c6591b2209c22b8429008a00a49698c649643167420e8b211f3f0fb47cf524188ae265c822523d8ede0772917c10322512dbe5bf86bf16dd4876b888ef68b0b05742c2520d834a26fa73cc19503324f4c73c520b9e8a1afc77751fdae223bf25e2cbd71b4e040c5e251f58da200b48f8c4631791472602591c891db1954358804b084656fc15a94072e42235c46a82bb167a422c45e8509217a112407788ed035924ae283971a8fdf5ed449587eea3db1b2c5e451e1833e20e28eec92b102d47663cb83ae97533b7c76c43af875e09dc8938ba90d5659421d7c25f11ae594ca0c86ab0ace0eba8e8c8bf11662d828e4c2b70cbe48ba8dbc279054e197c95c45cdaa321732090c25108fa048403c51ab8cca1df244dc6bf11354656a3f92c2a2ef1b0c22e9176a30b444c77d42b5856a56fa8bec4e50b92531a8bbd39b102d45b69ae93af2b7d226e156940691031b44025954c834f09e432f82ad0e1a21e443a8877107e226c440893526d642cc979851505d6555c35381a72af20fbca7c516388ae5d0a8a8c13d11f114be26b852ea2734afc46a5137a0e62352898d4a92541448eaaf850d091a003c92d426f854a4a8441c885710ee53bc007826ea23f1fbc3bb85752a6d446685a93af156d445628385690a61444e24696d8818709f422e80c2a213590c55b50fd8d863cda87dc65f0a1a0d9443dc87b0eb543a6363877524c647aa544c28d1511435e0a4812aa1a734042b78d04a1a30a449dd433b91aa236445e8827067657c2486c90d19f1433e244962a9c1f17ecaf84c658052117c02f84ab11ae235445988bd086257c42418a9291db218447684f8922b117cb1294292ca62c3c63695270b3e1cac46c821d104e21b41a28bc48b6f00a42db490d8cb20a0433a487f82be48b2429d1b723561c32402d62528521cac63247af84fa19649b797132d92538c28585090ef2167c92a4755846e21fa315c8b327b6473a2dbd6531616117cb2995272c4a50a463688d511b21cac26b859f117a209c2db942b178a2454076834510a5154e22f96532c4a50a463688d511b21cac2cf88bd104e16dca158bc5121a03b470742b384f62b52157c03f11aa23648458827012e0254a44930d05660abc07591fc886f197c15395b3241d073e79c8c7d1e4a073c79d434d8e820d3418f4229845218ac88b44358ace433c3c685c30de2172c2a1813d0a7e1a2413b80830b8e137c9a688052ce210dc21a84e71df63cd4746816d0aa610543aa880e8aa720b446b83290822202c3d795eb0aa637b45ce87f11be1154e41590871c3e14442a94805900a31ba867c5670de21e342b88f35272e1cf478485c30b8e137c637871b100b10443d88755100943366858f0526ba3c42864c78d075e09dc89c50b78d9a5d02858d26d244142b60d4814f2629427639e91c881bb062406e93d48747165452440f1899e542206ec0ad006e4b2c09a91c303a226c407892f107460372187d3af061d05ce354879702e5425e8f88546941b28344cf837f13f9423620c82d094e714f4539508388ca0172276c4ed21a22b22798cf3123d921c64389476a10352542d88bce8e1357dc3848a10a0ff453cad15077881a203a40fc655103e19d256fc15b15bd0f260d183c89f5b3b3c82581a31ac53d46a0c8f31a74a112a0f2c39103c91a5e01486969e3b2354b294eb3ab9a3abe12488d48bc708742f14327864e37ba753cecf020637ba751c15502863622745c2ab2a4d39ee28691888afb15f465d804d194139de48287e89ccf05d42f043498e420d22732c32b069a47a2721c4571ed5384e7668571204d38461b28e2e9c1f23a48404e07ad1632126cacf6b1f0217747c24d2198323442634cf371e76177478b4c678a36226239fc73f0d0931861a6873e98730a9c15b8d208b7f116c2df4bc580525302386c2790e1928260c28a08977b0a4ca094b67851e55aa3adc4230eb52d8e02b8bf2846311ec1184385871e0e1259fc7c1167d228e01588a296c300b42184b5f806e5aa2508c47b1421225622b889496bb00949054b5b804a3a8a274c46909d116ce32a85b296b300acba94b57a192436a59fc4ab1cf5031601380c491470a2c4514b3d88465c8a59dc15d1c1d1db60d48e0c8b8b1db42e247498ebe23722dac7490b6925664ac82b7054e347a20cc32b08312cd6012845f231a20b49054b0faca62c2e022919495c3012c56fc1a326292b7633495bc95b709ec960908e95b3143489d4ad58d7e2f22565d08b117a3cc255cc02522c52486458908b26b90aae11b8239005223cc217843100961b2ca048c6d280e235446c916d0556422c45e88272e66248492091fe956f1afcb294aa588ae00b4217948d285222c416d948291df115c01688ef28492a1e14482ad25cd257e32a943723f11d1e0c080888193052401780c8810f00cc0b78086869303b41a4895f0e8d) (q (ReplayFast.packedGroup 6 0x239e2b888e690233e7c7c383f11eb10fe66918cf11aca3b0c69741a19d1a3cdc0d0878d0dd20fe4408912905220a4c8f192f723c2546c69051e3973e2f3a894c7832a46171c5e748118dd2115c8718f3b1022235c4598c65086216a49584c65805e3692408c457132e104e5ea94591dd90fe6374878d07f22e7c78443f988be12ac6328d111e76265c0718eec83433cdc74683f9034244a44088291094a2f5497b951b082544a668592f717090686408829123c20684a8d8bd49023548c5ea43f99e6e145c746845f008a43448f083f90b8e4f1c9de912904ee3cec79e82ed9022237446c8885104e49246cd82a705d944a601c912887f312ac0ee83f8a3c312946885129a50657f2868cf3d0af60c52082c8d7116604127a8c57b0ae241a2690cf111dce386478696af1ded104e3ca81a11e223b9c70c8f131e1a1e9cb578a8121a106863ca842308ae506446b88dd11aa237c459888510d204140d08ef51de2598c70a41a18f2a104c69081a11c51348636983f31a4104163cb82931d82008c0824d21918646b48f1865f1e05230e71393e31c2d104e5ec8f4d1e9e548c153827705d90fe67888f131e1a204432f87a711ba24ec77386bf2d890c56022845f005250647a8912911ae235408188b3117a53a421884490e564cb20eecf1101c6342a0d0cf571d863eda090c1dd18fa3a340d08f331e720c5446183f91e6e11f409091930aee104c77d89911dd9104e32c8281082504862bb8121065e3852461c3151e723ccc46181a092a3015c8d396b32a45230e746857709563cdc23e94e512a216a44618d211a0e264486d8efb04ee19642094d218aee53b2461c47d2c56133c2bb8ce9028a143446181211a0d0c5679c8e8d1e66068418a8d20a38b1dec2bb954511ae465c8a79242862b3c2402583150aee51b492581951c3e4f4c6d251b1a7a6366a8c9c577065d34862558d20a20f342c02b8ee69257108c2bb892b28e9434677b8ea11b3d34866908f088243048440643f98aee0b041fc90bf268a5b0a314c28d02ea18a251fc5771e1e115ca36924b05821a460ca869092a311f4b1594e50062013c8d880730452254451f84a50b29350e6a180571ec92bb668c8c191e1d207e36582ad103e2bb4a0349a3a17e06648f044458062013c8d88073045218ec89e8a591466111452041a19d1a3ccc0d089a317a9104e3bd80392c5610f426785a9082604c275bc17521e13a2e211850726fe4ca24d1c04b08be268c9d593b111b2065441392490d2245b4025845f1346236441392492756481c9d88b5f22b237ce6d784a31b512d7e71384a31c4525366cf93d31c311a466d693d31c4906867468f3303421a445ea47af8ef6464a348cf391346011422f88d9104e492446b91970aee108c25586910f5e253407182b519aa33a44c891c51df6133c098494d9346011422f88d9104e49246d289a311ae108c4a68a93894e34424a6c0b10cb24e4c71347af8846367c32c939315251a464d188d5117a57c446b869110ee453c2118eed0d961eba348c04508be268c46c88272492235421182b5084634446d28e1f2b86597c79a45b3a16a0ab44a6444b87da5c3211bc2a726d1068674684571e6615dca36943511ae2354459908b117a06847468f33089608da268cb9101c630fa225d43511b2209c46a88bd11ae22cc2bb82d508961a3c268859d894e2e12268c457008a00a489495f100ce441c218444ba86a236441388d5117a235c459946d0aee108c255859d01c63d546f98bde83bf4df40ef8690846f115c225857728da50d446b88d511b222cc84588bd104e08dc0d0c04b240e0b044b790912a665184a258195034208842688b9727a62e92268c029225253a4992931e846f22cc255831108ae108c6838b851a3233540228029225253a4af88067086203fc26784d1046e16cc5af88fda72633a22cec4570846346c5c28d1919aa0ad4014912929d233a407f92568897112c34784ab0622115c5eb8eef1a263d0c01486cb1d15112e2558311248107760ee8f33089651646618e8d0b3a23f25d8c019270123f697b94591935167602b945908ae1674623804b240e128c660459d80ae5164a1a88d521161674642444b83ba3ccc2258c7c8b3b4d74620444b8b3a3cdc36f84a71d1a12ac868848308964974601444b88ae51b4a1a844b11f9167679b82911d1a1bb45d8859d0072171cafe844121be1a3409e84cf08aa48f22cec6ed0b3a3adc601459d8522436c2ce4bb18dda3a34255842908ae50d424188d52116497c2258bb11719112e46c8827008a00a4969844aa4bf10a42ce525d894e3ade22f80451346236441392491a16367c1608a93aaa2386247ecb85172e0b04aa88ba48b3b0a442bb84ab01c64d3c0468023006e04f42ce8c0d245e373a2cec57728da50d45d188d711aa236445988fd12c9112e46b88d5116622f42188a93089507762ce8eb71e66077463e5257899e2d7a0eecf371d1a1b6c78480390b8e4eec5cf844121be0a4c3b784cf08aa3bec0ae81dc9d6f16747998c7d1d6e49567849253a5ee3cda90ec0311dce3c4435f95e724393ade79b8eb708aa117c9828c029d6f3a349d488d9104e235c8cb857717aa3cec7768f09008a492475b80390b8e3694688844123ae133c77d96c302ba387c94995c31e691676590859c96f7475c6d24b219d1a) (ReplayFast.packedGroup 6 0x465c0ae84230a1a4e4cb6194ef22d614c433187290982029c84f4449a2ee34aa0b7c89f02163fa40b784490d8a3a843aec2972a451b162558443242616a43ae90eb1d1a15dc9d488d7232e453c36282772bfa061c7ac8ef310071b0c09846c591ae453c3628ef28ebb51e446b914f0da25b2479c444988923b9c0688e8d234e061c7878e891ded112677384ab0886121412c8123054728bc4df823b210105be44f81a5054643ac74693a911aa05bc22491d724163d62224c68f0eb905be0d2889f054643ac74693a911ae15dc8eb86d121ce05bc2248d091c2e129c28691cf1e05112646f886911ba22148eb83ed2a2e065468884a70be65c1446142a3a3ae43ac74693a911ae215c873813d02de0a8c7ac8bcb1c2a4ff477a84a322d63bc2151d3a911be21a446e888511ae215c2bb86d1089208ec9fe8ae500060a8c7818e1709464b1c7d74449970a2f345d291ad13a50e66255844304b212147738e8d0da23bdc5e783ed04762b0c5668803158d069644f8399021606944698f0b21d63a340cc90f102de38820d2c1a507323d0a216c6c30da23e320d2c037269e0e6444f81a501a23a34216804b057a481c259940111aa422c85e8e79054a128c7c4442d8da23df20d2c42d113e0e647f484ab088609640d2921321b619fc77786d1138910b61cc810b1e150e6644f842d02160e640c584490d86253487590db01623a3413b82c1238a385a4a6c8d3032a02dc875894c8893012c44f82bd085a042c7ed90eb01623a3490382c11cfa128c7414399809643ac746896f05824ea446a908b0732065405b86d908910e660ca8acf02de0e62567d091054a464471a494d9d1a0b044a64a558d864e72516d1771e1d1b16361909a885b227c01b934f12963bb2085cfe90956042c2168a2d183229546b58d690d86568446b914f0d8a196469290c703160a046984a55945a10b47f48acf0316227c02582bd0852048c7a186c30b62294477d8f450dca1e7c7a3877514a92b3e2168a2d1e8628fe36c8eee945b10b40858a3f00fa110c06887811d1a475ca2c8eef1a2655d446e8885094e28b251fc10b01a23a34a2c842d0096481c0489783248110b60858fe9085a28fc2558c190852110c0918acf090228ba51fc10b085a227c5b7818b01a23a349d488d7232e453c3d1c577085228fc77d86c30b621e8a5b7c04b085a042c05b80d11d1a25bc1608195085228fc8c98448913f3fa479b442d82160344a2c8e8d275223548eb842d113e47f47ac489f8d1e034474691d716dd10b606894591d1a10b43ae80d11d1a475c5b7945901a23a342168a928ebb516468384a71de910b6025896f032a0b0405b842d089346c470a442da2724ea2085c0b700fa108c22190eb0f02227c08586c32b4216c4a4b88d711aa00048a788b3117a3cc421684490bb619649b786730eba1ca4b85410b913e01f422190eb0f023a340858c2b16164ff4ad890630946417244fc07d088643ac3c08e8d0216108c9d488d71166227c36184d58b6210b48a784d4913f01f422187811d1a4ea45858bdc89ab1964b07936e82173fa401b810b269e112e22184ab08521214906410b806e4d3c03e844321d61e0474693a911ae237c434889f10ae465c585857721ce05bc09e91d7016e2f345e58ba507da143422596c32aa6135413c83650215483612c920ca3c757348f0c4a32095089e01488d711aa22cc84588bd0b6e53a4218909128c21354113516da2da57342518f0ca2db235484592a11dcd441e46a908b25423bca728c5691abd156633285592db239420e3c6550d62071a87dd16d1a2543460a890fa9fd301f422185f91f3f43ac3c04821904231b23d5c045004e040c3d58ad29c9b302c6e68e4d22863fa2761c81114352e5636c8f5896431b2c388484580ae35721ccd2a11c69042e08583988f57211498d41318f461eac09849678052587a410c02908be549c10e88048f5f015c61647a38ef61e8c3d74781824231f20bcc82112ce1e02090c1211d1a05e459084a315263c240258f352652481c41c845508be215c8ba8bd51b4a4d545ca4dc9820633826a1c2f31a21207e8838bce8c33350c60545b3adda302a2a9c85710ee04b2222c6d91dd9104e6d98e2b22863d8a176cd41228633b20efc0290aa505e60908e8d03be104c79d84451e1205e42d98eed2a3651548d390db1c3e0bb477d45b380961ac440f85b304ee186477d41798d622f545bb81788f07199416a877c888b3cec3588e8d0826199479b87831b922f54a72847d2c5611146884dc9895607744d1d6ed179d1e0e3588b771e1205e66d293d5245609dc0bc441388ae3cec8b684ab0cca3b0c68842ed827a09dc4d141df9e72068609081a103be104c1768f091e6e4bdc5ea42ed9d1a12ac02f845f05da0a449ea811b0f064f1c7958a799bda1d0c737478380be120c0258dc91fb2492408186ed10462b2c53c42ed8ec6438c22f804b1d1a3cdc7cf85c70072436c87894c726c609dc29e82ed173e1aac3748f871f6e38a415b96aa8827104c79b8f1125ee2f7a209ce8d21c63c446d780390e864d8c71341df824206840ef8f3b2232104a0efc1a11d1a3cec88c8eed0522145c79b90d1062a1e0c2d481dea2534ebc85f4f9f80963b9c85a90e310764e446cf4ec381c60c420d0c1a11e7134866b28fb51f0a546c2528e73209a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42413686d70a1a108c2258fda84db23f4136807d08861e0408486050072052c79b85c708821b9c267866912aa235c4cb86e39e6a1b762518f3a8cd3029442b8667a9de3bea302c0a5068e00c4af38ef71a1653bc252885b0dc63c32136ce1f00fa110c3c088fd0c0a09b486d86e724a60a5a136cfa5014a012c44d8423254220e442b9393246609b400a802717b218b62518bde8c0b23f4084862d00621814af392a11072215c06992328c5b0d1c302c6d91e1d070e0e186fa88971b2cb8d84b2885b4dbc6e643cba26e5732137c0a71b7106fe3028b0e821301f422181090f023a3405381bf04de0f2c6d3802f292e10b435b86050896516402b8d6a8897112c6894605808a2b4c0818823293a22f4707444b894e30b21e5c1bf00fa110c0848781014e369c01783cb292e10b21e5c07d088604243c086b7079510b60df807d088604243c080a7161e2f5c7a181ad806206b21e5c1bf00fa110c08487810bf2029c21686d10d9a3e3c7c386dd0322469c225426f837e01f422181090f023a341378e21014e42fc0cc883b11a6209c7a19459178909be7778e21225255d20dfc07d088604243c08e8d014e12ac9d4946d161635fc5cb82c10062335460c81adabce064404441099e6609bc0ea8423035a0114014949702124abc26b88b1117622d4a14908b117a20a446c86c70d621b2c31694ad2832573407f85670cce03bc73a841519e2129c0df8e7e821306b40538d7f0052525c02281d50846143415a8b71104a22fc46b94ad00ce50acaf895cd068a08740768109109a088648b88e90e1506b60ea84230c0a00bc95784d7292e22c445a9429211622f446c86b10d965734316866701de33c402b84a7176d03be85e909128c2512c1e5822101de06b49f288608ccf38dc2518e328c5b135c286926f029619a43338a188c0b029c3028d850846029c5cb80312db2547c6ce4605814e18ac3028d7e8c571994255831119a9181628680a7009646246cd44db916222f4af88029008a22ec4148067043a52b4a1580ed116a236451b88f315964f9a137c26f1e650bc605280290b6e0bc40d494e9018218b2137c26f0052011430288fd255e135c45d88b5285220a446c86ab00ce506411a857509b639d49da82911c491816137805f0852029c25584430c0a13bc241862b09ae052c0648a9f03023bea315c05f0852029c6dc8def1cb60d1a302c02900be10a430292af09ae22c445d9429117a20a44ae83471c4918160538d7e84df029c221826f0c0a3074a2c90428c0b10a427784ab0c0a00c4a2c951f1f6639c40648dee8c0b10a42418a2909ae2e722dbc04b2329136e0649683018d09be137862b1c62029c01884db12de3bba26dcf7d1b72458c2b48f7e84df029c2db826f124212944a68d8719e6181426d8ad6929b029c49084a5129a33c2490ce6b1b0a4abc45a963b1cd909be053842909de2954252826f124202941098d5c84df09bc017814b0192135c4cd942903021afc2518fb484df12940538ce1014e37bc01880a71852022c13b826f1b85295679984ab11fa458c06480c70ad2168c2068fae91fb029c6d245b791fa16dc5c6496f92de28b68b180c9018e15d47ac840d1f0d25be0538dbb1852022c7ac827721a2128c6de462b814e2fac5f38c290c5516de5eb84ab062230a405385b6929b029c6bf92af09b74afc4584213805e44640258423254220e441d908b1166005446088d515ae10c410994612aea136a490c0a71b4d09be1b2826e91fb2f5c08580a7a1c6029a44fc029008a108c1788b43280a10c484586671e3921160a18199217e0d942a98838900706641b2814302591b1698c857121162354a7e42399cb600a447992a129d210c441d908b0e56209c46088d50eaa5222066c029008a1b2ca0495272852589446a88d904721cac45e882728560334a5641a58096481c15e81a48cbb345438684a31a3504663698118868f01f42218781014e108c0589731068e1974773865f132e235c9c98e188cbb129c788434780fa110c3c08c292e6219940ea80a70cba1b141a38f590dcb1b946cd46c580fa110c3c080a70d891b960648e308d8b30a4b988da5094e198e78180c91c4d197661497310b6d18ae5cc8f5901922e9a2dbcb97174a03245e640b181623442224d2af19c10d1e35f85b681630754058834726ba422c46a89971dcd0d1e8b68f108163108c058802908924d7432f883928ce18ac1a344498cca089cae68da5255e23cc0d2cef502df128c77840b182162e640588921255d042e950883928d22e5a058cb9917da4abc25182f117d1029e03e8443014e11747cf40a7821606940b7889f014e21147f4810b034a05bc44f80a7006e12ac22180b1242616a486d934f04ee29547a140b19fd2042c0d2816f113e029c01b84ab08861214602934f03163f8c7cd86590d860a049fe90e914663f943728fe6814f108c053945900ae062c22490eb01623a349d488d70cba1b147d9465da29e465c2608d628893062c02b945900be0b542248618814f12ac33190eb1d1a19740c3880301c602c477d93a911aa22f446b914f232e15dc26088fd285657c42ed80a71c4923f62538c3e9007061c32e90eb1d1a4ea446b914f232e3464394c4c11df5061e14681872bf91b1632c88fc8cc719740c58a2d1df505be0b78f32898315dc40140a790ae) (ReplayFast.packedGroup 6 0x3360618e8d21e60332133c06704dd03367468067018612ac06682671eb20aac1368c29054509b60338ef30186060c8fb80672c723bc402592c32116235413682f11dcd0aae03380c304ce3d640538c291b75099ea2a93c91f650336746826701990a8e3108d2684db2f8ca0c92ef0ade3e1a133c1490186060c8fb84ab0886084e2418998819b3a3405380c300ce36e49e48dac80cf03340338783018504660c691a6821308ec5cb4105888601f43c04067819a1b2c22180671d1a029c03e8121020a2ddc72d8d9e820b019c221807d0242033406181052dea199416a89a2820b019c06686cb096623548458e8d05aa029c6bf90bf0c56367a069c5f902460b54242825905450336066844300ce029c03e812101a62bdc6d640d38956110c06980cd00be019c03e81210bf24de416a825904761b4460490da81a70334033805f0956110c03e81210bf2121411d82d500be17e412c89be819b03345d28e250062019c221807d02423a340618ec101a633a42538e17020a15c4ba441058da253f446e888507da230a069c04b12d61b145af40cd819a110c0338e8d05aa030c03e812104da1df403380c3014e034c08284431d1a01f4090810900723b0436884a7094a3ebcb5582a71e99041622180671d1a01f409080a70186034c08480391d820b5468a84a307f1034e74680391d82338425384a51be2370cb578dea819b019c06180cd020a034a084c57104ce4d52082c44300fa048474682d50956042408283110b650416221807d024204647608031179e0414aba4119888601f409086d10232129c7888ef70bba46da08cc44300fa04843688e8d2aea235c46e885710ee24ec9aa8119094e5ba416a8d2082332f345ec870d0c5904262558b8500622bb47608d0b2aea235c684887711ce1972069c0cd00ce030c0538b9719aa469c0c6844300fa04843688e8d014e129c6cf957511ba36bcb5c8d9c819b019c2218e8d00fa09b43c04067818643cc06980cd0212011436584b311b2209c33282d509563864188802919d2019c44d82aa821303340698665018647dc16a84ab17560c4436c8b82819b034c06181d50a2e029c08c8109019a367a08cc0d30186060c8fb80a708461b2c25988d71166453c46a86592e264ce43b7854522c22e842678ad7180d034e06990f30185034e0698e710186060c0698119094a386471184a725de389c71486bf156e197c1539422823304640698ce90472386208cc0c301a647dc5d240d3818643cc06980c323ee04647ed8e5b17b9046625580c323ee034c2fc8443090a0b5412c811901a6084c0618183095647dc2fc8443090a30a44cc81491799084e16a80c323ee17e412c84ab088612140538b97023308ec4df40d3818643cc16a84ab01a604641888f0e8233034c24980a5018647dc787811903bf08e468c411984262e42069c493018604642528c2903be129c7888f0d1dee034c288814910a5077e61484a523ee108c253855903be3cea2acc0a517b22f7c5e681490c85046606191f7084604642ac8b851a16346c0efc6bf0cbe2adc46a933903bd156608c8493014a030c02592a1042620e443b8f110e1a382477b85670ecd046624980c3030647dc3478119170a342c97788210da6347208cc4a3014a4a84109908b1e1a235497781191e25124e16a80a70956124c2ac83111b99156624980a71852129c6cf8d9d1b5e44243864493814e335406191f7014e367c11c8b9684db42fc84588d528f1099ea5394fc8213009c022865908465024365844b04fa235c46a88d918da53ac28885150a26453c45e88270b3e5c4ca1580650e4e4282061cf33014e030c084880d0212030c4268e1f0072547c211826704da015c878813d21b609dc01c951f014e108c7d990d10926029433388d72b9a47847aa44939c0233941e584a31bf109b613690db04ee00e4a8f918484db00e4a8f80a71f660d942498dad24662f74013826c892700e4a8f8fb321b609dc86883650a1a0b542118265014a48cc333885b104a22fc46b8493096612c433085750daa250448d8c23008a009caf885e300cd09960538dee82132134061810904ca3a3470c82d5058214349d488d7014e108c216860526de1862132c1091c920424061884d04ca00c4a8f84231fb6099eb6c8efa84cb2f3c2118861008a236c013814b014a1434133818104ca264a133c4ab0cce209446b8067096612c411a86ab0aea4ed42ac8ff084cb0994919885910b6099a46dc277051a4614787484d8186042442692ab1c312136061829121b6030c084884d0956516422185f9090a0a449a789cf00462184052850d08462f3c022826d04ca48ca430c0a71b3d21360618109014e01f422187811b3e0294980813d0a1a108c430937b109a3c4445dc4a71a1521866148efa909b3e94052850d08464dec78684a31e21199e286885726de5c02061c0c31dd918160138577245d09b6022885910b6209c46088db00ce57c430384b2818709b430286671c4a1b4436c80c319d2129c71346678a1a108c2258f388c0b09b447e81090c0a387ca3c88d710ae02943338e8d05824d54385cd110cd3129479a466780621784333460595ee18145d2803915ee51e446b8857014a19a474682c126aa274c5c246698bc253bc5e6460595ee2f3a136c26d1dd917860c085e084db387c03e84430f02)) (q (ReplayFast.packedGroup 6 0x235c8a78067002a03bc74685770d86465c098800513223bea002c66500ce00144a88d10800b110c03380ef1d1a1b0c00285f90956070c5e54005ab42236441388d710ee1b0c2118891018608ec57280690bb60014080810708961bec9b482a10a1614242d78948820b019c03e84430f0203be0b490f081633c44a368dae802b03bc058807d088600543c08e8d014e3d0c6d381051e7e128c7a2896b26963bbca2c8bd6820b029c6d380b11e8601f422180150f023a3402593290d8a20ec777882728b22b4c5eb40ef816201f422180150f023a3402593a9240e235446c908b104e424402582bd014e37cc56980ef020a3d54a2c8bde820b4784a2c84a317b103be02582bd01de0a9477a40ef854a05ba058c07d088600543c08e8d014e02c4077819700ce042cad088d7229e465c332819b2dea04120cdc0a7172e367c31487a28217019c469819502165bd48c98ee68217464c8d840ef80fa110c00a878100963a3415e920701de042cbc18f448217019c4c895a111ae453c8cb872881df01f422180150f0228fcad088d7229e465c7468067098243c40ba8b94816301f422180150f02568446c882711ae453c8cb8e8d00ce029cb8e83671b4e367c2608eb71b3900560338169002a4c04058804b01de029c878810b00ce28545ee410b9e8636b47878b0f16164abc36695cd09b503be033816921e24c042fc8123014e1b0c79880ef00ce05a487880a70216065e6d396f51e15042ead088d711661b0c033842309aa43c4082cbcf0c5245dc77d40efab42236441385f90956110c02f8b0b090a367c9c68a2e81630054058806702d24c0479c40b1812202c407790fb1e8903be05881d511da3cea058cf3300ce1a3c0ea812511fa02c40b490f11e1102c695783d7017622c200aceed0db200540588eec8177422c45e80ee8163012c44d8f3a802b019c0b480b1020a042c01c95fd04ee065c77980a7094617847ac804b08463bbc6cd8ef102c6009c2b495cd0a0e2554a6288d70676232405d940104d600520cbc23b1101042e05384a302163bbc7738ef116165732090c33b2b99042e72d8af71b3d04160588067142a252c5e540b1816204147a1910723c502c6058812101620754053810b1eca36ec7c68227255e12cc25895cd0aea136a085c0b102163bba090c12102163c3c04881de824308e4785410b80be0d1a058c067016228545ee810580ce05a401c80a70bc23cdc36d80390b8e2e7c2208739068613c2058c067142a02c45f3834717d502c60488067142a029c0858105014e02c2085cc0b068e3012058c0b117ad04160858c2a819b43cc74640679c3e0334082806703aa029c03e84430242568436193fd11aa2ddc8458daf217e04be2538cd481870754053807d088604843618b771b35019e061819728aa065c03380cd020a06940ea80a700fa110c09095a111ae21dc0cd803100ae022c13b8cd50cb23bec1b2812f04ea002c15e419b83aa110c03e81212b42029c2558b97170a2d8c071812e832f019c06181dd031a469c5e5412f86ca0a0432c813f11ae235443b819f025e09d40cd8197043e001443e830d2351077603380cd0cca0a5ca918bca834b04140ea80cd00fa110c0cc88d30f01041608281a50186110c746945521e6060c25591f71df6052410941a580ce3bb2082ce8d020a030c066866500ce029c2558423034a43cc66a84a5094e36a428881dd1b9e10b42dd41dd814e47dc0c18b9716e2209446b95f523d656fc07f86c70466380a0d2ccd721e60c446d9410581863a340c191f7019a029c8c790f3011a008c13b8b97020a36a42c191cd22c2128c90484cf0ede453c459978d29d2373a082c04b0cca108c44f8511258610b441c40cd80ce030c06681a503ba041402f80311512022c7d98277108a0c8a082c26503ba069408280cd03aa12ac133826d09a2450c9a59067094a35e2136c0cd020a077413285f9014e12ac2218bdd0f5606fc26790cf09463932133c13f014a42fc9a085b7107630cc4608731094630fa132c26503bb06949558267034a0a44a2c8105019a075406184ab04da09bc15580e317be06fc0ee42aba8b20a4413682ab037e0bb69a58d4485575164148826d171909be1489459094e128c94e85a904de06fc176426f97125b345c7426d827e029485f93410b6e20ec84588c111aa1cc485b826f04da3032137c4a31bca30da133c1a50522436c0d29459020a03340ea80a70956099c13782a301c636ba151cb8127fa339a137c29128b2129c251929d19b62e0467185a912cd099e25581050bf20694a2c8443090a0a4406681d50186029c85f883b2116209c46088d50e6242dc1338dcf146e2e8a133c0910dbe128c4dc8de52ce2072c8818abb1bf906960338f83034a00e408285f9019a019c0618ec11eb2050c133826f0546348c25384a51a421adc7bf857126aa529c25b42a3814a110c85f85b710762304a30816f1b2909be1338067019a04141378d07094e2f2c9a58ef484df019c9a08bca834b04140668067014e12ac0d28dbb1eca0a8c136c02f217e20e441d908b1166230446a843128c217ecb2941a580ce09b477380670062030c7608f59020a03340d2826f2a4609dc77a83652c220af432f88d700164cba137c4a71a0d09b60668105014e019c6cd8bcb037e4d2c20984a31ecd041606681d50209) (q (ReplayFast.packedGroup 6 0x196463391048163117c0128066802b3cdc05880151e124bdc79c85bd1dd9005605880051936001497b8cc529ca001400a8c8c8163030c05881091ebe2f2c7798b3504ee4eea084cbcb05062cd2058c0c3016216f478480050212066c5ee410982121aac3698f39042e3cf20cdc6db27762e7c3cb8294832f065492840b181623bb2085c165176902ee2b4850700560584a16950f25222b7441540b19e6e02c405d8f0925ee16f479c40b1800a32340028c7f01760014058810b198504be20682948217001464d92f7198904162ba947511ae19c41c480f18b5203c205dc0bb17a9034e2e38b9f1dfe10e205dc04b08be030c05d813d245a4cc48f9882b105a422c04b82df16b902ee061802508be034c34780bb02163e347b08f8b277609dc082410b88be012c0848f431e163cdc9dd8277259e463416f92bc8177009422f804b1b323a34085812f2b9a12c42b3857524123e1c4168dab00fe02ec0b288231eb2019420694d6825f117c46b88d511b220b4845882728bd042e6cc8e8d004a117c0258109021604bc2588567241220b46d5918d01760b8c33c412f91ae23644168827231a0b8c8c3410bab9a15a446a915b21160b6c04b4109804a117ca9291eb1792235416b9482820b46342c3915b105a242c74640d381a600145ba85bd17c9034e22f80c3004a019c77640c3800a31f2053c82d16b9019e14491ec800b030c255810b234e0414084800500ce029c98084d0814f019c00280d3088601f408581050f02117474691a7014e06fc9fe8b0b054656c42528dfa80cf0014069844300fa042c0828781234e3a34053804b057a309402582bd037e36ba002c0d3088601f408581050f023a3408480c3000a469c05384a7025e019c1468197172206fc6724067825e0014061810b088601f4082878108ba019c253810906363462097c005088601f408581050f02117474681090186012c903812f051a065c8f0412f888601f408581050f021174746804b240e019c061800502120c6c8f040d38216042408280d3018612ac0cd812f01c602341488fee825f066c05380050186034c085810908860414746807d0f0211748d38067025e2e2417682a28337029c00280c301a6042c0848443020a3a3403e878108ba019c45d812fa34e110c048812f033620ec866419b904e2304a9e8dcf06ce3032097c04b234e04bc1468a890032008c09a8195217a20ec413819718164c246e641978f2e26e2097c31b1fb5042e002807d0886060c0bb878108ba019a084c0a700fa110c8d381050f020424b7a971d172d0426221807d020a1e040698109018612ac68584a701c63c42084c00508ba042c0334105818600148d380d3014e040470580668203463c00c945524ed034e0028039088643cc03e878108ba4d8c03340c381861174002807d0886034c8fb878081a7030c22f910b08ba001403e844321e61e02061c00500ce546c0cd80d300ce029c03e84430186065cb988e8d0f02366c5e581bf26963d9a061c19b01a600140338177014e01f42558443007243cc74680c30cca3b040d08f590bf2046c2448d9b02aa2f2c0818a708187034c77984ab088600140cd807d21e61e042fc93790b523a3403381772bfa09dc06980c32b422fb483f88d681a70014033951b0202066c082800500ce05dc053807d0956110c069819f1d1a1e042fc825902121c0c3c685430a8a159c26794fd11b2209c09783991cce008c8e38c02825f1b446329428821312ac22185f9090a1b44002806702ee029c5518acd025e479408485dd02aa2d045e6952d1779067eb988d1081a70404033807d0956110c0cb973101a61e020cdc1051525065e6888105820a3bb20b7d3190ae23812097c23b17bd04164a5800500ce05dc082844300fa1e0497791310da63cf2085c8d3032a04d400c9362820b111479c4101800a3d0403340b184fa012c32c86cb23120cbc950851b22a50016799807d0886001422e8781016204049558f3921b609dc37380ef230a387a058c0050162040622b8f088163001422a90df00fa110c22e87810dce436c14b85c71e6d005602585a91641001679980b1000a005403380a700fa110c0808e8d0f024ea446b88b3025e015c0854101ae6205a46858cd5025e4c0401784d7116a3464a1488d90d62573468d84a31a2902c600280150202019c05384ab020a05bc5768a151d1a4ea446b88dd10ee22cc442812f2a46129c13b80b1243a0af4957800b2156366a0b7c10500be019c05384ab0cca568446b88b3025e5cc425283111d1a3c34495881e825f1124685410580ce029c08297311d1a4ea4085c10b0c0a51b45e7410b972e2c2c6cf41059a16341c72d8b848203019c03e84430f025cc400a8d10800b00140828039002a019c05381011d1a042c097945900ae3462097c0a7269e36b43028bdc8217029c0338015020a00140808e8d2752235c8cb8577007212ac0858a93025e1294a9191a7027a05bc0cb86d10d6e3bd20cbc5f908861654524867f0882133c84992930bde22b47a6416f8bf212ac77986ff0da20e8a097c0a700ce040474693a91526237449d8d0702de346a085c0a700ce040474693a911ba24ec085812f17962f7c0b7c6d12dd104be9fe86051b5d042e2ce80a700ce04047468605025d0406b988a1519aa34645c292ab15ee341a002c1052b42) (ReplayFast.packedGroup 6 0x10cc29f40af806a044c0bf80af09ce48ac27e80ba861b4b04a7d42f3815a059c97142f187e615e40f642ef8ad632f2176d43d04090b160a78e1c857b060498042b3800a3c92150c2a116d90aae303946085530c9c7ed42a397a6479477542a1a3ca31ca136d06b0d7641b2135c6cd20dd099e86181be84c741048ba8fd8847f1b2c1448956845b09fc5e4422784f630f210fc159043d08860ad81531bed087e0a98dc48427056c0ac8fb883c7107451041df8902593a0eec27b23e9065e3e0859a824315a4bcd4107a8d222fa061c65f2d89001600280c281db2dfc02b8c4a800b001422e80ed27fa009497291d515ca09dc0cb81071b320fd40b2814f1d1a3bb479d8da51df6387cac5840927821b7c79a8121044d041e0768025000a2b9497293fd020e3bb47998f3b0dbe59c407e4197800a03b49fe821e820f03b4002958b25c903b6002845d01da041c0ee8197029e0f2c79a419783ba041c02580ed000a117479a8e1f2b9a481c0ef88d51d1a20b4845942d217a065c6d241dd8946001408383bf1e7503b608380ed000a0efc37140ed800a041c1df804b01da11749038f331e763a340ee8f390dbe59c477d827f03be20b4847938f01063c246d2814d22de387a0efc839117e235c17741dd88461b0cad088d30cb20f9448f88d6820f350c076c0051dda51e446a908b25420014a3c88d710ee20b468885292f81039e61280571ac9032e5fe80571a6d02ee2e180e6802b1ebc6b64005800a005463e40a7a6ca14dc00c8440809b164c5244045a112443200ac01505aa12ac0538457045a00b402e80bb008a24540659425211e03b4a2e804d0b7e0c54459857b03c6539c5b086d5295a250441188a5117a41e4a7040ed802a029c22b805d1d1a0b5411680bb0196423ca12813d01da09fc7998efb112a509c20485672ed6387a076c13d005a08b416a89151e72129c0ee92ef07365a2a065c457105620bc45e8827116a5384ba895f529ce2d8410e83450b3e1cac43640bb802a029c22b82f300b9029e00a82d51e6e029c78480cb1b320f8c10980bb231a09dc0ef8da5277a3ce205dc025008a117c415882f105a22f441388d729c250ac0329187096656c425880ed020e08742bd823f27ce21ac05d88e9098a13e2109c0a701960054012804508be0b54bbc882b105e20b410988bd104e235c2a494e1285601948c395bf01da041c10e823f044221aa109c45f105a235cad88f348197005479b80a71e1209ac06582131e6615dc13182832ab1098e41688d729fe1b72109c2131e6a012c0659203265220e44168f331d1619acaac42138196067c1098659050656f441595588427345402b8bd8833f098c68940cb84d6110c6a1804b01962f548e08da50056054c8b99315105a065446b8213033e3cf2065cf351a86012c90383bd08aa45d46d240a79e12029c06541dfa50a3d0a053c01505aa3a3479b826703be117c13680a71e663cd459b942d1c3e4f046d241df97aa09ac23e81df04df251c79d4267802a0b547468f3704ce117c1368f332b9a5e5c59a426d88be3cdc00a82d516ba2cd4416922d05063ce49de881b1b4a057c77d426784ce09ac2118bd51e6611f40ef85690a0e206479d426784ce09ae5ea92f71e71099e1418bd5238211f40ef94e51b4a3cec2d48325271d032e78480151e6e1c2c065827704ce4a1479c42678506032e0658d43004a117c8ad82658ad23cca065c70b01960a0c79c881b01f9032e0658d4308be00948ad8f390ade249c79e40cb84ca350c065821e84cb117c6a1423982fe50f442440d38ad2141c06942278966549c46a823521164f5c180421388fa488401a843b09be48542e085c904a21bdc2c087850f6231bc2b28411080244f4a3d41e59aee1aec6ba41df806a0b1205dc4230175005600a8eec83bb115c8ec4015800a005463e41d9814a16da00ac1d9002a09ec5ea908f105a235c4178827105622f422b948d129e1cac01680670eaa5d420ecc1d9002a077c0f28227050a09dc79b8457005a019c0028aa511de077436982db212220e484588b311aa2d84a0c85a90a4e084c30e422783b2087e5498f3a842f582470f42139e8e26cc77e41e5802a07640ef884f08ae45740f284a708ae45746ae84a31ca107966b284a5208a15a482641df83b2005422b8f3703be0ebc3cb878d03ca1b4c7ab88a9094e213c68e41e5a24e58bc13b82850b524a5c78141df88ae00b4033842909562b6c57641dd88ae594c46a908b117a4244a3082a91009076600a8457005a0aca0e7d4672c8d005600a8eec83870a6c7ac40bb913222f41b54015802a3c22058c82d10ee14a200acf370186005479d80b1017506862bb815b2c8102ee79c92f717aa117c01282b281631afc79b80050956110c33282890162070c05d8d1103423a345ea91c108fa48846d285a902a6073a0d0c66509562f5401a91c108fa129402792210876369403a80510b5243fcad4863b0c4e06f40e7921714c2290451089ad02be076205dc665034207743348f3703be11f4b278f33017636920efc0b117a9077668881c38caa0a2435f804b216a0ab48878839107e54bc5e0882d229e2cf4442947501065e343b082eb2aae1f1c39381e4837f1dec489917e802b129c00a41a59c2641220d0ce8d1e66576c79c4015802a34420cfc6c71a69066e36996008213)))) (q (q (ReplayFast.packedGroup 6 0x46322d9c3e320550fe679285b307f23cd42fc908307c614a435d87a70cd22f52294c3e31e750fe678683e307f259c4367856f1fba1aec3d38ef7179e009429484b48b670f8c1fc96710b6619843628faf005a3d3479b86bb08c608b2362c56f005a59c479b86cd0d8a5a2c305466187c61f041fc85b30daa59c433086db17b23d3468a872f1e6d1b6e1f18f3708c61b6c3d3848b16911b6e5ef968b0be916ce78686cf0b651b563db91251d711b3e78886bb0d8b1e9c33445b39e1a1984b388f110f4e15bc77b8bcf1e6e00945f08529ac82182c46e8397071a39da1fcc3f918f60fe481283f90b6614a4301cfab0c06408a334c66914c916ce78383f98b660f8c1fc86c48cbb2bfc184865d16651b163348cc10d32331a1fcc5b307c614a433486c51f5e413435d8f0d005a3cfc2ba83f88d8b3cec34cc6bb2c6119a63e0852b0f6e4494ac9924f0e1e149c8a483068a5316cc3e08d330a51026e0d48ad1120e026a32ec38715f62c5a2d9c3e30b6619742108f2f17a63ca46878f270a0e197c9bf929e8cbb3c1c2d9c65d0b6617e433486bb05aa1a646208b6d190231fc0148465055e543234cc42121062f645eb86718cbe073a334c3e3190a420c5ef465d87c6199c2f384b511aa422c33845e787c61aec78845b38f8214a42d983e70bce0f8c3308b3f0cba3cdc23184b711ae237446c882d116624144138669188231d45b68c85190231fc01494892c2a1e9c3bb86170fcd19a6847942516c209dc2d4868d0ede1fa433481651e7e1e9c7a246699f5e1e9c78145b38f8214a42d985e79f56179c5e98f2918f63c9c01481650eee27322f3cfcf1932176c7e887770a0e19ac2f345b38f820f8c2d986990a4d197659f84b511ae465c77b8f0d1e16042c63b45b387c61f043288b3f0cc216cc3e095988b671f042d9460f9e52343c7938e1d0c1e368a294c65d0cd210241f191250a5119c67888d0b253e2f3a334c409051e19741f186688cbb0f8c32e852b0d8a0fd487085b68cbb1b1429383e307ea19442d185b287eb0fd432e86711ef11b1614786888b67164c2d9437d86fa2a2c574837f15dd0df61be839307062c321beca9506fa2a4234cd1250ac919e61c68383163119c635e903a8cd700940168c00870b0e143ef87d1156519a68978b9b222114a62d185930a51199e2ba856f1fc1198636686bb19a63fb48418c3a85c31aec7c242df9ffa19847e942dd85c20b7417282de85bb288416e89e88cc332ec56d8d588cbb1ad43678f7a87eb1b4c1fa86bb1f25195e15689e88ca31ef43db83290e1e1d421b8c65106e229843e68a648ca3293c52587cb149104060b481008c5b11944b344ed8bf213b21a8c3511cc90c4e0a083d083c3078418946298d8618a2315cf511dc9084e109968e81ef006407b460d8d661c8a19ec5490c19086e2d8821a86270cf418946138cca184a314c4632071189e210926e8a9b1f042a64621882a282a18ec05306391876a1b8f088c3307fc03c42df85be2772301c27f1785179e0b292908bc73ebc7d583d71f4515e65198a350c0628c2265c14d02be3602209c5a30af10e061f7838081bf104c06f8fc081ef132c07b450587b2376207bc0f70a0908be11785e30bce194475f460586362e2c67e45fb8bf6350475681991c9517ee18d8cfb033a33b22d7c2451fbd149e2d785270fba1f84533452794461f5c512422f8a4e08bc76345e78ae615ac75e45e38af63b7c2b78ed28bb73f3c2b58fd08b7716ec44945bfaae6201a2ddc2db138a0b5c4f445b794c229943e18a628b672d4c5a887c916490ed650d8a490fa6293a171c409076a0f743b582e286e31f7c3e88a6885c710241b842db85c60b6c4db45658aca16cc3f087d314d116ce53087cf14c9016602c80208b5f298c53087d914410e0658c8b1107022cc22cec02d2521161e507858716aa1f8459445878fba1f6c3eb8b268b0309fc645457993763ef45aa87c9164d15965108a230f96289a1c5c9530d320dec1c589f086770cec7d545598ab232cc0b18c4c8ab305940af8de086775f2419d8cb28a5f20c4433969a85df32cc1778cb48a531f9487b8b4f0f9e2c921c2caab0f962ab21bbc37715d60e14589837d16350dde1f3837715d5149e3c58ba88a3700fca448837012d142ead894a722d514261528d1489ff040c01f8fa689fb37d40818ed282430484ae644f9a3724452274d17b0ad2179a26dc03f05cd0d861b08a7489ab1f042c944d1805213a2262c1a302b20daa260c9272011124eb20814f1c3d0ce601f8465004a0ce45f792ce8913058c5da445f807e2b7a225c02b1b4111262318f36882f15ec2b8901686570cac20b44458062399a219cee904f23be2216cc7904fe3be207cc03301f2195a209d47d01be3f22208d23f11f614ba200c50704890fee0b083ca87f30594b2043f58da228f21f2c2950d190f8e24f82b284af44048fd8257065a13fa1ebc5690a0e46eca8642b385663c5a1e5c56b0a0e50fa090c8d7232e04821b8c3712d250efe089922b09ce05fc1fd8c6101c10ebe19087410b96260a1d1c16d24ed0e6e1118256873316a43d9438995f603821b5c5731af90d1e21e8439003214f49b243438056368a001c5b720e6000c954433b82a23162193c96510c90c9619087410f261512191c2932acd0c6e0d1876c862b00ac93040bb8d0a) (ReplayFast.packedGroup 6 0x7c1f180e700fa08ac1b5802d0196087c7469097022e12d210fc02d1d3e12d4b20811791ae05644168f5907a2423a065c02d012215bc1f180570196038c7468117212e59c40ac815309422fc46e083991c75032e01684c52ce259040ac8141043e032c7228399873218b2262cbc70db659c4294436b845601f4073836b000a12847ad436b8ade007c3e083e300ae0dac3d380e31d1a12d446b882d0bb612847cb8bff02b248b21b5ceb1181a0094b2081592ce23e72115c07d01ce007c1f186bb04563e1435d856f0f820f8c02b836b005a10dc02b856f07c613140ac9425105a235ca5884b0898b00142508fa8886f015c1f1967d0b5252c4b0f436bacf2119436d949304ee235c2d5825e84571aec03e83e3000a12847e5407d81ce007c03e843704561e9c2b787c107c612d446b882d211e09dc2e8422b803e039c03e84370f4e15bc3e083e306d6347c74d8a49034608aa1b5c56f003e0f8c2f38e87096a235c46a88df105a24044349173098a34ac66d815906d60654afd85fa898b1e9c3e08ad1098a38e46df93350f7224922f3c7a70ade007c3e085db87c60a3c2e8c7f3124910de2b783e3086e00b42b783e31da212d4b2088d702b220b484782772ace3bea2d5c7970a5309fc75444379d62351425a92030346239400081590c163e741e8c2772acd01f603e856f07c61aec1e885fe87f3166c14d43d18bce1aec073801f07c63b44b388d651df60e5e26281592235084e416942481cf007c3e0859901ce15bc0c7c6bb1491039e00f80e707c63f747c2805707c63a5c7a2802d29624fda073c01f0f8216642b780e71491042e2b78a4881cf007c3e085990ade0f8c36680e7031e0e5c10994251062219c86083d1021635b42628fb88217042c77d43d19dae042c754439784263ac46a28f9d1fca1314100c8f71769063e1f18201031e3e3c1fc8e9f02b605c44ce418f851e00b4822818f1da108067588d451ece3f947f6800503460a3c0ad8fcb2b1e3034128818f0002008c86e80ff1231063e0ad93ef0e89039e36687c10b3215bc0e5818f01ce38dc69490851d3d039e2b787c10b32072c100956f00be509441580e720e639ca100c9a70636340c67a80a91725063e03e8eb11a8a3d9c7278fe51fda001405482c102820f443188fcb181a115407f818f00aa238200fc01f1e52080400f800509424002096c14d04fe0d942d58085053e20cc41585f310f2421c0ca812c859700142509014836700142508fc6803f10dc0d98529003e1af41cb87a704021f041f1972f115e5a4405987b905961e5caf784f30e7a1ccc343839f165d0b2e7d583ef05950e0689283290e7e0e02165c2d5054e1b7cac982ca886f0e5c294801f0e161084177c4370a2238720d9c01f072e180c7d583ef036614a435e87a704021f041f185db08421744b9882ef0b26199a2edc3970c063eac0d98529003e1af43d382011f9e176c64c955b2e6225d491a8e468c0706cc00f83970a5230a46598c990a0e108421b42cb9666106416a82a705962c222e8c0f7086f1af421b41b38a52007c35e869881ef596c2888e60803f0e5c2e8801f1dd64f24658401f840214a41cb870b0ba212843018fab08421e9c3e083e3005a1c9c7b4865f04fe1c8c0b6972f036622bcb48801f01ee36dc3dc815f010a2a9c53f91bd10551c8e13f865f1c5e384428887228e4f080493983970a523eac13f865f1e2a387428883650e47053443d4603ace23dca2e8c70b072e14a410087230c063c9c7d58c7b2e6243ac2e88bb5049223d2301c3970e46180c3854723872e30a463d82010e461c2c1cb85291ee63c9c1478057049222c45e98f1508b64a645b0472389420802385cfcd072f14a410087c107c61aec38583970a5644940de84a12842120ca0e8b45168e1f64591470b8402128437dc0051e091a6632f82a7016227ea1cbc6990a5106f63de9593037a17ca1c6c397071a1fa2294c3e30a5240aa36dc46522b91b562839151174514a610083e3071f0014ba64201871e3ca41c782010db614a436a86bd0f4e30e43e083e318523eac1f786df2b26423459946df961214ac58046db871e14a436a86df0db519a614286688dbf343c6178c7a8db70e3c78346d584020e3c77545298b660e3e1c78d150a520f8c100838f209a1aec156860f859a27a2294c2011efe0e3e307856f0a5230a41c786d51a120fbc35d874909691b563d386bb0ade0ab425a88dd1276197c353438f8402341c100860f071e14a48fb86bb0ade12d446a908b253e2f2a367ceaf2a19183e3078cc10402183c1f1904d1de23454362cc2f1e1919a6865908e8ccf2d4c2958b248c1f0f8c100860f1dda31f435d856f096a197605888d68c1f15bc2ffcef5190a3c44369802d13fd0e3e1c785290d7610842ff86711a2517fe10085290d7615bc77682ad096a237449d944887f33e3c2008dbc871f3c3433383e31e221aec25a88dd127608041f18959289108061fc93c9260243ac0b48201071d0f2e0528642871f3ca47838f270ad6183a100c3f90f820f8c14887f3260243aca2c82bd279208021a5c50711f1080609e87c11df60d2c1008bd908ca17fa100c13d0ade0f2c35d87a716a62bfc1008b330cba0e3c5b443cb9e8a2f7c6d7846507950d2e7858f0d1e22141c88f4319863222841a587e487f30fe463e4661a4f6)) (q (ReplayFast.packedGroup 6 0x301c43480570bf65a6a0c7d67101cd05c6232962481ef39fc61a915f1ae1039e00a8f2901c7005400f87c1045e16641f1818f2099035600f8ecb002b007c3e083e3002a0c8c06a80e301ce03b47d5841d10223cbc3d381971dd503b63e080ec81cf03dc07180d5064615cc00a801f0f820f8c2d987a701ce084c7d5841d102206740cb81711915065e3e086bd16661ef4899838082e309dc3e08811083a065c1f18170833b1f041f187f30339084e0cb829a81cf005419180e301ee16cc32f80e6833b2bd459986bd0b01039e3d384210ae6039c1778e2e82e32cac89280ba81c703541918573002a007c3e083e32ce23eac1f8817105224f5479787a7033a038c0468177094237445408e52833b0f8c14887f327aa3eac0ce8177011e0c9409a89b12aee2a7457a8393162906767d583e3237e18140e5822b042505c61918015003e035407b96711f560fc42b983e302e20bc4071819d043e0bfc250857c85ff09dc02b802d02b2021441888672d3607c40ca95fb094237440818c0e843f035400f8015064603dc1f196711f5605c43e087a70ae6166c1f187f3149d06761f196711f5605c407183f10ae6158c10f8277033a31ec016852f010906760ce84a11ca5087eb3883e31f5605c43d383f10ae61f040cb83e30fe63eac10f8b2b29762afc0ce827f18b10bc600a832301aa0bc407b422b8fe608ac53f42f1ace23eac1788c7a842718140e582130a562af2178c3971a1d084e30281cb157d05c61f88573197605641cb8d5900ae306ca12883110ce5a6c0f88195033a040c73495fb1bcd039e288819d115503561918573002a007c3e083e30b32039c7d583f101aa032c20e81710eee2ca48928b2b0f4e3cba0b8d0310d7a3dd206ac323002a007c3e0859901aa0a443e083e30fe615cc1aa85b281ab03dc191801501ce3eac8118171084205743bb80d482e315cc1f190311976141c0ae87770b3903de00a8f0681cf007c3e08599064615cc00a83e301ee0bfc17887a702e2475c14987f316a61af47ba80e71b6d05c600a8323003e1f042cc80f707c60bfc17887a70ae605c433383f31eea0dac64541718f82166417887a70ae61af47ba8c8b005a056c0b88277010a092441541719916141c0ad83e3080236dc10989030ab6157c27b8195033a38bc0b887bb08a10bc62b983e320623dec28383011976056c122945d1bce20c443396bf05e239a40ca866e8603141c1f191d70526379c0ab88f885ff15cc3e08f5d1fa61af41f987a70ccd03de00f87c10b320c8c2b9801507c60a3c07b82ff0f4e40c47e98301197651648eb83988603141c3d38573005a056c55483011ab2015c60d93cf048a4a444188de70f92219c0b881ed033a39a2180c507210a091473481711bcd0bfe3e0866716a60f9c89295930b0e285c18040f7851e0c8c2b98015064e0d2ca2c91d707321e9ca7a813d02ea03dc17f8de11502398217fc8f912ca360c48182fe87330f8c8188de729624d821a5c327064600541a58cb11e4e0dae124851886970f8c1a58573206232ec283802d02b60dac6ac805718364f3c12292911062379c3ee886703da06540ce866f1cd10dae0d1960d28490d2e2b987a70f8a40c465d8507005a5362193c28f003e1f042cc83230ae600541f18fd31f9e1e9c19391d70fe6371c0ab8a81155a05d4723432787c63f3c3e085991932056c2838fd30f4e15cc3e0865f064e015c600866b279e4a4441587dd11322604295897e864f34ec0d182b714250c8e00f80151d75087e3f98afc8403166c3b380ca822f00b4847942504ee04f4ac4868c802b007c00a86d300f903b62cd8766802b007c00a807d8f82166c0854015802a01f42b7801f07c61aec08b80ed191e1f041f18323083a3a7c2cd87c11d8503b635d856f07c63a3410080ed05221d8c046821f045714ec344421fa69e005c3e082910fe61f041b883b506ae55dc99b841a81db02442b783e301da00a423294930c5a10dc46f85a9192e21a41f8850b18c61ecc62981032d6108061f187c11d1a08042cd876705224f54a2c86bb0ade087c5c98ce71a6e524c081815507e246ba10fd4590ade1f040d1914d2cdd08061f186bb198d045e64f8eb11ece51641488c0d27aa373c8a193eb1c9d005600f87c10b32005408540cb883a20445924015803e1f042cc807d07c61aec0658117002a12840028f70802b1aec2b7820100ae00545ef856f0402524c31688d70b52465c3ac8ccd14d6325a00ac057012215bc147821f01da00548eb86d529e9087e147856f0f8218b42d4868d224a331ca7a83ad076908066388ed705224d3c0468037027a0d2c6cb41178d7615bc3e08c9f1fca3ac47b394590522141c9a78c0d011a1fcc01b813d076a373c4b283e70206479a065c6bb0ade032c08b8f8f191e34a474f81a3229a2fb410f82011eb1087e8eb84451b7a510c71b41178d763a5c35d856f022e08ac10f9459199a312c64b81a3040305741008b3a845715bca4988d711aa465c84595c91ada29ac69b421f8ade2ff45bf8c2d17260fc40ae82910a0e068c19381ec822f0a3c10f811728b2331a10fc465292618b446a85a921161a34ae4876f1ada312ca2d91d719cd045e5bf8c2d23ae2e8c073c1570695032e2b78d45193e3f947588f670346516460691ff107a219c59d90951f3a475c6e7407d8ade) (q (ReplayFast.packedGroup 6 0x19c6518b750d96034c63580a708de096415089c4814f45d408d80a7189d019e79286cb01c5001e0038cc91e4a001c0028c272012019c23784a11ace065c24f905a80cf0094033846920a9001e7928f3518fa001414482630602001c2c78c1108de0672003c0050646280c5e88bd7000e141c40c849f17bd0c06144802500ce280c22a856706020676504819c860300941328a0284c72f5412c82890d9610a48f280251582019c501829d08aa11a42b385690602098c0c287912ee237b44e38a82864715a460e431992f64dba180cc1d004a15b403342ff89f24ffa010c0550992131c2a880208527163c0c2840d052652acab2820e85e309ecaa340b5816a088a177c5070cb21c94006889885c3140c1968712859700d4b15909321610a4e2c7879120ed09a6adb95f9093e0f3211ad117045218f2115c76f2c35087eb938c1680e7013c039421d9aa202fc8154003829e000a109c28918f5080626b88b7255d07be22e900083db50dcb9e41e38d9600146538fc7051200b4bb08bc8833b0a744394197888e08d41568289128616a432785d9227e24d449e882d108242e20c7c0051edd056e0e5810b839a26b2076c0052001038e144829881ab1b2c069c59509d2292205fc2890d6619541568943088e42cc4b490b526d6555c352821d2a02011c1e78812814f040c4c6407d90821d4a02bc287102e24c444391a4802b1f0403e83e3224a015cb188005002a01f405380bf07c606743e08593014d032eafc83cd2b6d02fe05387c10b360f8c3e0807d224a015cb1880a707c61f0403e912500ae13543c980be814f015c085407d802a2e7c1f180570f82065c07185b680af015c1f186d305c1015e2b787c1014e166c52487c1002a029c03e859b07c6056c02b856f01961aec2b780d3278e0dc43e092d11c0e063a069c5c70ade1a1c13b829101a5032e1f187c1002a056c2cd80ec80fb029c03e86cd1e6d029e02b856f002a1f041f180cb0f4e1aec06a85c702b62d4c0f184d5277a1e4c29d8ab1014e440c1908efb163e0dfc58b41e3973e005206ac0cb0f4e03520d9c7210b3e17f42da41978f820cda06ac6bb0f820f8c06a912514c903561f186bb0f82035453280e38a56149a06ac65114c9032e065856f1492035413b80cb002a4aac02b856f07c6135466384b511ae20b48c6938f1b5e0efc5ef40bf8a7614dc3a7899f0aca080c1d4898d01c227f405f8df081ab0f8c00a80572556032c70389d481971b3400a92ab00ae15bc3e083e3000a035406580e302b6065c5cf819d8a6e13ec7904197a77a09dc076831906e2063e3c387c12b364bec8a5832906b60db45628cc7277a171c97b8005031e2ff460a8ba309f6057c29e8a8e831f00948ad845500c210e45398efa81971b3406a8057002a0f8c065415ba24a2e7a065c6cd019609dc955856f01a7331c97b8bdf004a46348ad883108aa4304069904481db293c3e28a4c81ab001400a92ab00ae15bc1f180d509aa038c97b85c7277a1a3429b84fb087210b46ee8cad16e611548ad40e387c6414a06ac0150f820f8c3f98f370b8e1a341b8856f2b360ed2065c005255615bc7df8cd3203641843bb928d0a0e059494880251875015eb3880570f8215bc0264057ace2015c36686bb002a0f8c065899128b2061c00280d5223a401a06acee31d0230ec8a18dfe8197015c3e08599002a0f8c14787f30d9a1aec147856f000a3b4482985c70d1a032c06a8ccd195a055c91b8c5281ab08840ad9237201d032e1da83ad2b360e1202bc6bb03aa59c41f18ed10f8215bc2c987c107c60a3c3f98409076900563e083e3003e005402b80e701aa3f4481b8ebf1eee1af41f980cb01da3ebc20e80e302ee2a6c87181551bc5038e1f190371cc63ebc1538365031d032e75f822f0b3240bc0658b2523ae0a4c6f18157155205d41d6965b0d1a16a420840d581ce015c00f87c101aa15ec07181970d7608020cbc0d500ae1f0400f80e701c600542bd83e31f221b4c100418f963209a458040e780ae005400f83e301ce40dc75f8cb51eee1af41f980f7854e09ec058888281cf015c00f87c101aa15ec0c786bb01ce166c06540e781ce03dc071418f81ce005402b80d501c6007c3e083e31f221b4c1f981e301ef007c10940e7802a015c06a801f0f820f8c07386bb01ee10744088a2081ef0f8c00a805701aa039c071879701ee151c46b882d1166045c64040f7802a015c06a83e301ce32747b181b30d8a3502073c57b1fd63e446678e7f0da600b40a0964080af0054794805701ce0a4400a83e301aa063c9f5857b05224f54a2c96711f5e0fc475180f70af600142a388df10d207c40f681971766304c0cc84a1171d065e0818d891bae457c2508ce281ef516416580f6831f00547eb4057802a40940738015003e1f041f1818f01aa0fe47d78197209a067409e815902aa314405687b32bf606542d486bb1f5e0fc42bd854711be21a40f780ff02e22de402b803313624b8a0b8c02902e1067600a80d507c6039c0c787c1003e0fe47d78197043e41320cbc3f10af632747f581590a8e425c46f802b10d2372c8d9969a831f005400f83e31d9615ec0c78faf07e2065c0ce821f02b2050c62f421f998200b484b419d999e39fca5b800510624054433969b033212846b8419787e215ec64e8feb0b42425c2a3802511be) (ReplayFast.packedGroup 6 0x111e002900881e31b2c3bd955502ca45fc4198831092224bc860823f0a665ce422a80f0888b001424e9004817f02fc8074439800a386a21bc589022605ec107840d006205ec2f842c5858a3c9a1ecd4251e0d0f366ef84d71f990efe9568ffc85bf0f8c16f4391881a16240db816b0415049e08983be815f0ab43598285107220fc8a78885214e0e44175400f87c602bc50a91a7006247dc0c0808b04ee049c00783d9079a3bbc82286bf2a0d0f361e68eec87b3128416643cd9e76387c1d08efa876b37c46c28dc30743197c1539122801f02bc018808b04ee469c0c091f7142a0f8c0078eef1eb23e147b590d11c61003e1f18127015e47dc0f78031234e06040458277027a28541e5800f04af00147d0400f84ae098c007848d1c35095e8688e1e83df00147ff418f83de3ebc6ce8fa1031e3c220f7c3a121a207bc12b8f0887433f0c1318421001f197c153925b1e36386c007864284c714342838e5884af063c71141efa1a235fa0c7c5690a0e115ca1f41279dd60f8c05791a703023eac8fb80d1142a02ee81590231bbe397c052955e815f0f8c05d80cb015e029c0934133800a32b2093c0af196102c60898256815f02ec1cc8f25016202bc7c38133052a4b6a057c3e301960f8c97b81270796001405790091ba64b6c015827717762b52093c005200502be99f80ae81633c941cc80bb25ee0f8c05881ef0042063c7c083b51efa049c6dc85070ad2058446b802b12ca20b49f841ef873202ec1f1811304ae3c941e680b1800a02c40f78021200107be00292f707c6044c12b9011202a07bc11340b1800a4bdc058802104c6400c36884b511ae20b47ff942d1ba502c600292f707c6044c12b826307421b4425a88d701620f2e0028f208743001480d865d14ed008601a92f708e256dcafc85cb004213c2199d52d0bde424c2204257a5ee11c4adb95f923f6015427185c320f6114c280833304ad02ee05d8c8d01760e641f183a11936330421b8cc70842313c1ec813d030a05b464983cb18b510de0bf83d9a5de33221d0c0bb193602ec66080bb07b20e82216d6bb07c332fc6638c4f0ad24abc35f95ec87b30f8c2108cbf198e1afc33843a1996202ee79280bb02cf0014b5b412d825a38c2093cf811efa3e142b4966a81770e6409380bb1f0e163c3c6961b25de05fc0b38f631ff638ac1f08db282cf4bbc09e8f7f0b1e1e34b0d94251056348c8398e3081770f8c09383a107c6059c1cc83e31e7a163c3c692ef2c3604f40bf8185284a20ac84383d906fe34bc14280ba87b337c46b292df1ce50e8669e835186fe3f720dac58f2191049e0938eec8363044c019842c824f0f8c09381679abe0dfc82641279e123c941f1816707b200b479d86bf0742044c01992512c12049c0da81b1099e094ca14891908aa0d44a3d442da4a2049c0da81b115f1059e79283e302ce0f661ec86bf0d9e10761bf8d5c87b337c41ec90448837543c6d2416782ce00b479d86bf07433ccc1a4c5690925059e0898033016e017c0b39609015a049c1d092f12ae65a341a486bf1e750d26520898d14c20d24528441184ee23e21bfc2ad0cbe09ec058895b10720dfa08bc82d1166045a200cf4f1b620f647a343f9a8ca58420a4c0a5029252021cecd591cd240c41ce903687e72104a4c43df8aba020a1eac269076d0f4690b83d704ee48ea1e7c5072e690f361db8f72863b390c7af42e1800a3222099c1850b1e2804149404582fa044c05682e1026650cc18e9205243201121dfc17d041d0ede0028f6a876b11747b5439f8d5a175a1b5c6c306d50e660038eec872f00bc0a480a5294221548a3415b88ca4822003c15b000e3c221c9c63304b10c66442893b211602fa187c289271d0b262b88eaa83a300a429a415b82b63ce20cec571061d056e1c9819d05923c943658311063234741cb81d102b50e5e18c82c903060c4479286cb033a0e4c2c78b8d0052119490f942887273c940ce8323093e2f546188f3a833b06741c2c3111a210e060028d0c833b3cd418c83111e4a0b2436591f72a360672164cf250d96184c14c41d186224d8c0bb8019011a04e409a89b103a20ccc12a8297073e0b2416e41d183a20f5492283df05b90c3e1878a7686ff0004859431986323ce21adc05323d10c66003835b06323f521aac32f1a710c6679a850706aa1b2c18c436d88c641021b5d22524050d6e79983551e6a1b2c28384212e3654321aac0071f9a408c1888d511e6a1084283865904fa0a9492d800b0e490d2e78088fb255d01f6210807d24b10cde1668b02864f01f485a4319aa1a0c6446b40e381c627e2192c16125fe135c3364301800a401207ac17706d25a9409c83b701ea0f52150d05108d2308a06ac5711d9d019e012845e800f3ce47928f35064a019c00380d502320c048fb8e8d000a15c41504301a3ee3a34365964d11be21a40028571234e548ca8d84a7149209dc29c94c70b52485c7d491ad1cb90356792830101a90c9613480679e4a019c191c0051e2d0c0636b800685430cbc6a34265a1be531c2678455111d098e2b48ffe833b0c6c0e589ac80cf001c3be806681c725a42ab936a80cf001c7928f3500ce11bc86f85a904ca53b2033c4a11e4a3cd412c8265065e19643658b8523ca25f40e78d5c800f3c9403380a704d2001a053c0051945001e7928007000a))))) (q (q (q (ReplayFast.packedGroup 6 0x1414808423f800a2a5c9628ddc837b543428389f911a906c60d88c9b036234f41f18351036306c40de8cbe83c74034a6f80bf9056422c419893b110a02fc80641bd83620f8c20e9044836331f40de800f03c61ba43558f25036208fc2ba841a847f06c479284c70801078e792802d0842078c11f849f1ac635941448081106620ac501892f10e108fe0f183811e49078e79281bd001e1aac0d881e3093e3694a87942d0ad2127482680712095078e355802d000a40cc19b908f0c1620cc415882f1062159c2b4892f110a24ec42390c11e461b840ee816109ae078c11f824b064a10e41fe93272bd10c962868ea5064a30bc80f423f800a40cc11f8f1e8497117c7d941e3800a078c80941dd800a36820decf2503620f8c0de84e3258a33820dec1dd185e414a0d8cf3318fa3c94002800f005a06f478b86ab036106f61f1827b085506c60de824b093a3cd40d88348886f58446b2442ba11e20b446b8f3b2c223cda133cc85055a310211fc1650ef6555411f8266880f46647d98289192108fe9cc842b047d02ee05d8faa87eb1fec3fe4319a34e1a6c0454299850e3cb2109c04f0066044c32341bd8066044c48c409d87c61c0a038c833063220aa026d02b185e354200fc2131e59003e776800f009a0f8c065400f813a0f8c007801f094a01c40de91f7059a0a647ee8d3d06fe326a14cd639053235943698c47092234ba14cd6390da6195c3698cc7086e3ed20dec00f00e21b4c04e801f094a0f8c0de8031142a579c068808b04ee0a6469e86d309de0a646b28d5d059a0ed426b82a716050a661668bae837b02741f1800f003e3cec63e84a506fe3442038c09d001e007c25283e30b661af403891f72c720b3461c8fab052a09e45714071801e16cc35e809d003e12941f1807101a20b3461c84ef136a2c0a038c09d001e007c25285b319620dfc6a8404d809a3dac0028f73009b02740268071094a003c00a84a501d901c60388381009901c604e83e30122003c14c92f7009a001480382ad08b9013604e829925ee013401a800f0f82281420383e307ea354402784a5037a0dc42db85650f2e106410192f500e10136203809d07c6003c3e0829925ee0fd46a884a50b46013222ec3e30f820fd4307440781220f8c00782cd080d0b7e1a1807f1e4e05846d14299813a0f8c007801f05320b7c36991f72c721294002845d18863534696849187de03da22ed1f708ba0dfc053445d800a1b4c8fb9639195a3ea47e5843787de0a9433442df801e027400f82992c723eac1f791f7094a0f8c16f8c451ab21af407b42df801e027400f82992c723eac1f791f7094a0b7c35e82ad08ba10dc7e0445da16a1d7c41f44378cd232821e6c45727e90a6604e83e3001e007c14c84a50da6001416689e9054a0a9c6a64337800a1b4c2ba950f1b410a6604e800f003e0f8c25284371aa240ac35e82ad053213bc79383cd066d0a666a893c1205632c414c882b211642d47f94437813a003c00f84a507c600c450a85e11f5609e416684071ab2354c1d08cee880f3cbc15686bd13d10f6642e90b485330b141ec409d9e72027436b829886ab15d40f742999dda0a6463e41ed800a041465241978d9210dc92384cf1066542449785a924e102767768f391e4a003c0cb809d03da027436991f70f8234f425285a30b260d540c091a686ab1f042a6879f16a107b636991f7012207b424f89590c1d07b600280911f8a15d41aa409d8da647dc01887c103da0c8c02a953f08ee468451984ef147610ac528809d225a1e6429385b7093a43ba0cbc1971f06065c7af8197191a30647928d23000a3dac71f9768832f065c7ed81971e4a331460c8d63000a401424f837f20ad065e0cb8c9b05333c9400782890da60a620cbcc7d18323c9422e840708ee127c68881971e751176792888d18321172222d4db247d10de0b08773248e2d6441884912f610c7628380c9a6e224a4b89400f863a0324792800f094a09a41c043d599e2444c697431d81920c741ea8f24863b003c7928445019209a42528005063a0f8c97b82cd092627a41568f20863b001450a91f71ffe001486d82770dce39547d09113200903260078f250192127422340c9801e12742228031086e03442f08a1507c6003c8fb8f25063a1bec0648f590dca3bba064c005098a1afc80340c799e2338406480c7081a34ba21bc00f093a3c9422291f7001e10dc50a831d0a3213547af84a31efa13e47c18e311b7219543134519800a3f0c26286cb0601131600284b311ae22cc7ff92af1ba50c76277831d000a128c26286bf14763ffc2918fc28a071afc3688d7489f336f45168e3689ab3d6c7b68e2d1b6a0324063840d1eb1131e66483e3094a359c7c3837f20b511162228f25001e12741db444587c6131c0658f25000a328c792844507c6131c27c84d48a030f8c26a44f9a5ee032c27bcbbb1e6d131e263849d001d138e2318d60898f3c940028ca31e4a0f8c00784c709ab089c1e544c7800a0f8c25284c506fe5e1469c44c5af7a3f2a249c6bf0da2406a222c4451f061114792800f191a12946918493128e3e12249c3b70d1e5da2246c005094a351a22fc289000a3ea430690a6888b3c940078445001e3c9422f849d014d117e0078f25094a1274203445d8b7a3582203c0050b7a351a1fec1b70f510cd620383fd0669) (ReplayFast.packedGroup 6 0xeda05fc0af009a003c1f186ff1e4a02141db40af801e02740008a09001e0f8c37f804d015e3c9427b8500816b0c042de848c81634dc4039c82b069d015e1a1830c8007408c6a880031cbd00060268035001e000402780bf009a02c4000800f013a163c06380570dfe1e34b0d80731eb247dc6468db9005604b2039cf250002128412b8f250162003c04e804d00ae1bfc000858f0f1a586c06391f709421aac0398455000a328c14284cb12ad01ce027803500e601d421d90a50222137c05a40c78b1e044c0bf83f511c502c6000804f009a00d400780b1017f11f405dc0750c765392058ceed009a000425084a5001e015c37f86ab016243c450a90eb2a4604f433f80bb03de03b42b4850704c902c602680010942003c02b86ff1e4a02c405f845504ae1aac63e82851792255c002802b02ca3752058cf25009a00042508057001e095c250964f08aa22bc35580c701a21aac25288af2c9e1154660967f022600d414a80b10be64554070815118b503869ff88d7232e141c2b4888f222a133c3b7844118c203840fa837681a3001465240c7850a00144ab8165029a395a05fc04f006a01cc03a92210876428c2e58a7b044502c68da832905ed015e253800180ae0002028c04d25ee127c02840af8042021624e80b0800300041db80011ee50146026800f0dfe01448fd8111010a1894afc408588e25ebc3fb95b680af09a402640518c7657e2000c04d04d2013400786ab010a4bdc23e80570e023c94000805123ee47049108c830b5206c40028d4b19ba3534621815f12890146007804d010a015c97b87011e4a000436b810480031f0423e92f70d56001400091f72442101c2d48f1f00a2001465683c52f1501464a18f208003001435592f708fa00d400090f121d6437cb1585cd027a18ec2e48637099e107c03c861900a21e840fe88090f6a0f741c585e28003001420383011f420014651800501e2078c80780bf0002020c05790b280af003c026808525ee11f43708057018e063c06891f72442320c0d885a9001e1b8402692f70d5600146a58c4301ee353a068d2f70f3e06c423e92f701a243c486f8d630c76111c8e980790c320d541f781fd1651063e0638057010a013487591c1020b06c4068d2f7188e00146a580f11a91031e02b800f010a1b84355804d25ee11f400280c701a247dc2038fa1244216a48fb80a7000a3c8c80280f7800a1dd433d8931106a0c3c6d040d1801e013435592f70dc2031c002847d01a23edc7d984bb1b823e8ca87810516d63242068c00f0dc2013497b800501a2401423e92f7050e1b5c07b40c7800a11f497b90eb2382101c063847d23824bdc8758005080e03dc0c79021201a066c8ab9554831f11f48e092f721d6001420385bd01ed03460028fff01e2401202bcd51009a021423e92f7001e015c06891f7244216a46588c831f561b843558f2d06860204419892f239619ea068c085031e003c370804d25ee1b5c02692f701a232ca0c7c04d00ae3eac0d3800f010a11f497b80350d5609ec0c74057810a06fc7d5804d21d6003c3708cbd07de4bdc65c91c119661aac02b41bf809a021497b91c104f643ac7d5800f0dc211f401a86ab037e0cec0c7c08310624304419892f2046063c81441bfa782168c8119029218a40920d8c0051a590216191804d001e0f8c37f809d1f5606c48fb878d0b1e586c4718ddf1aa232c4142802b138e397c042883310f206fc3868ffc837f271c95641b19aa23eac026800f07c61bfc35581b11962285487590db075e19fc34094c7083e0dbc0df8dd11ffa394c052955f1fe906fe13c8f2f07160ab41f394848363408c7d5816506fe0efa0d3c13d21e215620c7c1652e7210fc0df40f7800a32bc0f68caa81a33eac14c879f19720a743bd89d680e301c418740c79f463edc0828fb2809b3bb406391f7009a31dc15984a1009a342c02683e306a1013615980c723ee128463e804d005a003c355805f07c603442fc818f0dd253ec419882d1276235c0d38d1b1a3a03dc06187d514ed069e01694fb1056422c419888504f60a9461782f12a220bacaab8f570092011c1f58240831f0f8c026802d018e47dc00786ab0c361c040408833125e21e4504818f15da346c684978d01ee0deca0d418f805a30bc5798f5481a30134016800f0d5609ec8f88f36809b0acc25082b3009a110cbb240c79e1206c406380311e4a0c441f195e721d6469c045813d04ee12840f79731094a063c1e540c7836200c400786ab03be0f8c50a95e701a2022c13b81a7018e34fc6a28ced074234aa063c00f0d5606c40ef83e3142a00c4af380d1011609dc0d38d5d001e1aac79281b10566077c1f18a150062579c06891a7011609dc0d3868100aa031c23b953f0c8e1ba4317864503fa07fcbd7849d09ea104c6b340c7813a138c06341a7859a084c4ac89791f3239240d38fdc842713bc79983b509ae0a944f041df836200c418c41b18362128479286fb0362128479281ef036212840d884a506220f8c79281df001e1aac11f82130dd2092c2168cd118a20f34653424b995a333c629845728d64ffa11fc1b1094a0f8c79281df13a21204b2783e11981077e0d884a11e4a003c355800503620c4425281df04261ba46e9800509ae543c5ed8575202d077e0d88f2503be12941f1823f0496118c113424b800a)) (q (ReplayFast.packedGroup 6 0x20b48c680c798aa031c6c6414d871a3bea098cbf909f6171c5cf801b09ca137c3c385e8825b12ac117956f2c810486255856d0b26357401f89bd25f904469169641105a235c5f081a482130c6c8ff41059ce2358c6f78815209503f6ac6922c81ab035482540f78f2a3a642b78e90818f009430580c71c0d03be2d684b711aa422c623929f198d02f6824856f20a902ee66280b582be37ba055c15d02a23832009c0131dd9016e25586ab0d8e0e62009c01317a9016622780bc80430a3c3c786f10b7e0eea009cf09013a0c8c2508012803f09dc1d940138646004c02c802106e61b9c75b818700b633fc358954511ae465c2bb8cf12d86133cb15846f003d016e67f8d63223a007e6b0801f19c10086191801300b2008402d86b119fe15dcaa288d7232e453c0988d2e8043008402d8cf71a32447424e85851abe02ac267962b08aa34bc2858cf08043016caa88cff1ac644746978d6100423382055c3d70d6e358202dc0ef21b64aac13b83d51a310166009832300b61ac4055846f2c56133c02c86e7051a3adcafe813d07ae127476588631cd9016602d805908de58ac26790df0b52127435886550a2e13a4a7f921711ae09dc8a795fd0ce604f43bd83d71f5d016623790df0b821724b1586650072145c07790eb00b23bea055c3230026016c05a86e71d6e061c358803f015602fc39d40b58646004c02d80b50d6202ec05540b5a1b643ac13b86650a2e03dc22a80b481ef56fc46b914f038d03860078eda817f11a453c405b80b6447479c405b80b64aac15080bf12224ea205fc00f1dc102ae0078ecc80b700e428b80ef0dce4aac8758fb301a211bc86f962b0b92170402cc321083e427427887a106de016c264838b01560ffc2078058802731f400980be81a3003c79b40bf9a22009432f82b701fa256a009c32301a202fc0098c470d6202ec63540138886004a05fc0bf188e03842d680f701e31adc66140e184e6331205fc0d1004a02fc07880e1034233fa078c0bf018e02fc06440e18d1e1adc0f28d7312c6038435040d18646110c06880f10026311c2d686b101ef00fc39d4013850623ac00940f181a20c8c2fc844318fa004e3588655004a0a0cbb991810fde20cc415882d0ef21dc4497893b10f2235c25a950d0212004c213842504e258a446788cd056225c448e95830bca1a8a068c0bf01a2330c0078c4681c32d9489540d18cbe02fc79c828f0192031c6b0846917c2235c46c882d104e2cdca16802519d233549e08363007634540e7800d00ca03fc8a084cf09d604842e1937681931adc79b40c7a53e422c79b88d517c102fe1398f3881772444aa240b58fc6437a057c1031ba5027602b8f3a810b3ed40218e7280c7075410480ff00c60d0454d84ad1531020e826905309f648dc2678bdb1be100562558fb7002a3eba040c691275501a61f1900680af12ac1f1405185224d3c04680370321013e286865f253e20e442b88c9002253ba00fc157003d01160b481b728a204d2021c2812225010664a93a52cd50086081857702c6090c23488d511b2237c91a882710d24924034909503e200340218041047a0fa4b2f81ae803f040c2bb87f108d2235c46c88df00d6209c43491a3249201a484a81f109b200240218041047a0f0c44480c4801f4a7c9d787f0800750dc09189a88003003c026800100424bdc028800314121c0400f83b7001e0134000802100a2000c97b8a090e023dcc00fc47d094e45d40c292f70dce007c002804f008a310c1978caa808b011478f404f8ace2802022c44b1405007e3738c7b003e4bdc814401f88fa45d41a192f70dce007c91085a90d563fe404040038042014402680010dce011400182e11915000e022802100a2013400086e7014e01340108001008a000c252805125ee1b9c00786ab197232846598c4504fa108c32c804f197a1dcc93480c91252143443a8c5906c241f2027c045009a0004373802100a2328400184a5188a012c65992f719720e4473d8c58808b0114027802100a20eda027ceeb008b000c0108051009a4bdc05a8045004201447f94045809a008497b8003094a11f400086e7001e007c027804500ae013e001804f000205f4089804d004211f497b8035001e1c042068589041206ec0e0825328f62ec4a19404f8946000a022cd571aa6021466f86e10722491c6ac8cef15b220aa001c04d00424bdc028800f0d56013c0018045076e0e040f7800506023c6c00281bd1e41011601080510006003c026804f25ee00043738045191632e46508cb3196a311465d84230a0e0c9a022c00f009a008402780451dd5013e23e8035009e02ea022c04d00424bdc00180511e2a01146a882df10561c74415908b106624ec442821d20790116026802125ee0004001805108fa343c373801f008a027441582c50105027684590b50739000e01080510646003c01086e1009a014497b80010dce1aac04e800f00421b8402684a700a211f497b80011ee61b9c00f8003010a015cbb24003808a3fcc0019024813b32f46458cb9194232cc65a877308460c72042ccdf1aae354c0cb8d5a80430004007809d141202140578f25009a000437380a70042013400086e71e4a02bc74280a6810b013405f8e8507c6021205fcf25009a000437380a7015f0004007809d1412003c02680bf015e0f8c37f8f250042) (q (ReplayFast.packedGroup 6 0x31c002800f009e004c23284a5019202042508e8d2be64ea446a80d1269e00dc06682491bad034600280d5203d0206009800f009e031c06484a52e620344076800504c6407c80a829121d64c0409e808081db0014131846501aa0a448759301027a3c6c040c005005211942b4959f287e16a40408d8081ab0014759901281a3128402740c7809e129c06340c9800a128478c40c7801e013c00980c71e660344146818b02760322068c013009e3ccc23280d1071d034e6d7884b1d2d034635895bf23ba3bea064c46501921284066c0051d1a57cc6ee40c988420ad470695f31afd031e009800f009e1294063973108ca10841e78e2308ca108415a904c818f1194b9884211e8a1954adf8e212d6a3cfa027c057009e3442040d49311ae465c2869178809f004c0078f330192013c23280811da257cc6f840818026003c79980c9009e1194aa88ed1058239ca027c0d10026003c79980c908ca013c04088b511b203069d48e8c810317e40148465255e03046c5404f8bf2004c0078f330192031c0148465016e02048eb95511df6013c0608e0c81033a541608080818f031c2328e972be6218c9d58daf22b2389a064c0d3019a00a42329057052243ac06440d3819a00a42328f3905224c0415e90eb12da05a477d92af009e35fa066c0c71e7503264b692af1be1031e014846508421ac4adf9357285205c446b851f229e086cbc6400f89560f8c00740c1855e4ea2007c167001d02fe2508ca2801f003c79d40bd818218e2007c013005211942108c7d00ba584435b88d7285220b4a12800f0a424b5a007c46500ba003c6ae401380263bb205ac28b0629004e5ea805706461284009401582063692009c015002602d478481ef017a00146a38005017e3cac80240bfa1e63a3405f8005007206244b08f1e817b00146a38005200e43cc7468039017a4d8c05fc1dd000a1d0c72a40bda2ea48ac9ea84550b5209dc0f540b5802a004c05a8f08817700dcb8c40b5816a390405d80bd00c6438c01c918f1512358c14889611e5604f467f8dc91a3602fc2bd92dd1acd02fe79b8efb19aa33a435b80a5096e235c46c88df00d621dc4138869018a49240f88365070e0afa05ed3c71ac502ee05d80bd018e03241508f2b017d032605e803901923cac6d287431c3d03268c78ea701924f140cc80cd26c63a0a066d18f1d4e542c064c0271b59031e9e38f38817b00fc01c91750312489c22a8961093a3d2c064816e817700e48c780bb0072463c0c48177027a383424e8d8b02563a4205dc9611d2902d624e8f33019a3cec68886b1007e480c79a401580ae0054784409588d21adc04a40ad9246197cbc340158646128400a40a7815a09b200ac323093a005204ac1d70965018e2348d60802b004c00a80a700c60e040028947200d018e0028d4701da029c00281ef00c6401c0f7809506021aec06880050981025648884b480c715bc80280fd2011005600980151a2209bc63e402188d2414a00ac021002a025403140ad8d6e09aa04ac6ab2ce202540f99056812b1aacb388cc50192489c50480d51d4e37bc7d68f491d9d018e8218273051e1aac2b6809500c612c204ac28f0956159c27485a308121e3c407880b2ae60b8a031c0c7015a1aac077401580423ccc06980151f6603242fc922700c603c42b380d5016a20ac8458d63007e02ec0828095082a4f640b6961b032a13943cd8769026d02ee05a80d50ace009405e816d020902d605a922c80c7009435590571ac6412c6f780bb020a1aec01f83bd245a4c5482c8ecf105620bc0ca81ab082a163c0b6908b104e018c8ed40f1804a456c25888d511b25e5468c40ef91b2209c46a908b004a4dd2064c0c91ea9005635580ef08de48dc27d85c7173e139426f85370a7a0d1c3c3878d06421a1c881801501e212b40b282f913e903c6ac6899c81df1aac07880ee81ef079435b86cd1af503c601280fd25b609dc8ad84691e6d03be5508f3681a73314355813101e2331a063cd6d0d6e35a205ec82f104e20ac845803f137a4c32056cccd0d6e332a010c0bd1e72008440d84ab015a031c09e8c7d004a0442063c79716ce4c82056c81b0f2e0a3c204818515e202b401285430ace590425a88d5211606143cb80c7138e034c2f58cd481a7139c2a240c7abde0da426f934d282502b60c28797231603ba010c273018e009414784ab0ada12cc46b88d5105a422c916813d0042165427480d30de204b43dd8a4f01ee02b408d898b09fa1e9c1108ed6815b293c0569075058e1924bab813881ef417c76c95c91add008614784ab0812042c01085a301ed042e89987bb0f1e0ee207bc40900420482063cc49199a003c66540bd9e7231f479980bd02ae072c06386ed0215031e05e80f7004a59042058705004a590409e80c702fa139c3c6854482af055c23786ed0b8e0d1c5cf4157817a055c07bc0fd01ed055e0ab84e702e502f605e846f0dda48dc27d85c7124e2e7c00a84e50f0e14f41a3832106de28320b2d21b0c9d02f60b281870ace43d405e80fd8de210d495840bd8956173c07e80bd105a235c5f04187804a590425a88d7105a463413b92dd02fb09dc4e3813d18aa139c9158545220619f400a867907520df20b2c025095605b497781650ace173c9ec961b09be1e1c9a6834708aa08b20b2d16f02af0094b2084b511ae) (ReplayFast.packedGroup 6 0x1b4c003406997aa12ac00782d500520c446188d1080532f54014808f00d100a604a808f001e020400282d50052119433284210d7e265c0b8942911ae23742d4888512762ef4219809e811f02740408517001e0b54014846509560f8c33284210d7e265c0b8942911ae2374395893b0942023c1b98797059a0a9c32f80c32d4623244f6859f09861d840bc408f8942003c61880a104f23422040c4ab07c6023c822808f014e12ac1f1808123ae30a406940818102023e053800f0052119433286bf132e05c4a1488d711ba236449d8827015e02548eb8c290e5610846d384d31d1e040c153808e815f029c04a91d708ca003c35f80291fee50a204ac09518f9023e827808e814f003c05382791df5020604a8080814f029c04e408189560202053c00f014300a4232866508421afc4cb81712852235c46e88851276027e395865f013e130c464409f854e5a8c1748601011d01a600284ab00d1025604e800f08ca089a047c65b11921a9c35287610b3e4a8a005c3650332154c41c931d001600245dc8274809f034402e404187f2017201bcb5b2849003e776801308ca10a4255800f006e010487184a1009e4f24047404f8026003c01b80410942438ca2a8465094a02540278e8d000a105c04f8fb32042404c6ed815507e2550cad8409fa8aa027c25383ca813f00a423286b1013e50a40bb9363099e0064989404f894a438ca2a918f03065cc4573801704ee129c027968908ca10a4210904b20ae02bc32f829f014204740dc856703f602fc3559229014d02fe54693ac815f3ecc210865f019239c2027c4a5094e2b9c13b97310306438ca2a8429023a159c79d84650d623bec25788d711aa453cb50804f1c5102562558013001e00dc02084a121c611942148095011d027e0028465084256fc32a8f1b2d6a386a04ac013001e00dc02084a121c6060c2c784150466573c10584a70a82027c2a18739012902a6a1b867a812b12ac2148483062e047c279835906ba1c6418385f70baa1bdc308408f9d1a0014241811b015e261a027c4210caa4ce47a74041806e003c009802908ca013c2528041000a128404784172926235c46e88d5105a22cc49d8905120210bc21884cf0b520254a1294b722e605643d28dc10d5238ea04ac005082e12ac1f18429194e32b465787a701ce1aecb3486ed18ae32a4af78c9107e21fac2fe94cc811f0014378808f1945010625284ab07c6119421484a11d1a010400280eb012a1214803846509560f8c0758005085202a425985f511ae09dc416825f284a1e5c3c3912524e60dbc51c8a0707060f1c7d740a98d6e1aec80e4095895610a437680e71e45010625583e3094204cc25584a50852128474680a908ca121404a8465199233042b78cc3008202fa04ac4ab07c61bc43c6858f082a0a4c407880b2266031c07d8094818f163c0bf97552aca08ca054c3e30dda039c64386ed0f1a163c20a92ef0c421d2c405817f0d0a14fc31f84f3060e1c5c16187be812b00144fa8c90811f1e3423290c90ace524c4e186da809f004c0278f38806f344401b8095001e004c04790e3007e119490380290152040c1b39341298a20942b388b3085e133ca678e22815300fc23292071b51023e01b8095001e004c047828d1d1a10a487581011b4a3bec79a90d71c3d023e5738e8c806f3444009800f012a00dc054829127aa3a340638177011e04d40ca94b9020612740ee40c788ca02f66d293411c3d00de00986dd006e3ce2054d3c9030647342c1808d22c2133c13b876f29d222e4459892f0152128c68d978d1a3102a6014815a812b003c00984650956031c63e967b00ba0f8c0668095017a02a468195b10ae2235c8ae882d04ee509412f81590f2e34da054c4652cf6017405e80292c2a584435b85a911ae23742fa9429105a241413b84cf284a37a412f879701aa0384054815912121aa467540e19a0a33e43d3838c81ab15c486940bd89560f8c2328d011ae2584435b88d70bea20b413b942504be05643cb8fae812b12ac1f1802908ca00fc19c84d104ee47fc4b68195085e10c42d48de9012a481c08495fb01aa18ac6cb80bd25f9035623284ab2c22235c2cd9774812b12ac1f180951dba41a40eb90b6812b17e404a80e0819b12ac232967b07c601742fc80eb019a03dc2fa84b304ee235c46e882d04be2414a128d1509560f8c6b284ab2cf60f8c075879700ba17e407b8d670ade1e9c0a640cd88ca017406684ab2cf60f8c01f84d123fe476c2fc84290916035479d40eb8de206d206ac33904ee17e425583e30052119421096152c221adc06a88d711aa07442c7825f0c2e4494acc8b4b0aae1a7c44c40cd88ca0174066967a81ab1194068d6112eea235a066c5f909560f8c214848b209a0ce413b85f900521194b0a96110d6e16a446b81d11bd2097c30b9599146903262889440818f003c009802908ca12ac63e967b00ba0f8c12785f9018e03dc06480cd1a0635ec2bd90b72b0a592c46b8ce7099e20b40b994b719e903362fc8465049e12ac1f1802908525854b0885f511ae09dc12f9599091628d430b85fd137e28c424e825c819312ac1f185832eea235c21b40c788ca017425583e3007e1344bdb408187c6331a027c52518f900de35884652b7e23548458029292e00fc0e88697280e47fc075834505760ae484c400f80ae)))) (q (q (ReplayFast.packedGroup 6 0x3c3479b8f050346094423b805514fa20e441e882d10ce45cc6cf803300ee03fc087831303d2386409e8938809b0134027c02d0d7e3bb2016c09d00820184016819d1e6900b601680411de248040274057965e3cf2027c041010e3bc2016c041009e013404a802d03423cca027c095009a00b402081d5000612ac191804f11e259040ac8141093a166c77d829b1c3d013e00186f10f1a013c25a811711ad013e2b8849d1e69013602d800680833a3402b8041009a020c040404d80ae010400b84ab000e0134040804f0005020625583e31e6e1adc79d404180ae01040408083802e12ac003804d000634cc77d83e30eca3cea040c003002e12ac003804d009f34cc00283e31e223c143f680230159010625583e31e76005c2558007009a015c048804f01020254016808308c650a402084cf1e663fdc0a782168107005c2558007009a001402e845501be0db482480550a0e15a48d082451bd9020604a802d002e12ac003804d0122000c79b84632c2a5844a148041179216a446b84cf027a09dc416825f0f4a02041698da48103001c0898389015d013e02b804f012a00b400b84ab000e01340488f370646118c02a9429008204f40408ff71e65020600b84ab000e013401981130105013e00b84ab000e013402b8091000658e42c1823904220204224804e8103005c056405780ae3a3202dc74d0005015e0038003002e12ac3a6804c80073ce400384ab012a306468883230006127c137402f83aa005c047400380c2000c02d84ab000e000402b80811d1a001404f8c19005e593446a80a1000e12ac60c84212cbe344a04fc005013d02868908d1a813f005c6c78d0a810331f4001808080af00bc030800300b6001402b964d11aa422c04393852ed23ba2043c1a314f9015e00380030956015a017c0611e69000e63e8003000e00c43f683228007018404a8c7d1e6e00bca1b8003000e12ac60c80a70ae20daca768d06805f3cdc00184ab000e306468a86290a123bc2001cf370176001c2558c19010e000c01780db1b160dac66a402f88c61b0c01794a1116a2364b6793ff1d92001c0188a891df5000e04384630d8602ec00384ab1832027c00180a12aa202fc05580a8817f001c02f8e8f06d6067a050c4630d86369c05080a8800702ec00384ab1832005ca8d90e30396335418d8002813f118c36180b7005e0d2ca5088b511b25b3c04f86c308c600bca5088b511b25b3c45c892f06e616c4003951b1c1a0e5c486408788c602ec0038031010e3ebc544818b1e7e36a495788b511b24ea4748408781765bd46d490e3010e3cfa05dcf370b621b0c00380312a3e005c09180bf02f602ec0578efb0226030205fc0bf000e00c4a8f91f71b4a3bec231834b1e6502fe79b8017024616c423186c3000e00c4a8f8faf23ee02fc08980af02f602ec060c24d05f2081417d82f3165a45545578379163902fe6d482011e7d02be00b800709561582054c77b05fd029e2558057000d027e76a8d930d8616c40178659050247e2043c007013e029c043800700be3cdc2318e8d1c3e0b046a140a78ef609dc79b86c308c602a449788dd018102860ae8d8a813f1124a1b90fd0402369204ac0171e11020eac882ec8103001c08c875d000d01a60bb854280c7160c9dc405780023a3200bc057002d0086970832109ca260a00bc0051e2e032c0034013971e01c45d0400fa116038a003cbd50646127c00b8665001e001c00984ab05aa1bfc3658080801f008463e800f0646018c003801305aa46ac00b4063893e01840b3846f00c63cec799962b099e437c2d48017000e004c365856907a1018e86f85a9000e004c00b86cb1a2a00fc3884061893a0c8a010c323004212840038013002e467c415908b24b23442010c49f1e75005e191801717a9006e11d8082802f3ce4255800700260b54250801707c60b34007801b23ca029a00dc2d509560f8c16685f908de2fe42e384fb0036263c27285a70e361e1c3838b9f0d161aac13b8d11054a00fc4ef954b00c2008200bc4ab07c6003c00b911d0072579c2508f37000e004c77d8f3b1a2200a613c889c804327944c285b901b21cd448789d90d2a27aa00bc4a109560f8c003801305aa0b3400b91e504b202844db8069004209ec3604017893a12ac003801305aa12841f182cd001e48dc00b859509d2046c4f180951315005e00784fb246e107c5fc8023002e171c237849d0956001c00982d509420f8c1668063248a0d343df8029015e027c374862f0c8a164c2d18a47148a292c4fb833f0365027e1a689fd013e192c3ab8452813f001c0098a510e5a0b542f6839304aa0cb41a98359013e28842b2898d05b207844ea899f07620a52057c9e90dd2164c2d189e2805317e425583e30d7e00a4663406385aa12ac1f182cd00c61aac37485930b4627044f182d70c16099a031c2d50ca616ec16e8357025e32da010c021055a018a053c259136e0a946884095812a0ab46e48cfe80d301a462340a185aa0b3428182db05ca136a04fc1d513d229841f28a6306e60cd41e08a20812b005474b408f85923f5a041c02710dd020616a91e504b22712034c03f0b5a226c663402981064112007cf09000f2f540078081007e00a42328069000e553a034c081001e119436c802900d2128c82b4081801e00a425582d50709001e16a84ab0d56) (q (ReplayFast.packedGroup 6 0x8ec5299331099e4f644e340cf892e0152066c49520010326bba8b5c818f307c1de8bbe818b37bc0498d908187125402a40c1a66247bc41986070c025b4a05fc65905064602035c06b041d02f6012919f0476477ca4440bbabee28442e584f0815f42f480740ab9402272a04cc2a50346141c04c9265107101de03684990155019624c8064807700ecadc406580ee019202cc30306120f4c02c40ada72620e498e4023892a11fc01140ab892a516400b802c80b7516437987592a0a58fc02d40a98302514a053c2ad0caa1acc4b486772aae0baca0788a70f5902962fc805d08aa56aa04fc6ef2f010276bc08f868113108c4b9407b892a1be4044847f2b2a40d4699825100f6007427784bf0c32080c0fc81c501e6493c09a8683099a564c10c85c4812b54146aa408f8df2027c9428b9f083e0a3c945408b892a11ec50880350e12355403d951d0df2094439a835a80fb108c286814f1b5647bc415908b11321a748ed40778df200cca8e825108fe1254029809d00f101ae07f8195004a4f12009c1952bf60c6a007d4df106620ac49d800f092e004a034c58d097d0196128847f0df2125403c84bf013a16340ed40218b1a1bcc5fd4001892a000200ac03508f657aa003c49907c5000e0038c7d00060084035817700aa07540478bd500aa019477692591076209c156817703aa1a3c08d8da5002a0d9c03b80691e12116c54240779dda075403b8efa80cb0194045406b80420154001806b00da41c49ea82771c3e2f547768f090b4a0ab441c883f229e215c43b888510063bec8eb8f390caa01f435982372c2e085433b85130a2a1dfcb64406b80aa387c6d28bd50332169408180a5108604fc41c883d11a2133c035885710ce3cd4062812903ce035c1ba96f88043000c0ea868f00aa125423f91a72a36008c24b813d039a072c04a82ad004102568718db91efe3dac0ec8e30811f4f5406e92cb238615fc2a183a718b901de1f6815514de29b416883d306550136166804c80d305dc23c962b09be00e43fc85c120e245f490a878906d201a409b857f13620c7c07a406588f21be403284be809b0dcc0ea8199134207244ee4021859a2682001c0031a21002e5ea8f09112e3bb2001c0030016015424a8f371e123bb471e8f168017002c01084951e6e3bb45ea8f1708c225aa010c2590d1e0254166808f136d002e005807700a9002e79b8e8500aa469ca8d919d092e06340058eed01423ce2005cee91c363be478d81491b41000e0058d1128b20a449ea92ab014e4aaca2c81d505224f5408d848b009a000cb4e898680173444005805500da0084053c08b17aa3c2479b84670179022ea2a806d05e9008602a806d007212549b18bd51e6e3c5c23080bc801700c45449363011609dc77d800b092a00847848f371e2e143c79c402180622a2477d90e301164d8c8d3847b142257dc01080650a7a033c25f836f05fa0e2a005c0610cbe002a051c58b12ed028615690b52686402a04fc47910a1002e0a1800a813b47a41ae84bc800f001c799408988fe4d4a003c0071d190196b15853921e1008e37c806d0062094466c951c802f11e43ff4007802e001c22a8c7d23ee060c02a858d21d6125c04490f315ce12fc00c85412f4a1bd4375873922ca047409c83ab0139001e00b868f000e31f40c180550b1a43ac0448495092e43cc573801900461bac9e492ef18520e8c2a097a50e721a0c5d684f30e32019404ec20b013a083a032c4190bee42ec32640239a222b9c13b81830112008c2c6809f055a2f5401f92591076209c03280ff040e083c0ca83e72aba1acc79c409f892e3bb487990eb0b1a060ca2a8101023a060c20a823304160276ae781d321d9000e001821e812b000c151408f800630e2040c00308d501860018e1c80ab000c792404d80063c1a020c0031e5100be0018da2804f000c7974007a3ee001c623849523ee328c23f858d097e1bac37c86ab092e40d48fb8c8d198a330466482ad0caa483c49a8937127a2cf4460884128961554a4c40179e663a34013868f0b1a31f487591f7030643cc00b8259005e115425f84950a82150c02a80a306621ce437e84f30fea1c642f7854a805f3cdc8fb801704b22b9c13b918f004600bc35c804112be125487991f700aa121ca4a89be808347dc573827721e62f3c44e8d3c805f005c87990eb092a01547af80410099005e87990eb2792125400b40278006408c0018ebb004e43ac0174027800600bc81380031a1e000c8fb80810306009cb4e80831f9a3dcc03095fc804f000c8fb80810546023c04a886f004e368a04ac0031b6e009c61c851a811f000c8fb8bd28107000c5e9408185aa000c04093c91dd5020679b800315ce09dc8c7802323ee43cc7e690292d3a5f1a03bd1a7142211ec29c8b5680ab43cc02a406184ee227202dc6f30eb20a443448737185235543ce4055a3ee2b9c0c1858d090e138425f404f80063dca026cf6b0852005c75a404188b2463c573802304ee5f1c7794017a3ee121c00b402f800632c2016c47b0595005e0c190f30b1a51546aa811c800f000c65891f71d75000e0b380031a2100163b28efa8007027404a802d0842018400180411e6a0f247994003809e00b402680050d6e000c79b8765080a2e1c77d400580c20104017804d00c200b435b8041000a07540488017000e) (ReplayFast.packedGroup 6 0x4c3c7ca406381a2001200fc4552cf6001c00f8f850b7a415a00fc05f08aa59ec00f82ad01721154b3d847301923daa02fc4552cf64b140039045003e0ab47be40218b1a0294010400f801e015e24c8f3a806f2df47c2400f801e11b423c80051e6e4a7c41d88c1192a3c5a00fc02b23b62ae441c882d11660434a12400f88aa024400785f9003e0174784401f801e17e40028f09258a30bc7be858d01be00da007c005001e007c7ec801b1ebd007e3978c2f1f01003e002803f00be024424b8095001e1cbc02e400f9fb23f5c7ef82b70cbe1ad4bd54005800a01545ea800f08f63c22007c0dd001e01545ea8007000a02dc24b809f00c6125425f85670b1a007c037807321b2015c03895f71422172ca9684cf00f61dbc32f8f35067a4024044904680f701545ea8063097e1634002800f000e037424b801f00e63cda038cfd900e254b412e8ac880e74bdc03d8f5e80af018c007805517aa1a1434480b7000a001c24b809f097e163406e801f00de125486c952d00e2284401a80bb0992015c101807911160d4c1cd40719fae3f7c7e196351fb101be3db91250e2e1c3c38a868501763d7c03d85d2803f027c24b80070cca0754156801f0a56564ca1091250f7227744f689eb07ee276a00fc495013e125c003801f25ee3f5c7dd8fde803f0ab425f809121b201bc7ef90552bee1ae4a96801e80df1af42b289e9226a40b2031c05517aa003c04f849701ba001c00286f30dd643640238f5f1fae3f7c7ec82ad0f4e018c0378a3914d2185452b406f8a56564c89289dd13da1f644f54063813e1bac86c86f3092e001c33e806313da27bc4f587d90a562772031c00701220b32023c09f0dd643643798497000e032cafb8a112a5a19f4ad48047016a3dac7c38f810f4e177431a8a5f14b61f642958a1e808f57dca9682ad1e7a31a44f38a5b14ba564c3e18a5e803f15e4530860914b100563798bf6801f015400a8007001e007c0028c251fba11ec24b8a11092a020482684cf2b52401c0558f85208a0a240b08507145653442a783de802b0124007c005001e308c7ed847b092a02748028f83015642d442e9042801f007c0028015180601c45f2800f08f208c40748c20801f003c04140158caa00ac00a80470156018cafb84950b52250c05a8f7d1ed656f40b0807280c701c47af404788fe11d423d80b91f8602847af4015802a11fc23a847b008d005632a8d55002a3f7c357828316b23f5424a8065008f3f0c0748fd8803f001422a806f008e3554040809d0caa00547ef86af003e0a0c5ac8fd500ca187200fc09d0102355400a8fdf11463bec20486af0caa0a0c15b921116b219d44e38fd51252018c499920f1fad005632a868f016e022c50895f70e7a16a42c680690d5600541ff8329016e0c7c05881850616082c4e383db003e45a2058cec51df502760408fdb0d1e12548028497209602dc15b809d138e5584738409d806a57ac045858d02da581a040c049000e3f74afb80350b5257ac040858d00d21aac908813d2c0e271a040c007092a401c24b904d005641140b085070161011e0378455000a00ac05580470092001c8228f8529be125c41582ef2099012624c9056808f001422a806f0156011c8218f83092a0f64802404788aa011c35586b30d5e0272023c0050056011c7be80b502c2125428380b11ed5011e15694df05122724419882b0092011c025888521160204aab82eb26d6207446340b5892e3dfa055c02b0002163424b84bf09321aac07180ab1efe4004543904a8157125c24c858d097e1aac07180010156401432f8f83216a20fc49d82ad241e1a9482c85dd206a02e2055c0010056195405589c7016a0ab414489c92576012c72a40b59ed638c4211929a81571aac2c6802b02da586c3b791831ebe57dc2d48673126220d405a80ab1df5038e2c6802b1f0a415c8268fdd29be0a24afb883325f216a44978e73045619ea037c45501c601bc007c02b016e0244611800f17ca308c32a858d1aaa01a4ad584970d5612546138c21183e30443d388a30bba3bec3518185126a5e948a7974681c71154041806f184601c45f24083983a35540378c230caa309c357828316b101be0038c24800b00140378093184601bc00280830de6125c60f80e308aa12fc034856701ce3072071c00500de020c24b8c1f0852024402e85f9012a008461383fb18390386b108459020d01be037800517c9037e4e3815f038501be61780dc800b0374002806e817341440388f8080df30bc776400581ba015405c825101be115423a806f10020014b3d849720ca001c79995e101c209dc2c88415125a0834a0a40e1800e5784957827711621fcc45e953d01c1037e05c8251000e355486c80df0de6125c24a84bf00d209742b380e320924104073c50702c2104480c40e38852001c29684dd2c7e1edc070845923a254f2070c429016e13bc8048fff20021ad426b8b4c81bf024c79c40b98126015405c8f3900f2355421480070de6125c25f806900f6080c86a830709da3cda05cc05508aa4194b3d80050172345c77d40b984fe5e7a002d67b20ca02dc05c800481bb001c79d406780ce3cca06dcf35215a387a033cf351d1a019c5ea40d98cca0e54123904681af3a747be88ff1efd02c621180b081a7210406940d580964c1a069c421249901ae035820a81a3))) (q (ReplayFast.packedGroup 6 0x121c0918b38800b11640029620804b00740038011004a009c87580c3200e374c7e186550d5a16c422290e50ef609dc0158fa0805f09dc77d802b83020232013c02700a9009600e8055004e004401c805524461d1c24a8e5500863e8200ec0dd004a3ce4015802f003a177435c91c908b23c22017c02b0096004402a8eab01c211646c8896b004100ae2ee84431d1a015400892ab00721a3c2fc8517012243ac3a3833321b60b3413b8eed0d720ab444e8b050dde19fc34095f7160e2fcc3bb8c26804f125475a4025950a0152010d0eb00da3a7200ec5f90022015428b805b1dd900562ee85070caa1ab43bd913b167a23d445f89350a6207dc2264011800231f2006c5070842195400a40098012003400880098a1a195405687530012217c28e4015a6923c02008c01124f1004e152909110762304025827907da0b9ca42861f0555003e22c8a43000b188c45f400180aa000424b80128003037402a801d0002001400e8f0880030074784800108f6125c6aa8f351e7a003c23d91a1007a00041d2848f233a387c15b81a9013614442b580251ffd001650884cf000a125c746801511fe3cd200ec0051b4a00040108251012217e402e845500aa1be400e80790d1e00cc087893f00b100860618f1700960adc848883b1182588479b40018002001c0108027185e013a012c2b707e61d6a010ceed004200040038adb092a401a010cc2f0003000406e401f800e3f7200cc0071da10006000837f1efe125c0274001800a152402a80191ebe36e423d95f7142246742d484cf1efa035c2838001022646847b595a901f201e40298229000e3e1400f8f8325ee011c04f8f812baa3e1a00fc0071f0a00146dc913b1252064c0158f871df616442018126803301541bf8056802f001c6f840159b4a3c248ce8f3280272f5400993b701b9004eac580dd0026003c3478091002a3c2401d92370951005600a80131e11005606e80551e6a009401f868f000a005422a846d1e6e31a478b8c95250e035446281a310522104072401581ba003c8ba8017002a019a00bc025007e036c7994015a2ea015424a9251032a47fc41c8f331e2e141c8e740139e6a004c06e8f330cbe034c94f401381ba004c020837f1efe00544f980cc802b004c06e837f1efe01040028deb0852024401086f31d9659c47d781592b1e0654afd81cc802703741bf8017032a06a40d18019002657ec0308e310126005200cc429000a02440178db91b220084062401781ba005c77d80550cc209dc8ff883900321e5cab3825f0de61bacabf4019803227cc4a384952009005e3b280dc802b10a40488e71004238c2007cda5000b015424a800f000a3a32007c055000a02dc00a800f003e1a3c0678037009200f40258231200230440d195f7006a005c11a807522e2400c87c89a5135618244d74049877a033c79a4037807e00dc7a98096806f0adc00f402b8caa0a2c857401f82a601540158497093241345709006801f003c00f805500960ef424b8fd6803f003c7e14019928e3e0a00aceed1e2e054c956400f801e00547b58015001e45cc415908b000e012c1de80cf26ba3e4200ac01922e620ac45e800700aa00dc025835f077a007cb108014803f012c00f4037a2e620ac845800700aa401c24b80872001007e02a849700aa001406380652091006600c91731056422c9ae801f00aa125c78d401f803245cc415908b010d00668b98831218220ac84580070dc6068cb5380ae802b125c826400f854a45cc415908b2122001c6179006800b0154002894701b9001600c8f33092e0014a16882b2116003c24c8114801f0014a16882b2116476c14f85071062430400780371aaa1264024801f002a1bcc77d84bf0912159c2d74037800e4a7c01b4049800a50b4415908b23b60a7c41890c1117a006400780b71aaa126400f80151df61254244808f20b6415464a9008803f4a7c82b401b8a1a39b200cc01b1c3e001424c8019032a47fc41c882d0b1a007c14d887f1df5007e00f8f388033007c24b801b001e387c2c680b72c3605b49ec9759289a1ce48998769003202cc8b384f3087a01249a6904a80931da4228815f00920a6c1d3958b156901269a68fb2803f163400f961b0ede003c01580690d5602fa00fc007092e006c0078005007e00ac4e3806f00fe27244158e31117a01a437c84951cde325472a401b8056051c03f882b000a422c94f8056801f006c00f8479001e4144003894720a5007e00f800f000e3f6c4a38fdc8037001425c805f08aa006c05e800f0091017e00f800500c601ac003802b1efa3e140b0805e80d7003c22a8005005601c424c806b00e611b477d807b00fa28747ff407d873e2874802407ba08a415c803877b285a0a2c0604073803e003c0158fdd1fb63f541cf8efa80d7007c784846d081212640388455000a00ac24b806b02d601bc0398815207e01f48004073943a3952037c06f209901c622a8005027a057c0398efa80c717e40028063027a271c0af80711df61154039c40900d501c69ec961b1eb2001c18580a313960b3c7c395c106e1018e031849908aa0014015807f105a125c904904d02da01be40a8e7280c7003c22a800500c611b450e89472009018e00f800f128e3f6a02fc07f105622f464a8f5f08da3daa00fc00f08aa0014003967b00be163400f80630e5e) (q (ReplayFast.packedGroup 5 0x248d386930321002600580050012003c28b80110016049400281d5001a0154036880d1bde0aa44218c22801f145c008800b024a00140ea800d00aa01b4347809100a206b498082910de62d9c3438689075a0c14184844f044a096c32084970b2e12fa006c005001605140088009001a003c7c18be5007e16942ef88391b72215c8eb8bf51df5003e002800f07da002c15681250d1e0244026400f80220014005850d03324dac41c8857228a003c5bd8efa801f002c00280091e710036002800b03323bb49b5883910ee0044a9182770a1a051442b919a8017002c776800d000a075400880550a2e01b4a2c92ab023613bc6d28bd51e12040c7fb8988801b002c79c868f000a075400880550a2e3bb4006849500ee008c78b8f09001e3cda006c055002201b46d2800517aa13fc009400b80220154005800d1c3e3c2401c80152152399c79b80291df5005600280551e720264009c4971e6900360068bd505aa0044a9191a7052e05d470f400d8016001402a801117aa00c4af384951e2e49540098efa80171a3c156842901220b5416680110a2e387caa884ef1fee2782002ce8d01ba001479c801100aa43ac24a8c29092e002c70f82b7001a3e846e18faf02965582006c2b702a2369479a95611e2d002e0088c290d1e02440b49301059a004487582b71df636940b18994800b03740088e8d0016005400b80052de21d1a002ce8d0016003400a8017000a004402a851717e63ec4a918495206a09dc7d080d90e3d005e15682d50caa001c0489259107223241668978802b0034005801100aa3a342868507002a496441c883f229e221449d802f014d00360058e8d1d2624a48459259001900560158a15008a307a006c05500222a145ea913b142a143470f400b8caa004402a8e8d21d6001400a8efb0ef63cdc6d2849502c63c5c24b84231e6a141c00697b31e12133c005401581523bb2005c4792c55001602a801d004a002c0028507092e3b2a002c01d004a002c02586650032001475585dd0d5a108c2fc801100aa145c1309239177e0ab4010802c8017012c0088055002e007c0058461092e006c6018fd7234e04f40c080151f31006e0088055002e007c0058455092e195401c90db087a488c13b85a92b4624a489d95bd0035007e0088007003e00e437392230109002e0138011009648c445f914f00661dec77d80a90dce002a019c6ad0caa17e4bd1867704ee436c30e40278022015402591a7142a060401388cb0a1a141c015c4971cd9009e0038084802f0044875804b0886001c22c8005002e009c8d38a150302198a013c665002243ac00b84d70a2e10a427785b10bf2) (ReplayFast.packedGroup 1 0xaa126c688800500020244799800301b900160038f3b000a075400880550a2e002c092800d00da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36556 : (runProg 6 (evenMask 217) (s36556,get4 s36556 0) p36556).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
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
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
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
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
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
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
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
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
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
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h18 h21 h38 h44 h72 h82 h85 h102 h103 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6373 u18 18) u44 44) u82 82) u108 108)
  have u89 := (R (R (R (R Z6374 u18 18) u44 44) u82 82) u108 108)
  have u59 := (R (R (R (R Z6375 u18 18) u44 44) u82 82) u108 108)
  have u123 := (R (R (R (R Z6376 u18 18) u44 44) u82 82) u108 108)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s36556 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3309,(R (R Z7777 u44 44) u108 108),(R u1 Z3 1)⟩,⟨Z819,(R (R Z4836 u8 8) u72 72),Z819,Z819⟩,⟨Z1641,Z6840,Z1641,Z1641⟩,⟨Z2651,Z7290,Z2651,Z2651⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3545,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1104 21),Z5078,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R Z1865 u108 108),(R (R Z6954 u18 18) u82 82),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2794,Z7393,Z2794,Z2794⟩⟩,⟨⟨Z570,Z3750,Z570,Z570⟩,⟨Z1249,Z5538,Z1249,Z1249⟩,⟨(R (R Z2220 u108 108) u123 123),Z7077,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,⟨Z2909,(R (R Z7519 u18 18) u82 82),Z2909,Z2909⟩⟩,⟨⟨Z711,Z4671,Z711,Z711⟩,⟨Z1507,Z6731,Z1507,Z1507⟩,⟨Z2464,Z7179,Z2464,Z2464⟩,⟨Z3183,(R (R Z7669 u44 44) u108 108),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3341,Z7795,(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u27 Z954 27),(R (R Z4855 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6865 u44 44) u108 108),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2667,(R (R Z7314 u18 18) u82 82),Z2667,Z2667⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3602,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u21 Z1149 21),Z5150,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u103 (R u101 Z1997 101) 103),Z7001,(R u103 (R u101 Z1997 101) 103),(R u103 (R u101 Z1997 101) 103)⟩,⟨Z2824,Z7435,Z2824,Z2824⟩⟩,⟨⟨(R Z616 u108 108),Z3792,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R (R Z1358 u82 82) u89 89),Z5710,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨Z2336,Z7110,Z2336,Z2336⟩,⟨(R u57 Z2948 57),(R (R Z7537 u18 18) u82 82),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z732,(R (R Z4770 u8 8) u72 72),Z732,Z732⟩,⟨Z1530,Z6759,Z1530,Z1530⟩,⟨(R u121 Z2516 121),(R (R Z7206 u18 18) u82 82),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3209,(R (R Z7698 u44 44) u108 108),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3390,(R (R Z7819 u44 44) u108 108),(R u1 Z90 1)⟩,⟨(R Z1013 u18 18),(R (R Z4879 u8 8) u72 72),(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R (R Z1763 u97 97) u102 102),(R (R Z6887 u18 18) u82 82),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨Z2689,Z7348,Z2689,Z2689⟩⟩,⟨⟨Z472,Z3645,Z472,Z472⟩,⟨Z1181,Z5323,Z1181,Z1181⟩,⟨(R u57 Z2067 57),(R (R Z7017 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2870,Z7464,Z2870,Z2870⟩⟩,⟨⟨Z673,Z3828,Z673,Z673⟩,⟨(R u27 Z1399 27),Z5779,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R Z2377 u102 102) u109 109),Z7132,(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,⟨(R u121 Z2982 121),(R (R Z7553 u18 18) u82 82),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z760,(R (R Z4792 u8 8) u72 72),Z760,Z760⟩,⟨(R u27 Z1558 27),Z6787,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2570,Z7239,Z2570,Z2570⟩,⟨Z3264,Z7733,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z161,Z3463,Z7838,Z161⟩,⟨(R u21 Z1044 21),(R (R Z4898 u8 8) u72 72),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1828,Z6928,Z1828,Z1828⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7371,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z508,Z3707,Z508,Z508⟩,⟨Z1210,Z5414,Z1210,Z1210⟩,⟨Z2150,(R (R Z7046 u44 44) u108 108),Z2150,Z2150⟩,⟨Z2890,Z7483,Z2890,Z2890⟩⟩,⟨⟨Z689,Z3864,Z689,Z689⟩,⟨Z1447,Z5863,Z1447,Z1447⟩,⟨(R u103 Z2417 103),(R (R Z7154 u44 44) u108 108),(R u103 Z2417 103),(R u103 Z2417 103)⟩,⟨(R u57 Z3117 57),Z7646,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z789,(R (R Z4817 u8 8) u72 72),Z789,Z789⟩,⟨(R u91 Z1597 91),(R (R Z6805 u18 18) u82 82),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2613,Z7266,Z2613,Z2613⟩,⟨Z3282,Z7754,Z3282,Z3282⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3313,(R (R Z7781 u44 44) u108 108),(R u1 Z9 1)⟩,⟨Z826,(R (R Z4843 u8 8) u72 72),Z826,Z826⟩,⟨Z1646,Z6844,Z1646,Z1646⟩,⟨Z2655,Z7298,Z2655,Z2655⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3563,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1111,Z5091,Z1111,Z1111⟩,⟨(R Z1869 u108 108),Z6973,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2803 u102 102) u117 117),(R (R Z7402 u18 18) u82 82),(R (R Z2803 u102 102) u117 117),(R (R Z2803 u102 102) u117 117)⟩⟩,⟨⟨(R Z588 u44 44),Z3762,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1253 u72 72),Z5583,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u37 Z2281 37),(R (R Z7084 u18 18) u82 82),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z2917 57),(R (R (R (R Z7524 u18 18) u44 44) u82 82) u108 108),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z715,(R (R Z4742 u8 8) u72 72),Z715,Z715⟩,⟨Z1512,Z6738,Z1512,Z1512⟩,⟨Z2471,Z7183,Z2471,Z2471⟩,⟨Z3194,Z7673,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3359,(R (R Z7800 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R u91 Z971 91),(R (R Z4859 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1712,Z6870,Z1712,Z1712⟩,⟨Z2676,(R (R Z7319 u18 18) u82 82),Z2676,Z2676⟩⟩,⟨⟨(R u1 Z424 1),Z3615,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1154,Z5174,Z1154,Z1154⟩,⟨(R u103 Z2009 103),Z7005,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z2854 u117 117),Z7442,(R Z2854 u117 117),(R Z2854 u117 117)⟩⟩,⟨⟨(R Z639 u5 5),Z3810,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1379 91),Z5736,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2345,Z7116,Z2345,Z2345⟩,⟨(R u57 Z2952 57),(R (R Z7541 u18 18) u82 82),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z739,(R (R Z4778 u8 8) u72 72),Z739,Z739⟩,⟨Z1539,Z6768,Z1539,Z1539⟩,⟨Z2541,(R (R Z7210 u18 18) u82 82),Z2541,Z2541⟩,⟨(R Z3232 u59 59),Z7703,(R Z3232 u59 59),(R Z3232 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3417,(R (R Z7823 u44 44) u108 108),(R u1 Z100 1)⟩,⟨Z1022,(R (R Z4885 u8 8) u72 72),Z1022,Z1022⟩,⟨(R Z1787 u39 39),Z6895,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2693,(R (R Z7355 u44 44) u108 108),Z2693,Z2693⟩⟩,⟨⟨Z484,Z3661,Z484,Z484⟩,⟨(R Z1195 u85 85),Z5376,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u121 Z2100 121),(R (R Z7021 u44 44) u108 108),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2874,(R (R Z7468 u44 44) u108 108),Z2874,Z2874⟩⟩,⟨⟨Z677,Z3835,Z677,Z677⟩,⟨(R u27 Z1404 27),Z5785,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2382,Z7139,Z2382,Z2382⟩,⟨(R (R Z3076 u44 44) u59 59),(R (R Z7557 u18 18) u82 82),(R (R Z3076 u44 44) u59 59),(R (R Z3076 u44 44) u59 59)⟩⟩,⟨⟨Z771,(R (R Z4797 u8 8) u72 72),Z771,Z771⟩,⟨(R u27 Z1566 27),Z6792,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2581,(R (R Z7250 u44 44) u108 108),Z2581,Z2581⟩,⟨Z3268,Z7737,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3475,Z7848,(R Z166 u8 8)⟩,⟨(R u21 Z1051 21),(R (R Z4902 u8 8) u72 72),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z1837,Z6938,Z1837,Z1837⟩,⟨Z2755,Z7375,Z2755,Z2755⟩⟩,⟨⟨Z512,Z3716,Z512,Z512⟩,⟨(R Z1224 u8 8),Z5439,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2162,(R (R Z7054 u18 18) u82 82),Z2162,Z2162⟩,⟨Z2896,(R (R Z7503 u18 18) u82 82),Z2896,Z2896⟩⟩,⟨⟨Z699,Z3875,Z699,Z699⟩,⟨Z1483,Z5871,Z1483,Z1483⟩,⟨Z2437,Z7159,Z2437,Z2437⟩,⟨(R u121 Z3138 121),Z7652,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4822 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1609,Z6824,Z1609,Z1609⟩,⟨Z2623,(R (R Z7272 u44 44) u108 108),Z2623,Z2623⟩,⟨Z3288,Z7760,Z3288,Z3288⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3317,Z7787,(R u1 Z16 1)⟩,⟨Z830,(R (R Z4847 u8 8) u72 72),Z830,Z830⟩,⟨Z1650,(R (R Z6849 u44 44) u108 108),Z1650,Z1650⟩,⟨Z2659,Z7302,Z2659,Z2659⟩⟩,⟨⟨Z300,Z3569,Z300,Z300⟩,⟨Z1137,Z5123,Z1137,Z1137⟩,⟨(R u37 Z1885 37),Z6983,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2807,(R (R Z7406 u18 18) u82 82),Z2807,Z2807⟩⟩,⟨⟨Z596,Z3778,Z596,Z596⟩,⟨(R (R Z1329 u18 18) u25 25),Z5604,(R (R Z1329 u18 18) u25 25),(R (R Z1329 u18 18) u25 25)⟩,⟨(R u37 Z2291 37),(R (R (R (R Z7088 u18 18) u44 44) u82 82) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2932 121),(R (R Z7529 u18 18) u82 82),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z720,(R (R Z4750 u8 8) u72 72),Z720,Z720⟩,⟨Z1516,Z6745,Z1516,Z1516⟩,⟨Z2481,(R (R Z7195 u44 44) u108 108),Z2481,Z2481⟩,⟨Z3200,Z7680,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3376,Z7806,(R u65 Z62 65)⟩,⟨(R u91 Z980 91),(R (R Z4863 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1735 u38 38),Z6874,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2681,(R (R Z7336 u44 44) u108 108),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z443 65),Z3632,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u21 Z1161 21),Z5189,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R (R (R Z2033 u8 8) u38 38) u39 39),(R (R Z7009 u44 44) u108 108),(R (R (R Z2033 u8 8) u38 38) u39 39),(R (R (R Z2033 u8 8) u38 38) u39 39)⟩,⟨Z2862,Z7451,Z2862,Z2862⟩⟩,⟨⟨Z645,Z3817,Z645,Z645⟩,⟨(R u91 Z1388 91),Z5748,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2353 u38 38),Z7122,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z2974 121),(R (R Z7545 u18 18) u82 82),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z751,(R (R Z4782 u8 8) u72 72),Z751,Z751⟩,⟨Z1546,Z6773,Z1546,Z1546⟩,⟨Z2553,(R (R Z7214 u18 18) u82 82),Z2553,Z2553⟩,⟨Z3240,(R (R Z7714 u44 44) u108 108),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3437,(R (R Z7827 u44 44) u108 108),(R u65 Z116 65)⟩,⟨Z1034,(R (R Z4890 u8 8) u72 72),Z1034,Z1034⟩,⟨Z1811,Z6912,Z1811,Z1811⟩,⟨Z2698,Z7361,Z2698,Z2698⟩⟩,⟨⟨Z496,Z3668,Z496,Z496⟩,⟨Z1199,Z5399,Z1199,Z1199⟩,⟨Z2122,Z7030,Z2122,Z2122⟩,⟨Z2878,(R (R Z7472 u44 44) u108 108),Z2878,Z2878⟩⟩,⟨⟨Z681,Z3841,Z681,Z681⟩,⟨(R u91 Z1424 91),Z5848,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2392,(R (R Z7145 u44 44) u108 108),Z2392,Z2392⟩,⟨(R Z3100 u123 123),(R (R Z7561 u18 18) u82 82),(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩,⟨⟨Z775,(R (R Z4806 u8 8) u72 72),Z775,Z775⟩,⟨(R u91 Z1580 91),(R (R Z6797 u18 18) u82 82),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2590 u82 82),Z7257,(R Z2590 u82 82),(R Z2590 u82 82)⟩,⟨Z3272,Z7743,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3512,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4911,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1848,Z6944,Z1848,Z1848⟩,⟨Z2766,(R (R Z7380 u44 44) u108 108),Z2766,Z2766⟩⟩,⟨⟨(R u91 Z544 91),Z3722,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1229,Z5452,Z1229,Z1229⟩,⟨(R Z2166 u108 108),(R (R Z7061 u44 44) u108 108),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2900,(R (R Z7507 u18 18) u82 82),Z2900,Z2900⟩⟩,⟨⟨Z703,Z3883,Z703,Z703⟩,⟨(R (R Z1499 u85 85) u89 89),Z6720,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2444,Z7165,Z2444,Z2444⟩,⟨Z3166,Z7658,Z3166,Z3166⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4826 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1622,Z6830,Z1622,Z1622⟩,⟨(R Z2642 u123 123),(R (R Z7276 u44 44) u108 108),(R Z2642 u123 123),(R Z2642 u123 123)⟩,⟨Z3294,Z7767,Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3326,Z7791,(R u65 Z21 65)⟩,⟨Z936,(R (R Z4851 u8 8) u72 72),Z936,Z936⟩,⟨Z1654,Z6858,Z1654,Z1654⟩,⟨Z2663,(R (R Z7310 u18 18) u82 82),Z2663,Z2663⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3577,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R (R Z1144 u82 82) u85 85),Z5141,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u103 (R u101 Z1987 101) 103),Z6993,(R u103 (R u101 Z1987 101) 103),(R u103 (R u101 Z1987 101) 103)⟩,⟨Z2813,(R (R Z7410 u18 18) u82 82),Z2813,Z2813⟩⟩,⟨⟨Z608,Z3786,Z608,Z608⟩,⟨(R (R Z1354 u82 82) u89 89),Z5659,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨Z2330,(R (R Z7092 u18 18) u82 82),Z2330,Z2330⟩,⟨(R u121 Z2942 121),(R (R Z7533 u18 18) u82 82),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z726,(R (R Z4758 u8 8) u72 72),Z726,Z726⟩,⟨Z1521,Z6752,Z1521,Z1521⟩,⟨Z2485,Z7201,Z2485,Z2485⟩,⟨Z3205,(R (R Z7690 u44 44) u108 108),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3384,Z7811,(R u65 Z68 65)⟩,⟨Z1006,(R (R Z4867 u8 8) u72 72),Z1006,Z1006⟩,⟨(R (R Z1759 u97 97) u102 102),Z6878,(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨Z2685,Z7343,Z2685,Z2685⟩⟩,⟨⟨Z460,Z3639,Z460,Z460⟩,⟨Z1167,Z5221,Z1167,Z1167⟩,⟨(R u103 Z2042 103),Z7013,(R u103 Z2042 103),(R u103 Z2042 103)⟩,⟨Z2866,Z7456,Z2866,Z2866⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z3823,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u27 Z1395 27),Z5755,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2368,Z7128,Z2368,Z2368⟩,⟨(R u121 Z2978 121),(R (R (R (R Z7549 u18 18) u44 44) u82 82) u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z755,(R (R Z4786 u8 8) u72 72),Z755,Z755⟩,⟨Z1550,(R (R Z6779 u18 18) u82 82),Z1550,Z1550⟩,⟨(R Z2564 u18 18),(R (R Z7231 u44 44) u108 108),(R Z2564 u18 18),(R Z2564 u18 18)⟩,⟨(R Z3259 u123 123),Z7721,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3445,(R (R Z7831 u44 44) u108 108),(R u65 Z129 65)⟩,⟨(R Z1038 u82 82),(R (R Z4894 u8 8) u72 72),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1821,Z6924,Z1821,Z1821⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7365,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z501,Z3691,Z501,Z501⟩,⟨Z1203,Z5405,Z1203,Z1203⟩,⟨Z2136,Z7042,Z2136,Z2136⟩,⟨Z2884,Z7478,Z2884,Z2884⟩⟩,⟨⟨Z685,Z3860,Z685,Z685⟩,⟨(R u91 Z1428 91),Z5852,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2401,Z7150,Z2401,Z2401⟩,⟨Z3105,(R (R Z7636 u44 44) u108 108),Z3105,Z3105⟩⟩,⟨⟨Z780,(R (R Z4813 u8 8) u72 72),Z780,Z780⟩,⟨(R u91 Z1590 91),(R (R Z6801 u18 18) u82 82),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2594,Z7261,Z2594,Z2594⟩,⟨Z3277,(R (R Z7750 u44 44) u108 108),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3524,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u21 Z1097 21),Z5017,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1856,(R (R Z6950 u18 18) u82 82),Z1856,Z1856⟩,⟨(R Z2778 u38 38),Z7386,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u91 Z555 91),Z3745,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1238,Z5481,Z1238,Z1238⟩,⟨(R (R Z2193 u44 44) u59 59),Z7071,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨Z2904,(R (R Z7513 u18 18) u82 82),Z2904,Z2904⟩⟩,⟨⟨Z707,(R (R Z3995 u8 8) u72 72),Z707,Z707⟩,⟨Z1503,Z6726,Z1503,Z1503⟩,⟨Z2451,Z7170,Z2451,Z2451⟩,⟨Z3175,Z7663,Z3175,Z3175⟩⟩,⟨⟨Z810,(R (R Z4832 u8 8) u72 72),Z810,Z810⟩,⟨Z1631,Z6835,Z1631,Z1631⟩,⟨Z2647,Z7284,Z2647,Z2647⟩,⟨Z3303,Z7772,Z3303,Z3303⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3310,(R (R Z7778 u44 44) u108 108),(R u1 Z5 1)⟩,⟨Z822,(R (R Z4837 u8 8) u72 72),Z822,Z822⟩,⟨Z1642,(R (R Z6841 u44 44) u108 108),Z1642,Z1642⟩,⟨Z2652,Z7292,Z2652,Z2652⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3546,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1105 21),Z5084,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z1866 u108 108),(R (R Z6956 u18 18) u82 82),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2797,Z7395,Z2797,Z2797⟩⟩,⟨⟨Z576,Z3752,Z576,Z576⟩,⟨(R Z1250 u72 72),Z5555,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R (R Z2221 u108 108) u123 123),Z7080,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,⟨Z2910,(R (R Z7520 u18 18) u82 82),Z2910,Z2910⟩⟩,⟨⟨Z712,(R (R Z4733 u8 8) u72 72),Z712,Z712⟩,⟨Z1508,Z6732,Z1508,Z1508⟩,⟨Z2465,Z7180,Z2465,Z2465⟩,⟨Z3186,(R (R Z7670 u44 44) u108 108),Z3186,Z3186⟩⟩⟩,⟨⟨⟨Z35,Z3351,(R (R Z7797 u44 44) u108 108),Z35⟩,⟨(R u91 Z964 91),(R (R Z4856 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6866 u44 44) u108 108),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2670,(R (R Z7315 u18 18) u82 82),Z2670,Z2670⟩⟩,⟨⟨Z406,Z3603,Z406,Z406⟩,⟨(R u21 Z1150 21),Z5153,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u103 (R u101 Z1998 101) 103),(R (R Z7002 u44 44) u108 108),(R u103 (R u101 Z1998 101) 103),(R u103 (R u101 Z1998 101) 103)⟩,⟨(R Z2827 u39 39),(R (R Z7437 u44 44) u108 108),(R Z2827 u39 39),(R Z2827 u39 39)⟩⟩,⟨⟨(R Z617 u108 108),Z3793,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u27 Z1365 27),Z5713,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2339,(R (R Z7111 u44 44) u108 108),Z2339,Z2339⟩,⟨(R u57 Z2949 57),(R (R Z7538 u18 18) u82 82),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z733,(R (R Z4773 u8 8) u72 72),Z733,Z733⟩,⟨Z1531,Z6762,Z1531,Z1531⟩,⟨(R u121 Z2523 121),(R (R Z7207 u18 18) u82 82),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3210,Z7699,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3412,(R (R Z7820 u44 44) u108 108),(R u1 Z91 1)⟩,⟨Z1014,(R (R Z4881 u8 8) u72 72),Z1014,Z1014⟩,⟨Z1765,Z6892,Z1765,Z1765⟩,⟨Z2690,Z7349,Z2690,Z2690⟩⟩,⟨⟨Z475,Z3649,Z475,Z475⟩,⟨Z1182,Z5363,Z1182,Z1182⟩,⟨(R u57 Z2070 57),(R (R Z7018 u44 44) u108 108),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2871,Z7465,Z2871,Z2871⟩⟩,⟨⟨Z674,Z3829,Z674,Z674⟩,⟨(R u27 Z1401 27),Z5780,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R Z2379 u102 102) u109 109),Z7134,(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,⟨Z3052,(R (R Z7554 u18 18) u82 82),Z3052,Z3052⟩⟩,⟨⟨Z761,(R (R Z4793 u8 8) u72 72),Z761,Z761⟩,⟨(R u27 Z1559 27),Z6789,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2573,(R (R Z7241 u44 44) u108 108),Z2573,Z2573⟩,⟨Z3265,(R (R Z7734 u44 44) u108 108),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3469,Z7840,(R Z162 u8 8)⟩,⟨(R u21 Z1046 21),(R (R Z4899 u8 8) u72 72),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1830,Z6930,Z1830,Z1830⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7372,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z509,Z3708,Z509,Z509⟩,⟨Z1214,Z5427,Z1214,Z1214⟩,⟨Z2152,Z7048,Z2152,Z2152⟩,⟨Z2892,Z7484,Z2892,Z2892⟩⟩,⟨⟨Z690,Z3866,Z690,Z690⟩,⟨(R u21 Z1449 21),Z5865,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2418,(R (R Z7155 u44 44) u108 108),Z2418,Z2418⟩,⟨(R u57 Z3118 57),Z7647,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z790,(R (R Z4819 u8 8) u72 72),Z790,Z790⟩,⟨(R u91 Z1598 91),Z6819,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2616 u59 59),Z7267,(R Z2616 u59 59),(R Z2616 u59 59)⟩,⟨Z3283,Z7756,Z3283,Z3283⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3314,Z7782,(R u1 Z10 1)⟩,⟨(R Z827 u72 72),(R (R Z4844 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1647,Z6845,Z1647,Z1647⟩,⟨Z2656,Z7299,Z2656,Z2656⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3564,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1115,Z5098,Z1115,Z1115⟩,⟨(R Z1870 u108 108),Z6974,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2804 u102 102) u117 117),(R (R Z7403 u18 18) u82 82),(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩⟩,⟨⟨(R Z589 u44 44),Z3763,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1307,Z5587,Z1307,Z1307⟩,⟨(R u37 Z2284 37),(R (R Z7085 u18 18) u82 82),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z2926 57),(R (R Z7525 u18 18) u82 82),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z716,(R (R Z4744 u8 8) u72 72),Z716,Z716⟩,⟨Z1513,Z6740,Z1513,Z1513⟩,⟨Z2475,(R (R Z7188 u18 18) u82 82),Z2475,Z2475⟩,⟨Z3196,Z7674,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3372,(R (R Z7801 u44 44) u108 108),(R u1 Z40 1)⟩,⟨(R u91 Z973 91),(R (R Z4860 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1726,Z6871,Z1726,Z1726⟩,⟨Z2677,Z7333,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z434 65),Z3616,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1156,Z5175,Z1156,Z1156⟩,⟨Z2011,Z7006,Z2011,Z2011⟩,⟨Z2859,(R (R Z7446 u44 44) u108 108),Z2859,Z2859⟩⟩,⟨⟨(R Z640 u5 5),Z3811,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1380 91),Z5737,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2348,Z7118,Z2348,Z2348⟩,⟨(R u57 Z2954 57),(R (R Z7542 u18 18) u82 82),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z742,(R (R Z4779 u8 8) u72 72),Z742,Z742⟩,⟨Z1541,Z6769,Z1541,Z1541⟩,⟨Z2544,(R (R Z7211 u18 18) u82 82),Z2544,Z2544⟩,⟨(R Z3233 u59 59),(R (R Z7705 u44 44) u108 108),(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3420,(R (R Z7824 u44 44) u108 108),(R u1 Z101 1)⟩,⟨Z1025,(R (R Z4886 u8 8) u72 72),Z1025,Z1025⟩,⟨(R Z1788 u39 39),Z6899,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2694,Z7357,Z2694,Z2694⟩⟩,⟨⟨Z486,Z3663,Z486,Z486⟩,⟨(R Z1196 u85 85),Z5377,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u121 Z2106 121),Z7023,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2875,(R (R Z7469 u44 44) u108 108),Z2875,Z2875⟩⟩,⟨⟨Z678,Z3837,Z678,Z678⟩,⟨(R u91 Z1421 91),Z5787,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2386,Z7142,Z2386,Z2386⟩,⟨Z3089,(R (R Z7558 u18 18) u82 82),Z3089,Z3089⟩⟩,⟨⟨Z772,(R (R Z4798 u8 8) u72 72),Z772,Z772⟩,⟨(R u27 Z1570 27),(R (R Z6794 u18 18) u82 82),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2584,Z7252,Z2584,Z2584⟩,⟨Z3269,Z7739,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3508,Z7849,(R Z167 u8 8)⟩,⟨(R u21 Z1055 21),(R (R Z4903 u8 8) u72 72),(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R Z1840 u44 44),(R (R Z6939 u44 44) u108 108),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2757,(R (R Z7377 u44 44) u108 108),Z2757,Z2757⟩⟩,⟨⟨(R u27 Z518 27),Z3718,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1225 u8 8),Z5441,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2163,Z7057,Z2163,Z2163⟩,⟨Z2897,(R (R Z7504 u18 18) u82 82),Z2897,Z2897⟩⟩,⟨⟨Z700,Z3879,Z700,Z700⟩,⟨(R (R Z1494 u85 85) u89 89),Z6715,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2438,Z7160,Z2438,Z2438⟩,⟨(R u121 Z3144 121),(R (R Z7653 u44 44) u108 108),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z800,(R (R Z4823 u8 8) u72 72),Z800,Z800⟩,⟨Z1615,Z6826,Z1615,Z1615⟩,⟨Z2626,(R (R Z7273 u44 44) u108 108),Z2626,Z2626⟩,⟨Z3289,Z7761,Z3289,Z3289⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3319,Z7788,(R u1 Z17 1)⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z4848 u8 8) u72 72),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1651,Z6851,Z1651,Z1651⟩,⟨Z2660,Z7303,Z2660,Z2660⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3572,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1141,Z5131,Z1141,Z1141⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R Z6985 u44 44) u108 108),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39)⟩,⟨Z2808,(R (R Z7407 u18 18) u82 82),Z2808,Z2808⟩⟩,⟨⟨Z602,Z3780,Z602,Z602⟩,⟨(R Z1330 u25 25),Z5606,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u37 Z2294 37),(R (R Z7089 u18 18) u82 82),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2933 121),(R (R Z7530 u18 18) u82 82),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z722,(R (R Z4753 u8 8) u72 72),Z722,Z722⟩,⟨Z1517,Z6746,Z1517,Z1517⟩,⟨(R Z2482 u108 108),Z7196,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3201,Z7683,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3378,Z7807,(R u65 Z63 65)⟩,⟨Z985,(R (R Z4864 u8 8) u72 72),Z985,Z985⟩,⟨(R Z1737 u38 38),Z6875,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2682,Z7338,Z2682,Z2682⟩⟩,⟨⟨(R u65 Z450 65),Z3633,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u21 Z1162 21),Z5191,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u39 39),Z7010,(R (R (R Z2034 u8 8) u38 38) u39 39),(R (R (R Z2034 u8 8) u38 38) u39 39)⟩,⟨Z2863,Z7453,Z2863,Z2863⟩⟩,⟨⟨(R Z665 u69 69),Z3818,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1390 91),Z5749,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2354 u38 38),Z7124,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z2975 121),(R (R (R (R Z7546 u18 18) u44 44) u82 82) u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z752,(R (R Z4783 u8 8) u72 72),Z752,Z752⟩,⟨Z1547,Z6774,Z1547,Z1547⟩,⟨Z2558,Z7228,Z2558,Z2558⟩,⟨Z3245,(R (R Z7715 u44 44) u108 108),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3439,(R (R Z7828 u44 44) u108 108),(R u65 Z117 65)⟩,⟨Z1035,(R (R Z4891 u8 8) u72 72),Z1035,Z1035⟩,⟨(R Z1815 u97 97),Z6915,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2699,Z7362,Z2699,Z2699⟩⟩,⟨⟨Z497,Z3670,Z497,Z497⟩,⟨(R Z1200 u85 85),Z5402,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2126,Z7032,Z2126,Z2126⟩,⟨Z2879,Z7474,Z2879,Z2879⟩⟩,⟨⟨Z682,Z3854,Z682,Z682⟩,⟨(R u91 Z1425 91),Z5849,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2394,Z7146,Z2394,Z2394⟩,⟨(R (R Z3101 u108 108) u123 123),(R (R Z7562 u18 18) u82 82),(R (R Z3101 u108 108) u123 123),(R (R Z3101 u108 108) u123 123)⟩⟩,⟨⟨Z776,(R (R Z4808 u8 8) u72 72),Z776,Z776⟩,⟨(R u91 Z1584 91),(R (R Z6798 u18 18) u82 82),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2591 u82 82),(R (R Z7258 u44 44) u108 108),(R Z2591 u82 82),(R Z2591 u82 82)⟩,⟨Z3273,Z7746,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3514,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4914,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1850,(R (R Z6947 u18 18) u82 82),Z1850,Z1850⟩,⟨(R Z2774 u38 38),(R (R Z7381 u44 44) u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u91 Z548 91),Z3724,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1231,Z5462,Z1231,Z1231⟩,⟨(R Z2167 u108 108),Z7062,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨Z2901,(R (R Z7509 u18 18) u82 82),Z2901,Z2901⟩⟩,⟨⟨Z704,Z3884,Z704,Z704⟩,⟨Z1500,Z6722,Z1500,Z1500⟩,⟨Z2445,Z7167,Z2445,Z2445⟩,⟨Z3172,(R (R Z7660 u44 44) u108 108),Z3172,Z3172⟩⟩,⟨⟨Z804,(R (R Z4827 u8 8) u72 72),Z804,Z804⟩,⟨Z1626,(R (R Z6832 u44 44) u108 108),Z1626,Z1626⟩,⟨(R Z2644 u123 123),(R (R Z7277 u44 44) u108 108),(R Z2644 u123 123),(R Z2644 u123 123)⟩,⟨Z3296,(R (R Z7769 u44 44) u108 108),Z3296,Z3296⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3327,Z7792,(R u65 Z22 65)⟩,⟨(R u27 Z941 27),(R (R Z4852 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1655,Z6861,Z1655,Z1655⟩,⟨Z2664,(R (R Z7311 u18 18) u82 82),Z2664,Z2664⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3578,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨(R (R Z1146 u82 82) u85 85),Z5144,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u103 (R u101 Z1988 101) 103),(R (R Z6994 u44 44) u108 108),(R u103 (R u101 Z1988 101) 103),(R u103 (R u101 Z1988 101) 103)⟩,⟨Z2815,Z7424,Z2815,Z2815⟩⟩,⟨⟨(R Z613 u108 108),Z3787,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R (R Z1355 u82 82) u89 89),Z5661,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2332,(R (R Z7093 u18 18) u82 82),Z2332,Z2332⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z7534 u18 18) u82 82),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨Z727,(R (R Z4759 u8 8) u72 72),Z727,Z727⟩,⟨Z1524,Z6753,Z1524,Z1524⟩,⟨(R Z2486 u108 108),(R (R Z7203 u18 18) u82 82),(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3206,Z7691,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3385,Z7813,(R u65 Z70 65)⟩,⟨Z1008,(R (R Z4872 u8 8) u72 72),Z1008,Z1008⟩,⟨(R (R Z1760 u97 97) u102 102),Z6879,(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨Z2686,Z7344,Z2686,Z2686⟩⟩,⟨⟨Z463,Z3641,Z463,Z463⟩,⟨Z1168,Z5248,Z1168,Z1168⟩,⟨(R u103 Z2043 103),Z7014,(R u103 Z2043 103),(R u103 Z2043 103)⟩,⟨Z2867,(R (R Z7461 u44 44) u108 108),Z2867,Z2867⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z3824,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u27 Z1396 27),Z5774,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2371,Z7129,Z2371,Z2371⟩,⟨(R u121 Z2979 121),(R (R (R (R Z7550 u18 18) u44 44) u82 82) u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z757,(R (R Z4787 u8 8) u72 72),Z757,Z757⟩,⟨Z1552,Z6782,Z1552,Z1552⟩,⟨(R Z2565 u18 18),Z7235,(R Z2565 u18 18),(R Z2565 u18 18)⟩,⟨(R Z3260 u123 123),Z7724,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3446,(R (R Z7832 u44 44) u108 108),(R u65 Z130 65)⟩,⟨(R Z1039 u82 82),(R (R Z4895 u8 8) u72 72),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z1822,(R (R Z6925 u44 44) u108 108),Z1822,Z1822⟩,⟨(R u37 Z2712 37),Z7367,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z504,Z3692,Z504,Z504⟩,⟨Z1205,Z5408,Z1205,Z1205⟩,⟨Z2137,Z7043,Z2137,Z2137⟩,⟨Z2886,Z7479,Z2886,Z2886⟩⟩,⟨⟨Z686,Z3861,Z686,Z686⟩,⟨(R u91 Z1429 91),Z5853,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2403 u39 39),Z7151,(R Z2403 u39 39),(R Z2403 u39 39)⟩,⟨(R u57 Z3106 57),Z7643,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z781,(R (R Z4814 u8 8) u72 72),Z781,Z781⟩,⟨(R u91 Z1591 91),(R (R Z6802 u18 18) u82 82),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2597,Z7262,Z2597,Z2597⟩,⟨Z3278,(R (R Z7751 u44 44) u108 108),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3525,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u21 Z1098 21),Z5065,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1857,(R (R Z6951 u18 18) u82 82),Z1857,Z1857⟩,⟨(R Z2779 u38 38),Z7387,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u91 Z558 91),Z3746,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1240,Z5487,Z1240,Z1240⟩,⟨(R (R Z2194 u44 44) u59 59),Z7072,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨Z2905,(R (R (R (R Z7515 u18 18) u44 44) u82 82) u108 108),Z2905,Z2905⟩⟩,⟨⟨Z708,(R (R Z4035 u8 8) u72 72),Z708,Z708⟩,⟨Z1504,Z6727,Z1504,Z1504⟩,⟨Z2455,Z7172,Z2455,Z2455⟩,⟨Z3178,Z7665,Z3178,Z3178⟩⟩,⟨⟨Z813,(R (R Z4833 u8 8) u72 72),Z813,Z813⟩,⟨Z1634,Z6836,Z1634,Z1634⟩,⟨Z2648,Z7285,Z2648,Z2648⟩,⟨Z3304,Z7773,Z3304,Z3304⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3311,(R (R Z7779 u44 44) u108 108),(R u1 Z6 1)⟩,⟨(R Z824 u72 72),(R (R Z4838 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1643,Z6842,Z1643,Z1643⟩,⟨Z2653,Z7296,Z2653,Z2653⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3550,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1109,Z5089,Z1109,Z1109⟩,⟨Z1867,(R (R Z6957 u18 18) u82 82),Z1867,Z1867⟩,⟨(R (R Z2800 u102 102) u117 117),(R (R Z7400 u18 18) u82 82),(R (R Z2800 u102 102) u117 117),(R (R Z2800 u102 102) u117 117)⟩⟩,⟨⟨Z579,Z3756,Z579,Z579⟩,⟨(R Z1251 u72 72),Z5577,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2222 u123 123),Z7081,(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R u57 Z2915 57),(R (R Z7522 u18 18) u82 82),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z713,(R (R Z4737 u8 8) u72 72),Z713,Z713⟩,⟨Z1509,(R (R Z6734 u18 18) u82 82),Z1509,Z1509⟩,⟨Z2469,(R (R Z7181 u44 44) u108 108),Z2469,Z2469⟩,⟨Z3187,(R (R Z7671 u44 44) u108 108),Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3352,(R (R Z7798 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R u91 Z967 91),(R (R Z4857 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6867 u44 44) u108 108),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2674,(R (R Z7317 u18 18) u82 82),Z2674,Z2674⟩⟩,⟨⟨(R u1 Z411 1),Z3613,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u21 Z1151 21),Z5165,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u103 (R u101 Z1999 101) 103),Z7003,(R u103 (R u101 Z1999 101) 103),(R u103 (R u101 Z1999 101) 103)⟩,⟨(R Z2829 u39 39),Z7438,(R Z2829 u39 39),(R Z2829 u39 39)⟩⟩,⟨⟨Z618,Z3795,Z618,Z618⟩,⟨(R u27 Z1372 27),Z5734,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2341,Z7112,Z2341,Z2341⟩,⟨(R u57 Z2950 57),(R (R (R (R Z7539 u18 18) u44 44) u82 82) u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z735,(R (R Z4774 u8 8) u72 72),Z735,Z735⟩,⟨Z1533,(R (R Z6765 u18 18) u82 82),Z1533,Z1533⟩,⟨(R u121 Z2529 121),(R (R (R (R Z7208 u18 18) u44 44) u82 82) u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3211,Z7700,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3413,(R (R Z7821 u44 44) u108 108),(R u1 Z92 1)⟩,⟨(R Z1015 u18 18),(R (R Z4883 u8 8) u72 72),(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1773,Z6893,Z1773,Z1773⟩,⟨Z2691,Z7351,Z2691,Z2691⟩⟩,⟨⟨Z480,Z3651,Z480,Z480⟩,⟨Z1183,Z5366,Z1183,Z1183⟩,⟨(R u57 Z2076 57),(R (R Z7019 u44 44) u108 108),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2872,Z7466,Z2872,Z2872⟩⟩,⟨⟨Z675,Z3830,Z675,Z675⟩,⟨(R u27 Z1402 27),Z5783,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R Z2380 u102 102) u109 109),Z7135,(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,⟨(R Z3074 u59 59),(R (R Z7555 u18 18) u82 82),(R Z3074 u59 59),(R Z3074 u59 59)⟩⟩,⟨⟨Z764,(R (R Z4795 u8 8) u72 72),Z764,Z764⟩,⟨(R u27 Z1560 27),Z6790,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2578,Z7246,Z2578,Z2578⟩,⟨Z3266,Z7735,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3470,Z7843,(R Z163 u8 8)⟩,⟨(R u21 Z1047 21),(R (R Z4900 u8 8) u72 72),(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨Z1831,(R (R Z6932 u18 18) u82 82),Z1831,Z1831⟩,⟨Z2753,Z7373,Z2753,Z2753⟩⟩,⟨⟨Z510,Z3712,Z510,Z510⟩,⟨Z1219,Z5431,Z1219,Z1219⟩,⟨Z2160,Z7050,Z2160,Z2160⟩,⟨Z2894,Z7488,Z2894,Z2894⟩⟩,⟨⟨Z691,Z3868,Z691,Z691⟩,⟨(R u21 Z1455 21),Z5869,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R Z2431 u109 109),(R (R Z7156 u44 44) u108 108),(R Z2431 u109 109),(R Z2431 u109 109)⟩,⟨(R u57 Z3123 57),Z7649,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z793,(R (R Z4820 u8 8) u72 72),Z793,Z793⟩,⟨Z1603,(R (R Z6822 u44 44) u108 108),Z1603,Z1603⟩,⟨(R Z2618 u59 59),Z7269,(R Z2618 u59 59),(R Z2618 u59 59)⟩,⟨Z3284,Z7757,Z3284,Z3284⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3315,Z7784,(R u1 Z11 1)⟩,⟨(R Z828 u72 72),(R (R Z4845 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1648,Z6846,Z1648,Z1648⟩,⟨Z2657,(R (R Z7300 u44 44) u108 108),Z2657,Z2657⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3566,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1135,Z5105,Z1135,Z1135⟩,⟨(R u37 Z1882 37),(R (R Z6975 u44 44) u108 108),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2805 u102 102),(R (R (R (R Z7404 u18 18) u44 44) u82 82) u108 108),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z592,Z3775,Z592,Z592⟩,⟨Z1319,Z5594,Z1319,Z1319⟩,⟨(R u37 Z2285 37),(R (R Z7086 u18 18) u82 82),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z7526 u18 18) u82 82),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z717,(R (R Z4747 u8 8) u72 72),Z717,Z717⟩,⟨Z1514,(R (R Z6741 u44 44) u108 108),Z1514,Z1514⟩,⟨Z2476,Z7191,Z2476,Z2476⟩,⟨Z3198,Z7675,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3373,(R (R Z7802 u44 44) u108 108),(R u1 Z42 1)⟩,⟨(R u91 Z977 91),(R (R Z4861 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1733 u38 38),Z6872,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2678,Z7334,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z437 65),Z3619,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1158,Z5177,Z1158,Z1158⟩,⟨Z2028,Z7007,Z2028,Z2028⟩,⟨Z2860,Z7448,Z2860,Z2860⟩⟩,⟨⟨(R Z642 u5 5),Z3813,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1381 91),Z5739,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2350 u38 38),Z7119,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z2955 57),(R (R Z7543 u18 18) u82 82),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z747,(R (R Z4780 u8 8) u72 72),Z747,Z747⟩,⟨Z1542,Z6771,Z1542,Z1542⟩,⟨Z2547,(R (R Z7212 u18 18) u82 82),Z2547,Z2547⟩,⟨(R Z3234 u59 59),(R (R Z7712 u44 44) u108 108),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3432,(R (R Z7825 u44 44) u108 108),(R u1 Z103 1)⟩,⟨Z1032,(R (R Z4887 u8 8) u72 72),Z1032,Z1032⟩,⟨(R Z1791 u39 39),Z6909,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2695,Z7359,Z2695,Z2695⟩⟩,⟨⟨Z488,Z3665,Z488,Z488⟩,⟨(R Z1197 u85 85),Z5378,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R Z2112 u97 97) u109 109),Z7025,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨Z2876,(R (R Z7470 u44 44) u108 108),Z2876,Z2876⟩⟩,⟨⟨Z679,Z3839,Z679,Z679⟩,⟨(R u91 Z1422 91),Z5813,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2388,Z7143,Z2388,Z2388⟩,⟨Z3096,(R (R Z7559 u18 18) u82 82),Z3096,Z3096⟩⟩,⟨⟨Z773,(R (R Z4799 u8 8) u72 72),Z773,Z773⟩,⟨(R u27 Z1571 27),(R (R Z6795 u18 18) u82 82),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2588,Z7254,Z2588,Z2588⟩,⟨Z3270,(R (R Z7741 u44 44) u108 108),Z3270,Z3270⟩⟩⟩,⟨⟨⟨Z177,Z3509,Z7850,Z177⟩,⟨(R u21 Z1060 21),Z4907,(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨Z1845,Z6940,Z1845,Z1845⟩,⟨Z2758,(R (R Z7378 u44 44) u108 108),Z2758,Z2758⟩⟩,⟨⟨(R u27 Z522 27),Z3719,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1227 u8 8),Z5443,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z2164 u108 108),Z7058,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z2898,(R (R (R (R Z7505 u18 18) u44 44) u82 82) u108 108),Z2898,Z2898⟩⟩,⟨⟨Z701,Z3880,Z701,Z701⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z6717 u18 18) u82 82),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2439,Z7161,Z2439,Z2439⟩,⟨(R (R Z3155 u109 109) u117 117),Z7654,(R (R Z3155 u109 109) u117 117),(R (R Z3155 u109 109) u117 117)⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4824 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1620,Z6827,Z1620,Z1620⟩,⟨Z2630,(R (R Z7274 u44 44) u108 108),Z2630,Z2630⟩,⟨Z3291,Z7764,Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3321,Z7789,(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z4849 u8 8) u72 72),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1652,Z6854,Z1652,Z1652⟩,⟨Z2661,(R (R Z7308 u18 18) u82 82),Z2661,Z2661⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3574,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R (R Z1142 u82 82) u85 85),Z5134,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u103 (R u101 Z1985 101) 103),Z6988,(R u103 (R u101 Z1985 101) 103),(R u103 (R u101 Z1985 101) 103)⟩,⟨Z2810,(R (R Z7408 u18 18) u82 82),Z2810,Z2810⟩⟩,⟨⟨Z603,Z3783,Z603,Z603⟩,⟨(R (R Z1331 u18 18) u25 25),Z5607,(R (R Z1331 u18 18) u25 25),(R (R Z1331 u18 18) u25 25)⟩,⟨(R u37 Z2296 37),(R (R Z7090 u18 18) u82 82),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2939 121),(R (R Z7531 u18 18) u82 82),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z724,(R (R Z4754 u8 8) u72 72),Z724,Z724⟩,⟨Z1518,Z6749,Z1518,Z1518⟩,⟨(R Z2483 u108 108),Z7199,(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3203,Z7685,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3380,Z7809,(R u65 Z65 65)⟩,⟨Z989,(R (R Z4865 u8 8) u72 72),Z989,Z989⟩,⟨Z1752,Z6876,Z1752,Z1752⟩,⟨Z2683,Z7340,Z2683,Z2683⟩⟩,⟨⟨(R Z455 u89 89),Z3635,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u21 Z1163 21),Z5214,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u39 39),Z7011,(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R (R Z2035 u8 8) u38 38) u39 39)⟩,⟨Z2864,(R (R Z7454 u44 44) u108 108),Z2864,Z2864⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z3820,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5750,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R Z2355 u38 38),Z7125,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z2976 121),(R (R (R (R Z7547 u18 18) u44 44) u82 82) u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z753,(R (R Z4784 u8 8) u72 72),Z753,Z753⟩,⟨Z1548,Z6776,Z1548,Z1548⟩,⟨Z2562,Z7229,Z2562,Z2562⟩,⟨Z3247,(R (R Z7716 u44 44) u108 108),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3441,(R (R Z7829 u44 44) u108 108),(R u65 Z118 65)⟩,⟨(R Z1036 u82 82),(R (R Z4892 u8 8) u72 72),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1818,Z6917,Z1818,Z1818⟩,⟨(R u37 Z2703 37),(R (R Z7363 u44 44) u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z498,Z3689,Z498,Z498⟩,⟨Z1201,Z5403,Z1201,Z1201⟩,⟨Z2134,(R (R Z7039 u18 18) u82 82),Z2134,Z2134⟩,⟨Z2881,Z7475,Z2881,Z2881⟩⟩,⟨⟨Z683,Z3858,Z683,Z683⟩,⟨(R u91 Z1426 91),Z5850,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2395,Z7148,Z2395,Z2395⟩,⟨(R (R Z3102 u108 108) u123 123),(R (R Z7564 u18 18) u82 82),(R (R Z3102 u108 108) u123 123),(R (R Z3102 u108 108) u123 123)⟩⟩,⟨⟨Z777,(R (R Z4809 u8 8) u72 72),Z777,Z777⟩,⟨(R u91 Z1585 91),(R (R (R (R Z6799 u18 18) u44 44) u82 82) u108 108),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2592 u82 82),Z7259,(R Z2592 u82 82),(R Z2592 u82 82)⟩,⟨Z3274,(R (R Z7748 u44 44) u108 108),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3517,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4984,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1851,(R (R Z6948 u18 18) u82 82),Z1851,Z1851⟩,⟨(R Z2776 u38 38),(R (R Z7382 u44 44) u108 108),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u91 Z550 91),Z3742,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1232,Z5463,Z1232,Z1232⟩,⟨(R Z2169 u108 108),Z7066,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨Z2902,(R (R Z7510 u18 18) u82 82),Z2902,Z2902⟩⟩,⟨⟨Z705,Z3887,Z705,Z705⟩,⟨Z1501,(R (R Z6724 u44 44) u108 108),Z1501,Z1501⟩,⟨Z2449,Z7168,Z2449,Z2449⟩,⟨Z3173,Z7661,Z3173,Z3173⟩⟩,⟨⟨Z806,(R (R Z4828 u8 8) u72 72),Z806,Z806⟩,⟨Z1628,Z6833,Z1628,Z1628⟩,⟨(R Z2645 u123 123),Z7278,(R Z2645 u123 123),(R Z2645 u123 123)⟩,⟨Z3301,Z7770,Z3301,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3337,Z7793,(R u65 Z25 65)⟩,⟨(R u27 Z945 27),(R (R Z4853 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1656,(R (R Z6863 u44 44) u108 108),Z1656,Z1656⟩,⟨Z2665,(R (R Z7312 u18 18) u82 82),Z2665,Z2665⟩⟩,⟨⟨Z343,Z3579,Z343,Z343⟩,⟨(R Z1147 u82 82),Z5147,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u103 (R u101 Z1995 101) 103),Z6996,(R u103 (R u101 Z1995 101) 103),(R u103 (R u101 Z1995 101) 103)⟩,⟨Z2819,(R (R Z7427 u44 44) u108 108),Z2819,Z2819⟩⟩,⟨⟨(R Z614 u108 108),Z3789,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1356 u89 89),Z5694,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2333,(R (R Z7094 u18 18) u82 82),Z2333,Z2333⟩,⟨Z2946,(R (R Z7535 u18 18) u82 82),Z2946,Z2946⟩⟩,⟨⟨Z728,(R (R Z4761 u8 8) u72 72),Z728,Z728⟩,⟨Z1525,(R (R Z6757 u44 44) u108 108),Z1525,Z1525⟩,⟨(R Z2487 u108 108),(R (R Z7204 u18 18) u82 82),(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3207,Z7695,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z88,Z3386,Z7815,Z88⟩,⟨Z1009,(R (R Z4874 u8 8) u72 72),Z1009,Z1009⟩,⟨(R (R Z1761 u97 97) u102 102),Z6880,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨Z2687,(R (R Z7346 u44 44) u108 108),Z2687,Z2687⟩⟩,⟨⟨Z466,Z3642,Z466,Z466⟩,⟨Z1173,Z5261,Z1173,Z1173⟩,⟨Z2054,Z7015,Z2054,Z2054⟩,⟨Z2868,Z7462,Z2868,Z2868⟩⟩,⟨⟨Z671,Z3825,Z671,Z671⟩,⟨(R u27 Z1397 27),Z5775,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2374,(R (R Z7130 u44 44) u108 108),Z2374,Z2374⟩,⟨(R u121 Z2980 121),(R (R (R (R Z7551 u18 18) u44 44) u82 82) u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z758,(R (R Z4788 u8 8) u72 72),Z758,Z758⟩,⟨Z1553,Z6785,Z1553,Z1553⟩,⟨(R Z2567 u18 18),Z7236,(R Z2567 u18 18),(R Z2567 u18 18)⟩,⟨(R Z3262 u123 123),Z7727,(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨Z139,Z3447,Z7834,Z139⟩,⟨(R Z1041 u82 82),(R (R Z4896 u8 8) u72 72),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1824,Z6926,Z1824,Z1824⟩,⟨(R u37 Z2714 37),Z7368,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z506,Z3694,Z506,Z506⟩,⟨Z1206,Z5409,Z1206,Z1206⟩,⟨(R Z2140 u44 44),Z7044,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2887,Z7481,Z2887,Z2887⟩⟩,⟨⟨Z687,Z3862,Z687,Z687⟩,⟨(R u91 Z1430 91),Z5854,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2404 u39 39),(R (R Z7152 u44 44) u108 108),(R Z2404 u39 39),(R Z2404 u39 39)⟩,⟨(R u57 Z3111 57),Z7644,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z783,(R (R Z4815 u8 8) u72 72),Z783,Z783⟩,⟨(R u91 Z1592 91),(R (R Z6803 u18 18) u82 82),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2600,Z7263,Z2600,Z2600⟩,⟨Z3279,(R (R Z7752 u44 44) u108 108),Z3279,Z3279⟩⟩⟩,⟨⟨⟨Z247,Z3539,Z247,Z247⟩,⟨(R u21 Z1099 21),Z5066,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1860,(R (R (R (R Z6952 u18 18) u44 44) u82 82) u108 108),Z1860,Z1860⟩,⟨Z2790,Z7389,Z2790,Z2790⟩⟩,⟨⟨Z560,Z3747,Z560,Z560⟩,⟨Z1242,Z5493,Z1242,Z1242⟩,⟨(R (R Z2217 u108 108) u123 123),Z7074,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,⟨Z2907,(R (R Z7516 u18 18) u82 82),Z2907,Z2907⟩⟩,⟨⟨Z709,Z4299,Z709,Z709⟩,⟨Z1505,Z6728,Z1505,Z1505⟩,⟨(R Z2458 u44 44),Z7173,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3180,(R (R Z7667 u44 44) u108 108),Z3180,Z3180⟩⟩,⟨⟨Z815,(R (R Z4834 u8 8) u72 72),Z815,Z815⟩,⟨Z1635,Z6837,Z1635,Z1635⟩,⟨Z2649,Z7286,Z2649,Z2649⟩,⟨Z3305,Z7774,Z3305,Z3305⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3312,(R (R Z7780 u44 44) u108 108),(R u1 Z7 1)⟩,⟨(R Z825 u72 72),(R (R Z4839 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1644,Z6843,Z1644,Z1644⟩,⟨Z2654,Z7297,Z2654,Z2654⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3551,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1110,Z5090,Z1110,Z1110⟩,⟨(R Z1868 u108 108),(R (R Z6958 u18 18) u82 82),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2802 u102 102) u117 117),(R (R Z7401 u18 18) u82 82),(R (R Z2802 u102 102) u117 117),(R (R Z2802 u102 102) u117 117)⟩⟩,⟨⟨Z582,Z3757,Z582,Z582⟩,⟨(R Z1252 u72 72),Z5579,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u37 Z2278 37),(R (R Z7083 u18 18) u82 82),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2916 57),(R (R Z7523 u18 18) u82 82),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z714,(R (R Z4741 u8 8) u72 72),Z714,Z714⟩,⟨Z1511,Z6737,Z1511,Z1511⟩,⟨Z2470,Z7182,Z2470,Z2470⟩,⟨Z3192,(R (R Z7672 u44 44) u108 108),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3353,(R (R Z7799 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R u91 Z970 91),(R (R Z4858 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z6868 u44 44) u108 108),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2675,(R (R Z7318 u18 18) u82 82),Z2675,Z2675⟩⟩,⟨⟨(R u1 Z417 1),Z3614,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u21 Z1152 21),Z5171,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u103 (R u101 Z2000 101) 103),Z7004,(R u103 (R u101 Z2000 101) 103),(R u103 (R u101 Z2000 101) 103)⟩,⟨(R Z2830 u39 39),Z7440,(R Z2830 u39 39),(R Z2830 u39 39)⟩⟩,⟨⟨Z622,Z3799,Z622,Z622⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5735,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2342,Z7115,Z2342,Z2342⟩,⟨(R u57 Z2951 57),(R (R Z7540 u18 18) u82 82),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z738,(R (R Z4777 u8 8) u72 72),Z738,Z738⟩,⟨Z1535,Z6767,Z1535,Z1535⟩,⟨(R (R Z2537 u97 97) u117 117),(R (R Z7209 u18 18) u82 82),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,⟨Z3219,Z7702,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3415,(R (R Z7822 u44 44) u108 108),(R u1 Z99 1)⟩,⟨Z1021,(R (R Z4884 u8 8) u72 72),Z1021,Z1021⟩,⟨(R Z1786 u39 39),(R (R Z6894 u44 44) u108 108),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2692,Z7354,Z2692,Z2692⟩⟩,⟨⟨Z481,Z3652,Z481,Z481⟩,⟨Z1184,Z5375,Z1184,Z1184⟩,⟨(R u121 Z2093 121),(R (R Z7020 u44 44) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2873,Z7467,Z2873,Z2873⟩⟩,⟨⟨Z676,Z3833,Z676,Z676⟩,⟨(R u27 Z1403 27),Z5784,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2381 u102 102),(R (R Z7138 u44 44) u108 108),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R (R Z3075 u44 44) u59 59),(R (R Z7556 u18 18) u82 82),(R (R Z3075 u44 44) u59 59),(R (R Z3075 u44 44) u59 59)⟩⟩,⟨⟨Z765,(R (R Z4796 u8 8) u72 72),Z765,Z765⟩,⟨(R u27 Z1564 27),Z6791,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2579,Z7249,Z2579,Z2579⟩,⟨Z3267,Z7736,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3472,Z7846,(R Z164 u8 8)⟩,⟨(R u21 Z1049 21),(R (R Z4901 u8 8) u72 72),(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨Z1834,Z6937,Z1834,Z1834⟩,⟨Z2754,Z7374,Z2754,Z2754⟩⟩,⟨⟨Z511,Z3713,Z511,Z511⟩,⟨(R Z1222 u8 8),Z5432,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2161,Z7051,Z2161,Z2161⟩,⟨Z2895,(R (R Z7502 u18 18) u82 82),Z2895,Z2895⟩⟩,⟨⟨Z698,Z3873,Z698,Z698⟩,⟨Z1476,Z5870,Z1476,Z1476⟩,⟨Z2435,(R (R Z7157 u44 44) u108 108),Z2435,Z2435⟩,⟨(R u121 Z3132 121),Z7650,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4821 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1606,Z6823,Z1606,Z1606⟩,⟨(R Z2619 u59 59),Z7270,(R Z2619 u59 59),(R Z2619 u59 59)⟩,⟨Z3285,Z7758,Z3285,Z3285⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3316,Z7785,(R u1 Z15 1)⟩,⟨(R Z829 u72 72),(R (R Z4846 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1649,Z6848,Z1649,Z1649⟩,⟨Z2658,Z7301,Z2658,Z2658⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3568,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1136,Z5120,Z1136,Z1136⟩,⟨(R u37 Z1883 37),Z6980,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2806,(R (R Z7405 u18 18) u82 82),Z2806,Z2806⟩⟩,⟨⟨Z593,Z3776,Z593,Z593⟩,⟨(R (R Z1328 u18 18) u25 25),Z5596,(R (R Z1328 u18 18) u25 25),(R (R Z1328 u18 18) u25 25)⟩,⟨(R u37 Z2290 37),(R (R Z7087 u18 18) u82 82),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2931 121),(R (R Z7528 u18 18) u82 82),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z719,(R (R Z4749 u8 8) u72 72),Z719,Z719⟩,⟨Z1515,Z6743,Z1515,Z1515⟩,⟨Z2477,Z7194,Z2477,Z2477⟩,⟨Z3199,Z7676,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3375,Z7803,(R u1 Z44 1)⟩,⟨(R u91 Z979 91),(R (R Z4862 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1734 u38 38),Z6873,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2680,Z7335,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z441 65),Z3620,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u21 Z1160 21),Z5179,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R (R Z2032 u38 38) u39 39),Z7008,(R (R Z2032 u38 38) u39 39),(R (R Z2032 u38 38) u39 39)⟩,⟨Z2861,Z7449,Z2861,Z2861⟩⟩,⟨⟨(R Z643 u5 5),Z3816,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1387 91),Z5747,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2351 u38 38),(R (R Z7121 u44 44) u108 108),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2973 121),(R (R Z7544 u18 18) u82 82),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z750,(R (R Z4781 u8 8) u72 72),Z750,Z750⟩,⟨Z1545,(R (R Z6772 u44 44) u108 108),Z1545,Z1545⟩,⟨Z2552,(R (R Z7213 u18 18) u82 82),Z2552,Z2552⟩,⟨Z3239,(R (R Z7713 u44 44) u108 108),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3433,(R (R Z7826 u44 44) u108 108),(R u65 Z115 65)⟩,⟨Z1033,(R (R Z4888 u8 8) u72 72),Z1033,Z1033⟩,⟨(R u103 Z1797 103),(R (R Z6910 u44 44) u108 108),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2696,Z7360,Z2696,Z2696⟩⟩,⟨⟨Z492,Z3666,Z492,Z492⟩,⟨(R Z1198 u85 85),Z5379,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2117,Z7029,Z2117,Z2117⟩,⟨Z2877,(R (R Z7471 u44 44) u108 108),Z2877,Z2877⟩⟩,⟨⟨Z680,Z3840,Z680,Z680⟩,⟨(R u91 Z1423 91),Z5847,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2389,Z7144,Z2389,Z2389⟩,⟨(R (R Z3099 u108 108) u123 123),(R (R Z7560 u18 18) u82 82),(R (R Z3099 u108 108) u123 123),(R (R Z3099 u108 108) u123 123)⟩⟩,⟨⟨Z774,(R (R Z4803 u8 8) u72 72),Z774,Z774⟩,⟨(R u27 Z1572 27),(R (R Z6796 u18 18) u82 82),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2589 u82 82),Z7255,(R Z2589 u82 82),(R Z2589 u82 82)⟩,⟨Z3271,Z7742,Z3271,Z3271⟩⟩⟩,⟨⟨⟨Z187,Z3510,Z7852,Z187⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4910,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1847,Z6942,Z1847,Z1847⟩,⟨Z2764,(R (R Z7379 u44 44) u108 108),Z2764,Z2764⟩⟩,⟨⟨(R u27 Z531 27),Z3721,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1228,Z5450,Z1228,Z1228⟩,⟨(R Z2165 u108 108),Z7060,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨Z2899,(R (R Z7506 u18 18) u82 82),Z2899,Z2899⟩⟩,⟨⟨Z702,Z3881,Z702,Z702⟩,⟨(R (R Z1498 u85 85) u89 89),Z6719,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2443,Z7162,Z2443,Z2443⟩,⟨Z3158,Z7655,Z3158,Z3158⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4825 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1621,Z6829,Z1621,Z1621⟩,⟨(R Z2641 u123 123),(R (R Z7275 u44 44) u108 108),(R Z2641 u123 123),(R Z2641 u123 123)⟩,⟨Z3293,Z7766,Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3322,Z7790,(R u65 Z19 65)⟩,⟨(R (R (R Z878 u82 82) u85 85) u89 89),(R (R Z4850 u8 8) u72 72),(R (R (R Z878 u82 82) u85 85) u89 89),(R (R (R Z878 u82 82) u85 85) u89 89)⟩,⟨Z1653,(R (R Z6856 u44 44) u108 108),Z1653,Z1653⟩,⟨Z2662,(R (R Z7309 u18 18) u82 82),Z2662,Z2662⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3575,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R (R Z1143 u82 82) u85 85),Z5138,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u103 (R u101 Z1986 101) 103),Z6990,(R u103 (R u101 Z1986 101) 103),(R u103 (R u101 Z1986 101) 103)⟩,⟨Z2811,(R (R Z7409 u18 18) u82 82),Z2811,Z2811⟩⟩,⟨⟨Z605,Z3784,Z605,Z605⟩,⟨Z1345,Z5649,Z1345,Z1345⟩,⟨Z2329,(R (R Z7091 u18 18) u82 82),Z2329,Z2329⟩,⟨(R u121 Z2940 121),(R (R (R (R Z7532 u18 18) u44 44) u82 82) u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z725,(R (R Z4755 u8 8) u72 72),Z725,Z725⟩,⟨Z1520,(R (R Z6750 u18 18) u82 82),Z1520,Z1520⟩,⟨(R Z2484 u108 108),Z7200,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3204,Z7688,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3382,Z7810,(R u65 Z66 65)⟩,⟨Z995,(R (R Z4866 u8 8) u72 72),Z995,Z995⟩,⟨Z1758,Z6877,Z1758,Z1758⟩,⟨Z2684,Z7341,Z2684,Z2684⟩⟩,⟨⟨Z459,Z3637,Z459,Z459⟩,⟨(R u21 Z1164 21),Z5215,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R Z2037 u8 8) u38 38),Z7012,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨Z2865,Z7455,Z2865,Z2865⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z3821,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z1394,Z5751,Z1394,Z1394⟩,⟨Z2367,Z7126,Z2367,Z2367⟩,⟨(R u121 Z2977 121),(R (R (R (R Z7548 u18 18) u44 44) u82 82) u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z754,(R (R Z4785 u8 8) u72 72),Z754,Z754⟩,⟨Z1549,Z6777,Z1549,Z1549⟩,⟨(R Z2563 u18 18),Z7230,(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨(R Z3258 u123 123),(R (R Z7717 u44 44) u108 108),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3443,(R (R Z7830 u44 44) u108 108),(R u65 Z125 65)⟩,⟨(R Z1037 u82 82),(R (R Z4893 u8 8) u72 72),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1819,Z6923,Z1819,Z1819⟩,⟨(R u37 Z2708 37),Z7364,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z499,Z3690,Z499,Z499⟩,⟨Z1202,Z5404,Z1202,Z1202⟩,⟨Z2135,Z7041,Z2135,Z2135⟩,⟨Z2882,Z7477,Z2882,Z2882⟩⟩,⟨⟨Z684,Z3859,Z684,Z684⟩,⟨(R u91 Z1427 91),Z5851,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2398,Z7149,Z2398,Z2398⟩,⟨(R (R Z3103 u108 108) u123 123),(R (R Z7566 u18 18) u82 82),(R (R Z3103 u108 108) u123 123),(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨Z778,(R (R Z4811 u8 8) u72 72),Z778,Z778⟩,⟨(R u91 Z1586 91),(R (R Z6800 u18 18) u82 82),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2593 u82 82),Z7260,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3275,(R (R Z7749 u44 44) u108 108),Z3275,Z3275⟩⟩⟩,⟨⟨⟨Z191,Z3519,Z191,Z191⟩,⟨Z1095,Z4995,Z1095,Z1095⟩,⟨Z1854,(R (R Z6949 u18 18) u82 82),Z1854,Z1854⟩,⟨(R Z2777 u38 38),Z7383,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u91 Z554 91),Z3743,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1234,Z5468,Z1234,Z1234⟩,⟨Z2170,(R (R Z7068 u18 18) u82 82),Z2170,Z2170⟩,⟨Z2903,(R (R Z7512 u18 18) u82 82),Z2903,Z2903⟩⟩,⟨⟨Z706,Z3891,Z706,Z706⟩,⟨Z1502,Z6725,Z1502,Z1502⟩,⟨Z2450,Z7169,Z2450,Z2450⟩,⟨Z3174,Z7662,Z3174,Z3174⟩⟩,⟨⟨Z809,(R (R Z4831 u8 8) u72 72),Z809,Z809⟩,⟨Z1629,Z6834,Z1629,Z1629⟩,⟨(R Z2646 u123 123),Z7281,(R Z2646 u123 123),(R Z2646 u123 123)⟩,⟨Z3302,Z7771,Z3302,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3339,Z7794,(R u65 Z31 65)⟩,⟨(R u27 Z947 27),(R (R Z4854 u8 8) u72 72),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1658,(R (R Z6864 u44 44) u108 108),Z1658,Z1658⟩,⟨Z2666,(R (R (R (R Z7313 u18 18) u44 44) u82 82) u108 108),Z2666,Z2666⟩⟩,⟨⟨(R u103 Z346 103),Z3599,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1148,Z5148,Z1148,Z1148⟩,⟨(R u103 (R u101 Z1996 101) 103),Z6999,(R u103 (R u101 Z1996 101) 103),(R u103 (R u101 Z1996 101) 103)⟩,⟨Z2821,Z7432,Z2821,Z2821⟩⟩,⟨⟨(R Z615 u108 108),Z3791,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R (R Z1357 u82 82) u89 89),Z5704,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨Z2335,Z7108,Z2335,Z2335⟩,⟨(R u57 Z2947 57),(R (R Z7536 u18 18) u82 82),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z729,(R (R Z4764 u8 8) u72 72),Z729,Z729⟩,⟨Z1528,Z6758,Z1528,Z1528⟩,⟨(R u57 Z2490 57),(R (R Z7205 u18 18) u82 82),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3208,Z7696,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3388,(R (R Z7818 u44 44) u108 108),(R u1 Z89 1)⟩,⟨(R Z1011 u18 18),(R (R Z4876 u8 8) u72 72),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R Z1762 u97 97),Z6881,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2688,Z7347,Z2688,Z2688⟩⟩,⟨⟨Z471,Z3644,Z471,Z471⟩,⟨Z1180,Z5297,Z1180,Z1180⟩,⟨(R (R Z2063 u72 72) u102 102),(R (R Z7016 u44 44) u108 108),(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,⟨Z2869,Z7463,Z2869,Z2869⟩⟩,⟨⟨Z672,Z3826,Z672,Z672⟩,⟨(R u27 Z1398 27),Z5776,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R Z2376 u102 102) u109 109),Z7131,(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,⟨(R u121 Z2981 121),(R (R Z7552 u18 18) u82 82),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z759,(R (R Z4789 u8 8) u72 72),Z759,Z759⟩,⟨(R u27 Z1554 27),(R (R Z6786 u44 44) u108 108),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2568,Z7238,Z2568,Z2568⟩,⟨(R Z3263 u123 123),Z7728,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨Z141,Z3449,Z7836,Z141⟩,⟨(R u21 Z1043 21),(R (R Z4897 u8 8) u72 72),(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨Z1825,Z6927,Z1825,Z1825⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7370 u44 44) u108 108),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z507,Z3696,Z507,Z507⟩,⟨Z1208,Z5412,Z1208,Z1208⟩,⟨Z2148,Z7045,Z2148,Z2148⟩,⟨Z2889,Z7482,Z2889,Z2889⟩⟩,⟨⟨Z688,Z3863,Z688,Z688⟩,⟨Z1446,Z5857,Z1446,Z1446⟩,⟨(R Z2406 u39 39),(R (R Z7153 u44 44) u108 108),(R Z2406 u39 39),(R Z2406 u39 39)⟩,⟨(R u57 Z3112 57),(R (R Z7645 u44 44) u108 108),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z784,(R (R Z4816 u8 8) u72 72),Z784,Z784⟩,⟨(R u91 Z1596 91),(R (R Z6804 u18 18) u82 82),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2606,(R (R Z7265 u44 44) u108 108),Z2606,Z2606⟩,⟨Z3281,(R (R Z7753 u44 44) u108 108),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3543,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1103 21),Z5072,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1863,(R (R Z6953 u18 18) u82 82),Z1863,Z1863⟩,⟨Z2792,Z7390,Z2792,Z2792⟩⟩,⟨⟨Z565,Z3749,Z565,Z565⟩,⟨(R Z1248 u72 72),Z5505,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R (R Z2219 u108 108) u123 123),(R (R Z7075 u44 44) u108 108),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨Z2908,(R (R Z7518 u18 18) u82 82),Z2908,Z2908⟩⟩,⟨⟨Z710,Z4527,Z710,Z710⟩,⟨Z1506,Z6729,Z1506,Z1506⟩,⟨Z2463,(R (R Z7174 u18 18) u82 82),Z2463,Z2463⟩,⟨Z3181,(R (R Z7668 u44 44) u108 108),Z3181,Z3181⟩⟩,⟨⟨Z816,(R (R Z4835 u8 8) u72 72),Z816,Z816⟩,⟨Z1640,Z6839,Z1640,Z1640⟩,⟨Z2650,Z7288,Z2650,Z2650⟩,⟨Z3306,(R (R Z7776 u44 44) u108 108),Z3306,Z3306⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36556 ok36556)
