import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s38066 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277079) (lf 8560009908611962896406) (lf 90117)) (node (lf 125906229502117) (lf 1008918473160097797) (lf 140750776483900) (lf 125906229502117)) (node (lf 13490512067) (lf 9298122885732774887482) (lf 13490512067) (lf 13490512067)) (node (lf 9003074085041039229092) (lf 138003474841668) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1253521) (lf 3211601) (lf 1153018271965249562) (lf 1253521)) (node (lf 90673421238057828838834188) (lf 1035953265466703877) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306155323533) (lf 8855446081551400173658) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859755) (lf 891789696731381772) (lf 1859755) (lf 1859755))) (node (node (lf 1543675923) (lf 3473789) (lf 7674728328156437577760) (lf 1543675923)) (node (lf 16174686377) (lf 9371864818334892130348) (lf 16174686377) (lf 16174686377)) (node (lf 14698569875) (lf 1022405086275698708) (lf 14698569875) (lf 14698569875)) (node (lf 141303419314353) (lf 1153009475066789902) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14832328853) (lf 1080959575597105157) (lf 1153029267886997542) (lf 14832328853)) (node (lf 1126004372998078618) (lf 9371954891426951331886) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16980386013) (lf 1022431475628900388) (lf 16980386013) (lf 16980386013)) (node (lf 1711436586065756268) (lf 720657308266528788) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1204363) (lf 3260711) (lf 122055857471510) (lf 1204363)) (node (lf 127005338427555) (lf 1144026463994478599) (lf 1153035866567475262) (lf 127005338427555)) (node (lf 7047028805) (lf 9371972912422530613306) (lf 7047028805) (lf 7047028805)) (node (lf 1071984270166999238) (lf 124809335472216) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 10403045515) (lf 3440987) (lf 140752253567002) (lf 10403045515)) (node (lf 26941189349391) (lf 1144040758115811430) (lf 26941189349391) (lf 26941189349391)) (node (lf 14027382927) (lf 9298194964217533874272) (lf 14027382927) (lf 14027382927)) (node (lf 16175177957) (lf 140752253452300) (lf 16175177957) (lf 16175177957))) (node (node (lf 3556974613) (lf 139647037456389) (lf 122060555943968) (lf 3556974613)) (node (lf 12550824083) (lf 9371954890327439704108) (lf 12550824083) (lf 12550824083)) (node (lf 122610110881991) (lf 1022405086409916438) (lf 122610110881991) (lf 122610110881991)) (node (lf 811059) (lf 120955808972814) (lf 811059) (lf 811059))) (node (node (lf 4228128783) (lf 981883683873701940) (lf 122057602334768) (lf 4228128783)) (node (lf 12819325103) (lf 8486340042399976734772) (lf 12819325103) (lf 12819325103)) (node (lf 193520556769312) (lf 140754334040102) (lf 193520556769312) (lf 193520556769312)) (node (lf 1720444884832075838) (lf 792714902304587796) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 1105927) (lf 3424565) (lf 999906879482658838) (lf 1105927)) (node (lf 11879653543) (lf 1008926172224684122) (lf 140752253911108) (lf 11879653543)) (node (lf 6107537483) (lf 8412724216084984234060) (lf 6107537483) (lf 6107537483)) (node (lf 15638257893) (lf 999877191997177868) (lf 15638257893) (lf 15638257893))) (node (node (lf 13758505101) (lf 3359079) (lf 792721499105919008) (lf 13758505101)) (node (lf 105015240155279) (lf 7527055302971760164908) (lf 105015240155279) (lf 105015240155279)) (node (lf 1071978770662473870) (lf 1022399588180606988) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7449927727) (lf 675618013457858574) (lf 7449927727) (lf 7449927727))) (node (node (lf 5972893719) (lf 1008900883591462956) (lf 936838887815708708) (lf 5972893719)) (node (lf 134152566751396) (lf 8486313017503677579310) (lf 134152566751396) (lf 134152566751396)) (node (lf 15101272279) (lf 1022424877887946778) (lf 15101272279) (lf 15101272279)) (node (lf 8389566517) (lf 990899679691046926) (lf 8389566517) (lf 8389566517))) (node (node (lf 1843361) (lf 1144013269854748677) (lf 104457765879864) (lf 1843361)) (node (lf 140750240481440) (lf 8265123228703135580212) (lf 140750240481440) (lf 140750240481440)) (node (lf 123709890896033) (lf 124809065988152) (lf 123709890896033) (lf 123709890896033)) (node (lf 17248952545) (lf 7674728321559367811092) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 335877) (lf 3350935) (lf 6493974574551758274586) (lf 335877)) (node (lf 12550791339) (lf 1144034161180262490) (lf 140752388292696) (lf 12550791339)) (node (lf 44535388872717) (lf 8855419057754612645974) (lf 44535388872717) (lf 44535388872717)) (node (lf 909411) (lf 999887087601975308) (lf 909411) (lf 909411))) (node (node (lf 3288473613) (lf 3457393) (lf 1044923081459957792) (lf 3288473613)) (node (lf 62125695688749) (lf 9297969755648862617644) (lf 62125695688749) (lf 62125695688749)) (node (lf 123709085556937) (lf 140752723214348) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577312605488510992464) (lf 7305604285601620901902) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3959644171) (lf 1144008871808172039) (lf 1153040262869221412) (lf 3959644171)) (node (lf 171527639564312) (lf 8855355985369596788782) (lf 171527639564312) (lf 171527639564312)) (node (lf 121510733439131) (lf 1022424878290599968) (lf 121510733439131) (lf 121510733439131)) (node (lf 17248887001) (lf 1044957168870948878) (lf 17248887001) (lf 17248887001))) (node (node (lf 55528357404707) (lf 1035930177802911802) (lf 122060286918712) (lf 55528357404707)) (node (lf 97926681079912863791333380) (lf 9371981916323250487348) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892579) (lf 17180680252) (lf 1892579) (lf 1892579)) (node (lf 3326217) (lf 7010456384819777716246) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 155659) (lf 3211553) (lf 1153011674626949142) (lf 155659)) (node (lf 8412526040113556504708) (lf 1026932874152804428) (lf 120960775290940) (lf 8412526040113556504708)) (node (lf 14430036163) (lf 8486484160886587736122) (lf 14430036163) (lf 14430036163)) (node (lf 1892455) (lf 140754334285892) (lf 1892455) (lf 1892455))) (node (node (lf 1646745) (lf 3375445) (lf 936833390257602586) (lf 1646745)) (node (lf 97318390243469) (lf 1135032459349426276) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306960629901) (lf 9298185953719744233562) (lf 130306960629901) (lf 130306960629901)) (node (lf 9224444023323630321834) (lf 122055186415628) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1812127763) (lf 3383707) (lf 1153029267484344352) (lf 1812127763)) (node (lf 3959857203) (lf 8855401020266358947884) (lf 3959857203) (lf 3959857203)) (node (lf 1531287650886631492) (lf 124804502355988) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 9445818464107210014896) (lf 7305658328797149446158) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14832377997) (lf 1135002771930857477) (lf 140752253665318) (lf 14832377997)) (node (lf 68723570860085) (lf 9371972905825460846638) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101321435) (lf 1044959919126413348) (lf 15101321435) (lf 15101321435)) (node (lf 14020088513050675347516) (lf 999887088138846228) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1597587) (lf 3440941) (lf 936831191234347030) (lf 1597587)) (node (lf 1384489) (lf 1008923973201428566) (lf 122060556189758) (lf 1384489)) (node (lf 13490512069) (lf 9298239979323086733370) (lf 13490512069) (lf 13490512069)) (node (lf 1071983720075411622) (lf 16846143708) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 13624369291) (lf 3318163) (lf 6493992592248802672672) (lf 13624369291)) (node (lf 25841409253391) (lf 1135039055815114759) (lf 25841409253391) (lf 25841409253391)) (node (lf 14966939847) (lf 9372081019704308629600) (lf 14966939847) (lf 14966939847)) (node (lf 16980484325) (lf 5903624714399380570126) (lf 16980484325) (lf 16980484325))) (node (node (lf 810731505810817156) (lf 810742499852582956) (lf 140752387833888) (lf 810731505810817156)) (node (lf 33538661834789) (lf 9371972904725949218860) (lf 33538661834789) (lf 33538661834789)) (node (lf 118211661586583) (lf 1022425977131155478) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007267) (lf 855761998687207438) (lf 2007267) (lf 2007267))) (node (node (lf 4228046863) (lf 1008905281637974068) (lf 7305793455477668479024) (lf 4228046863)) (node (lf 17114325167) (lf 7896125296833490157620) (lf 17114325167) (lf 17114325167)) (node (lf 123710025212121) (lf 1022424879364341808) (lf 123710025212121) (lf 123710025212121)) (node (lf 1153061709118554302) (lf 855765297222058004) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 581639) (lf 3227961) (lf 990906277297782806) (lf 581639)) (node (lf 15637815465) (lf 1035947767908483077) (lf 1044956073117417542) (lf 15637815465)) (node (lf 1679563) (lf 8486529206778466173004) (lf 1679563) (lf 1679563)) (node (lf 15638257865) (lf 1153002877862707212) (lf 15638257865) (lf 15638257865))) (node (node (lf 3154255887) (lf 3211625) (lf 7674638256163890004000) (lf 3154255887)) (node (lf 105015105904783) (lf 8486285994806401679404) (lf 105015105904783) (lf 105015105904783)) (node (lf 62127843418129) (lf 1022413881831981068) (lf 62127843418129) (lf 62127843418129)) (node (lf 1974511) (lf 7674521152677973508110) (lf 1974511) (lf 1974511))) (node (node (lf 3825475609) (lf 1035922479140667397) (lf 140748494667812) (lf 3825475609)) (node (lf 134152566636692) (lf 7527109347266800336942) (lf 134152566636692) (lf 134152566636692)) (node (lf 15101272217) (lf 124809469181978) (lf 15101272217) (lf 15101272217)) (node (lf 2072821) (lf 990900779202691086) (lf 2072821) (lf 2072821))) (node (node (lf 2617548835) (lf 918836587491065914) (lf 972881979022753848) (lf 2617548835)) (node (lf 5033746499) (lf 9371927873127721943092) (lf 5033746499) (lf 5033746499)) (node (lf 141302345441441) (lf 127558583386168) (lf 141302345441441) (lf 141302345441441)) (node (lf 3162371) (lf 990906277163565076) (lf 3162371) (lf 3162371)))) (node (node (node (lf 598041) (lf 3162439) (lf 7231844337501482516506) (lf 598041)) (node (lf 6862972516324592599178) (lf 1035951068523839584) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12249124496039062568972) (lf 9298167937122211463254) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 614443) (lf 7010501415318493364236) (lf 614443) (lf 614443))) (node (node (lf 5436219409) (lf 3391859) (lf 120957016965152) (lf 5436219409)) (node (lf 91882494582086001678942224) (lf 8043618180232095678508) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 132506252353737) (lf 1022401787338113038) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488242360368) (lf 1153006176531857422) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 50031738707979) (lf 837765192095219717) (lf 792724797640802342) (lf 50031738707979)) (node (lf 1531963) (lf 8855401021365870575662) (lf 1531963) (lf 1531963)) (node (lf 122610245001371) (lf 124809335013408) (lf 122610245001371) (lf 122610245001371)) (node (lf 16376463576) (lf 5903633724897170210836) (lf 16376463576) (lf 16376463576))) (node (node (lf 55528894341157) (lf 1080966172666970119) (lf 127558113624120) (lf 55528894341157)) (node (lf 918844288368394372) (lf 7896125300132025040954) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 59930430971941) (lf 1022431477373730878) (lf 59930430971941) (lf 59930430971941)) (node (lf 3260685) (lf 990876590483390486) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178789) (lf 7010555464011580047382) (lf 77978150488493595035746308)) (node (lf 56628003266595) (lf 1035940073541779532) (lf 127558113624124) (lf 56628003266595)) (node (lf 8486466154191170060422) (lf 8412724206189379584058) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214782563847118798918) (lf 140754334302278) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1006739467) (lf 3359063) (lf 7674701303260138422298) (lf 1006739467)) (node (lf 792728653582860428) (lf 1144039658738401380) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707854109071898132620) (lf 9371981937213971415130) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584194637) (lf 1153029266142167052) (lf 7584194637) (lf 7584194637))) (node (node (lf 14161191059) (lf 3506559) (lf 7969930276531855818784) (lf 14161191059)) (node (lf 1482931) (lf 8412697176895033917484) (lf 1482931) (lf 1482931)) (node (lf 1531287650886516756) (lf 1022435872601735188) (lf 1531287650886516756) (lf 1531287650886516756)) (node (lf 9445818463007429755056) (lf 7674638246268285353998) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 120957017735308) (lf 1144009971790233646) (lf 96761050234928) (lf 120957017735308)) (node (lf 1423205656064114732) (lf 9298239972726016966702) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 14967070935) (lf 855775195309785126) (lf 14967070935) (lf 14967070935)) (node (lf 1153060609606975724) (lf 738671706776043540) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 106501) (lf 3408175) (lf 140747555176470) (lf 106501)) (node (lf 7046766631) (lf 1080981567239487574) (lf 7674737355146901635140) (lf 7046766631)) (node (lf 14027399365) (lf 8412679180088710447180) (lf 14027399365) (lf 14027399365)) (node (lf 62129454243913) (lf 127558584352872) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 9887797105876965343236) (lf 3473761) (lf 990882088712699936) (lf 9887797105876965343236)) (node (lf 91277957943850287122169870) (lf 1144046255204073479) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14966907023) (lf 9372026978707803340900) (lf 14966907023) (lf 14966907023)) (node (lf 16980484269) (lf 999880490666328078) (lf 16980484269) (lf 16980484269))) (node (node (lf 10256777027746147745798) (lf 918828887084204039) (lf 792723698129174564) (lf 10256777027746147745798)) (node (lf 33538930286613) (lf 9298239971626505338924) (lf 33538930286613) (lf 33538930286613)) (node (lf 972895731106496662) (lf 138003474464790) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2056371) (lf 1044913185855340558) (lf 2056371) (lf 2056371))) (node (node (lf 1318945) (lf 1035926877187244037) (lf 7674737344151785357360) (lf 1318945)) (node (lf 12819243169) (lf 8486421107193269551156) (lf 12819243169) (lf 12819243169)) (node (lf 123710025179345) (lf 124809469362224) (lf 123710025179345) (lf 123710025179345)) (node (lf 2105599) (lf 855765297222090772) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1630343) (lf 3391803) (lf 990910675344359446) (lf 1630343)) (node (lf 3959791659) (lf 1080983766396960858) (lf 1153040265822011472) (lf 3959791659)) (node (lf 1663171) (lf 8855473095452583051340) (lf 1663171) (lf 1663171)) (node (lf 15638241449) (lf 1153003977374351372) (lf 15638241449) (lf 15638241449))) (node (node (lf 11745222795) (lf 3391851) (lf 8560081971703559094304) (lf 11745222795)) (node (lf 7010555477762724118670) (lf 6862999537914772619308) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12396716465226405969936) (lf 1022424876948422668) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16040911023) (lf 8559964868217642598414) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805780631) (lf 1080958476085460999) (lf 120957285400612) (lf 10805780631)) (node (lf 12819161239) (lf 8412553062806469427246) (lf 12819161239) (lf 12819161239)) (node (lf 1558312547387064346) (lf 140754333941786) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 16980549813) (lf 999913476015652878) (lf 16980549813) (lf 16980549813))) (node (node (lf 11476967587) (lf 981886982408585274) (lf 972885277557686328) (lf 11476967587)) (node (lf 13624729795) (lf 9298167918430513791028) (lf 13624729795) (lf 13624729795)) (node (lf 9445746397716005126304) (lf 124807723647036) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3416479) (lf 140752253517844) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1187975) (lf 3293511) (lf 999887088541499418) (lf 1187975)) (node (lf 33538124898317) (lf 1080987064931844192) (lf 33538124898317) (lf 33538124898317)) (node (lf 121509793849541) (lf 9298185951520720978006) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056429) (lf 1153011673955860492) (lf 2056429) (lf 2056429))) (node (node (lf 14026940559) (lf 3252619) (lf 7231979448788838760480) (lf 14026940559)) (node (lf 132503030849709) (lf 8855274919476792344620) (lf 132503030849709) (lf 132503030849709)) (node (lf 712787) (lf 1022424877082640398) (lf 712787) (lf 712787)) (node (lf 141303419363537) (lf 7010483402019495477262) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14698111115) (lf 918829990421299246) (lf 972868784883171366) (lf 14698111115)) (node (lf 94905178124558541550665754) (lf 8412697177994545545262) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224362949183415074970) (lf 140752723378208) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1040507) (lf 999881590580625428) (lf 1040507) (lf 1040507))) (node (node (lf 88255274414894044227608580) (lf 1135009369000722439) (lf 882809985133166652) (lf 88255274414894044227608580)) (node (lf 1026932878649892996) (lf 8855355991966666555450) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 107598382910851810972958756) (lf 124809469476926) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3178773) (lf 720658407509721110) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138823) (lf 3309861) (lf 1153018271696814102) (lf 1138823)) (node (lf 10847144907794660253702) (lf 1135019265209892940) (lf 140753058463804) (lf 10847144907794660253702)) (node (lf 5973286983) (lf 9371954898024021098554) (lf 5973286983) (lf 5973286983)) (node (lf 131407277777095) (lf 124809469624400) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 9597722763) (lf 3227993) (lf 999913476820959258) (lf 9597722763)) (node (lf 1062944631225090188) (lf 1135033558256893957) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966989003) (lf 8855464099248444571744) (lf 14966989003) (lf 14966989003)) (node (lf 7315693613) (lf 990910674673270796) (lf 7315693613) (lf 7315693613))) (node (node (lf 12013756563) (lf 126452897726469) (lf 1153035864554209312) (lf 12013756563)) (node (lf 1532083) (lf 8412724198492798189612) (lf 1532083) (lf 1532083)) (node (lf 12617969311018801217558) (lf 1044959918052671508) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 974947) (lf 8560081961807954444302) (lf 974947) (lf 974947))) (node (node (lf 2214813711) (lf 918833289090400308) (lf 140749299974192) (lf 2214813711)) (node (lf 69823216705583) (lf 7896044232040197341236) (lf 69823216705583) (lf 69823216705583)) (node (lf 1843297) (lf 124809335062566) (lf 1843297) (lf 1843297)) (node (lf 2089087) (lf 990882087907393556) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1155205) (lf 3244337) (lf 999903580947726358) (lf 1155205)) (node (lf 3825606697) (lf 1135024762163740679) (lf 990906280384790596) (lf 3825606697)) (node (lf 15638077641) (lf 9371909871923351961676) (lf 15638077641) (lf 15638077641)) (node (lf 13282128667113555558440) (lf 6493893502061884063756) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11610988683) (lf 3391845) (lf 7674593220167616217120) (lf 11610988683)) (node (lf 97318524510351) (lf 1144052852273938439) (lf 97318524510351) (lf 97318524510351)) (node (lf 999913480043151502) (lf 9372081023002843512934) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 7584211047) (lf 5903633721598635327502) (lf 7584211047) (lf 7584211047))) (node (node (lf 1253401) (lf 981879285692973100) (lf 8560081973902582349860) (lf 1253401)) (node (lf 93091568025196665124454420) (lf 7527082325669036064814) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6510288983) (lf 140754333909014) (lf 6510288983) (lf 6510288983)) (node (lf 1126034062429536434) (lf 999903580410855438) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 1319065) (lf 1080962875676033076) (lf 990910677089189936) (lf 1319065)) (node (lf 12752126112) (lf 8043744285419708792884) (lf 12752126112) (lf 12752126112)) (node (lf 123709890961617) (lf 15234203704) (lf 123709890961617) (lf 123709890961617)) (node (lf 17249050849) (lf 140747420958740) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 335879) (lf 3522875) (lf 140752253534230) (lf 335879)) (node (lf 11611234467) (lf 1135026961925505114) (lf 140752388227152) (lf 11611234467)) (node (lf 14698504331) (lf 9372026965513663807564) (lf 14698504331) (lf 14698504331)) (node (lf 909421) (lf 720652909951582220) (lf 909421) (lf 909421))) (node (node (lf 2214731791) (lf 3285391) (lf 882793492458700832) (lf 2214731791)) (node (lf 8781505959783715618958) (lf 8264952087519248678956) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027432081) (lf 124809334849548) (lf 14027432081) (lf 14027432081)) (node (lf 1974385) (lf 693632411698937870) (lf 1974385) (lf 1974385))) (node (node (lf 972865490711134356) (lf 1135001672419213319) (lf 990896382632509476) (lf 972865490711134356)) (node (lf 12752044182) (lf 9371783754641110941742) (lf 12752044182) (lf 12752044182)) (node (lf 122610379350227) (lf 124805307629600) (lf 122610379350227) (lf 122610379350227)) (node (lf 7986798679) (lf 1153040261392826382) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013887651) (lf 1008908580172857402) (lf 140750776483896) (lf 12013887651)) (node (lf 6778560579) (lf 9298185932829023305780) (lf 6778560579) (lf 6778560579)) (node (lf 843875) (lf 16846127164) (lf 843875) (lf 843875)) (node (lf 3211529) (lf 5903651740395191353366) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1187973) (lf 3440973) (lf 999890387076431898) (lf 1187973)) (node (lf 33538124849165) (lf 1135030260460388448) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306155323589) (lf 9298239994716249522262) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056431) (lf 7010555458514021908492) (lf 2056431) (lf 2056431))) (node (node (lf 11879587985) (lf 3375485) (lf 990896382364074016) (lf 11879587985)) (node (lf 11879686313) (lf 8043699245025388494892) (lf 11879686313) (lf 11879686313)) (node (lf 14698602707) (lf 124809334865934) (lf 14698602707) (lf 14698602707)) (node (lf 141303419347153) (lf 7969714093854136991758) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10805797013) (lf 1026916381478387758) (lf 120957419618342) (lf 10805797013)) (node (lf 105015911276715) (lf 8412724199592309817390) (lf 105015911276715) (lf 105015911276715)) (node (lf 139103053766861) (lf 124805576065060) (lf 139103053766861) (lf 139103053766861)) (node (lf 2089211) (lf 1153006176934510612) (lf 2089211) (lf 2089211))) (node (node (lf 125906229436579) (lf 963882479369502796) (lf 120959432949820) (lf 125906229436579)) (node (lf 12027664485213765386246) (lf 8265105217603160948794) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 134705812644005) (lf 1022425980218163268) (lf 134705812644005) (lf 134705812644005)) (node (lf 3293461) (lf 7305631311597431685142) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 90119) (lf 3293463) (lf 1153009475603660822) (lf 90119)) (node (lf 6641602578041397330052) (lf 1008918475643289676) (lf 120960238354492) (lf 6641602578041397330052)) (node (lf 14430052551) (lf 9371909862027747311674) (lf 14430052551) (lf 14430052551)) (node (lf 8707908163813707907236) (lf 124809469526084) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1384593) (lf 3244369) (lf 122056125906970) (lf 1384593)) (node (lf 97318390292645) (lf 1035953267547095140) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306960629957) (lf 9298167939321234718810) (lf 130306960629957) (lf 130306960629957)) (node (lf 2056395) (lf 140746884055052) (lf 2056395) (lf 2056395))) (node (node (lf 1812111379) (lf 3506557) (lf 7969876233336327274528) (lf 1812111379)) (node (lf 16174686353) (lf 8265105209906579554348) (lf 16174686353) (lf 16174686353)) (node (lf 981902380672499858) (lf 1022407285298987028) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 132506789224625) (lf 6493992582353198022670) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14832328845) (lf 1080959577006932014) (lf 990906278371524646) (lf 14832328845)) (node (lf 1126004372998013082) (lf 8486529190285791756334) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16980353229) (lf 1022435873675477028) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050675347516) (lf 7010483405318030360596) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1335435) (lf 3309863) (lf 1044917583901818902) (lf 1335435)) (node (lf 15503515811) (lf 1144026464598868044) (lf 990910678028714046) (lf 15503515811)) (node (lf 5973352521) (lf 8855473085556978401338) (lf 5973352521) (lf 5973352521)) (node (lf 1071984270166999206) (lf 124809469689944) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 11476787339) (lf 3473755) (lf 1044957169676255258) (lf 11476787339)) (node (lf 34637904994343) (lf 1144040758250029158) (lf 34637904994343) (lf 34637904994343)) (node (lf 16040845521) (lf 9371981940512506298464) (lf 16040845521) (lf 16040845521)) (node (lf 16980517101) (lf 140752387670028) (lf 16980517101) (lf 16980517101))) (node (node (lf 10182836929063844724740) (lf 139646903238663) (lf 1044956070567280672) (lf 10182836929063844724740)) (node (lf 1482805) (lf 8486529189186280128556) (lf 1482805) (lf 1482805)) (node (lf 122610110881943) (lf 1022408384944848918) (lf 122610110881943) (lf 122610110881943)) (node (lf 679987) (lf 122055320600590) (lf 679987) (lf 679987))) (node (node (lf 1812127759) (lf 1008905279020367877) (lf 140749300006960) (lf 1812127759)) (node (lf 17114325179) (lf 8855274923874838855732) (lf 17114325179) (lf 17114325179)) (node (lf 193520556703776) (lf 124806381371440) (lf 193520556703776) (lf 193520556703776)) (node (lf 14093884496544902529086) (lf 7231916391796985692180) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 122887) (lf 3473717) (lf 1153029266813255702) (lf 122887)) (node (lf 15637749927) (lf 1008926172358901850) (lf 990906280519008326) (lf 15637749927)) (node (lf 6107521091) (lf 8855446073854818779212) (lf 6107521091) (lf 6107521091)) (node (lf 128108608659657) (lf 1152999579327774732) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 13758734477) (lf 3424615) (lf 792721499374354464) (lf 13758734477)) (node (lf 131403519221903) (lf 8043564137036567134252) (lf 131403519221903) (lf 131403519221903)) (node (lf 1712209) (lf 1022401787203895308) (lf 1712209) (lf 1712209)) (node (lf 8523735087) (lf 7010438366023221690382) (lf 8523735087) (lf 8523735087))) (node (node (lf 2214797333) (lf 1026915281966759980) (lf 972867685371543588) (lf 2214797333)) (node (lf 134152566751380) (lf 8855247898978539700270) (lf 134152566751380) (lf 134152566751380)) (node (lf 14564384969) (lf 1022431474957811738) (lf 14564384969) (lf 14564384969)) (node (lf 958565) (lf 999906878945787918) (lf 958565) (lf 958565))) (node (node (lf 15100813465) (lf 1144013270325116980) (lf 114354578489400) (lf 15100813465)) (node (lf 17181311136) (lf 8412697181293080428596) (lf 17181311136) (lf 17181311136)) (node (lf 141302345474209) (lf 15235514424) (lf 141302345474209) (lf 141302345474209)) (node (lf 2105585) (lf 8560172037099036901396) (lf 2105585) (lf 2105585)))) (node (node (node (lf 204817) (lf 3547567) (lf 720660606532976666) (lf 204817)) (node (lf 11745452171) (lf 1026943869269082208) (lf 127558248792168) (lf 11745452171)) (node (lf 12249124497688531386436) (lf 9298140915524447191126) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 909387) (lf 1153009474932572172) (lf 909387) (lf 909387))) (node (node (lf 5435957261) (lf 3482023) (lf 140748226232352) (lf 5435957261)) (node (lf 62125695672361) (lf 9371756731943835041836) (lf 62125695672361) (lf 62125695672361)) (node (lf 132506252353741) (lf 140754333827084) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312605488510992432) (lf 7674539167076483022862) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 6107127819) (lf 1144008872412823596) (lf 1044956070835716132) (lf 6107127819)) (node (lf 1405154423310975000) (lf 9298077843139431333934) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 121510733373595) (lf 1022425977802244128) (lf 121510733373595) (lf 121510733373595)) (node (lf 140753864818904) (lf 140752387686414) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 29140078370853) (lf 1035930175722176519) (lf 1044953867785797688) (lf 29140078370853)) (node (lf 125907571876035) (lf 9298239976024551850036) (lf 125907571876035) (lf 125907571876035)) (node (lf 1859779) (lf 17181728828) (lf 1859779) (lf 1859779)) (node (lf 3178765) (lf 7231817313704694988822) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 286731) (lf 3244321) (lf 999890386807996438) (lf 286731)) (node (lf 8412526040113757855876) (lf 1026932871938015239) (lf 122060286918716) (lf 8412526040113757855876)) (node (lf 15503777987) (lf 8855419042361449857082) (lf 15503777987) (lf 15503777987)) (node (lf 65427989127207) (lf 1022431477910601798) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 1646761) (lf 3424597) (lf 120956614311962) (lf 1646761)) (node (lf 130304007577765) (lf 1135032459483644004) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132676) (lf 9371972930014716657754) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 140746884087820) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 3408255) (lf 7674737335355692335136) (lf 10134659219)) (node (lf 3557187619) (lf 9298122878036193493036) (lf 3557187619) (lf 3557187619)) (node (lf 1531272257321074708) (lf 1022424877485293588) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 8892402629997261095088) (lf 1153012773601722382) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14832279693) (lf 1135002772535476270) (lf 1044957170481561638) (lf 14832279693)) (node (lf 68723570860077) (lf 8855473078959908634670) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101321431) (lf 140752723410980) (lf 15101321431) (lf 15101321431)) (node (lf 1711436585663037500) (lf 8560009907512451268628) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 1597603) (lf 3457325) (lf 120956345876502) (lf 1597603)) (node (lf 2751782949) (lf 1008923973335646294) (lf 140752253861950) (lf 2751782949)) (node (lf 14027399367) (lf 9372026955618059157562) (lf 14027399367) (lf 14027399367)) (node (lf 1908841) (lf 127558584336488) (lf 1908841) (lf 1908841))) (node (node (lf 7453250302387237781643) (lf 3375457) (lf 738678303577374752) (lf 7453250302387237781643)) (node (lf 34637770711055) (lf 1135039056553410672) (lf 34637770711055) (lf 34637770711055)) (node (lf 13624729743) (lf 8855473108646722584676) (lf 13624729743) (lf 13624729743)) (node (lf 15906676941) (lf 7010429358823966933006) (lf 15906676941) (lf 15906676941))) (node (node (lf 1237015) (lf 810742494416699399) (lf 1153049058693939232) (lf 1237015)) (node (lf 33538661834773) (lf 8855473077860397006892) (lf 33538661834773) (lf 33538661834773)) (node (lf 122609976533143) (lf 1022431474689376278) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007251) (lf 936826793187835918) (lf 2007251) (lf 2007251))) (node (node (lf 1288063580436119574) (lf 1026919680013271092) (lf 7969876242132420296752) (lf 1288063580436119574)) (node (lf 12819325103) (lf 8043699249423435006004) (lf 12819325103) (lf 12819325103)) (node (lf 123710025212113) (lf 1022431476434206768) (lf 123710025212113) (lf 123710025212113)) (node (lf 1148555359906676926) (lf 936830091722686484) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1171591) (lf 3277113) (lf 999913476552523798) (lf 1171591)) (node (lf 1044931881915957412) (lf 1035947769988956250) (lf 140752253927494) (lf 1044931881915957412)) (node (lf 13758980291) (lf 8855464088253328293964) (lf 13758980291) (lf 13758980291)) (node (lf 15638257833) (lf 5903633720499123699724) (lf 15638257833) (lf 15638257833))) (node (node (lf 3154239499) (lf 3309929) (lf 7969786161343779700768) (lf 3154239499)) (node (lf 105015105872015) (lf 8855220876281263800364) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192777) (lf 124803965452300) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194287) (lf 7969669057857863204878) (lf 16175194287) (lf 16175194287))) (node (node (lf 5972959257) (lf 1035922481221517356) (lf 855774093315112996) (lf 5972959257)) (node (lf 12819259559) (lf 7896044228741662457902) (lf 12819259559) (lf 12819259559)) (node (lf 1008925627905540248) (lf 138003608715290) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2007269) (lf 8560181040999756775438) (lf 2007269) (lf 2007269))) (node (node (lf 2885984291) (lf 918836587625283642) (lf 120959030247480) (lf 2885984291)) (node (lf 13356277955) (lf 8412724202890844700724) (lf 13356277955) (lf 13356277955)) (node (lf 141302345375905) (lf 17181728824) (lf 141302345375905) (lf 141302345375905)) (node (lf 3227907) (lf 1153035863748902932) (lf 3227907) (lf 3227907)))) (node (node (node (lf 598057) (lf 3211591) (lf 7305631313796454940698) (lf 598057)) (node (lf 1417261) (lf 1035951068658057312) (lf 1417261) (lf 1417261)) (node (lf 12249124497688531337228) (lf 9371954913417183887446) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 109412288176133264657432618) (lf 7231862344203410636812) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9731956877) (lf 3424627) (lf 122056528592928) (lf 9731956877)) (node (lf 11216124826914795094032) (lf 8264979109117012951084) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 132506252353681) (lf 1022405085873045518) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577312604388730732592) (lf 6493974567954688507918) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12550627475) (lf 837765197128482862) (lf 999895885439959078) (lf 12550627475)) (node (lf 34638710399003) (lf 9298122879135705120814) (lf 34638710399003) (lf 34638710399003)) (node (lf 9224371956933029675210) (lf 124809469231136) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17181769944) (lf 675621311724306452) (lf 17181769944) (lf 17181769944))) (node (node (lf 88253503491431971867082756) (lf 1080966174210916410) (lf 17181671480) (lf 88253503491431971867082756)) (node (lf 8412634141899923931268) (lf 8043699252721969889338) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731139018789) (lf 1022435875420307518) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293453) (lf 999883789738131478) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138821) (lf 3195173) (lf 990888685111476246) (lf 1138821)) (node (lf 10846892702916925472774) (lf 1080976069681348684) (lf 17181671484) (lf 10846892702916925472774)) (node (lf 1646665) (lf 8486511182484352008250) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798886) (lf 1022435876628267088) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1812045835) (lf 3408215) (lf 999903581216161818) (lf 1812045835)) (node (lf 1062946280693907620) (lf 1080990361923141637) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854107422429315212) (lf 9298239996915272777818) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194605) (lf 990900779068473356) (lf 7584194605) (lf 7584194605))) (node (node (lf 10403111059) (lf 3539327) (lf 990906277968871456) (lf 10403111059)) (node (lf 12550840499) (lf 8855419034664868462636) (lf 12550840499) (lf 12550840499)) (node (lf 1761367) (lf 124809334915092) (lf 1761367) (lf 1761367)) (node (lf 974965) (lf 7969786151448175050766) (lf 974965) (lf 974965))) (node (node (lf 120956615032972) (lf 1144009971924451374) (lf 120958090674224) (lf 120956615032972)) (node (lf 1423205656064065580) (lf 9372026949020989390894) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 17114587355) (lf 1022424878693253158) (lf 17114587355) (lf 17114587355)) (node (lf 1153060609606975708) (lf 7010501419716539875348) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 172037) (lf 3457327) (lf 7674701301061115166742) (lf 172037)) (node (lf 3288670245) (lf 1080981565829988359) (lf 990900782826569796) (lf 3288670245)) (node (lf 14564270277) (lf 8486466156383682871372) (lf 14564270277) (lf 14564270277)) (node (lf 62129454243881) (lf 17181925598) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 9887797121270128132100) (lf 3490145) (lf 999889287967440928) (lf 9887797121270128132100)) (node (lf 91277957943849737030778894) (lf 1144046255808168048) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16040648847) (lf 9372081021903331885156) (lf 16040648847) (lf 16040648847)) (node (lf 15906480301) (lf 8559955861018387841038) (lf 15906480301) (lf 15906480301))) (node (node (lf 14429659287) (lf 918828891043889196) (lf 792723698397610020) (lf 14429659287)) (node (lf 31339638464533) (lf 9372026947921477763116) (lf 31339638464533) (lf 31339638464533)) (node (lf 999917878962077846) (lf 124809469149206) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 1859795) (lf 140747018305550) (lf 1859795) (lf 1859795))) (node (node (lf 6509830169) (lf 1035926879268028468) (lf 8560181059691454447664) (lf 6509830169)) (node (lf 17248542897) (lf 8855355988668131672116) (lf 17248542897) (lf 17248542897)) (node (lf 123710025179297) (lf 138003608895536) (lf 123710025179297) (lf 123710025179297)) (node (lf 17249067249) (lf 936830091722719252) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 57349) (lf 3440955) (lf 1153040261929697302) (lf 57349)) (node (lf 3959808043) (lf 1135026961187028997) (lf 122060556337232) (lf 3959808043)) (node (lf 1794251) (lf 9298194953222417596492) (lf 1794251) (lf 1794251)) (node (lf 16175145161) (lf 1153006176397639692) (lf 16175145161) (lf 16175145161))) (node (node (lf 783705509597364358) (lf 3441003) (lf 1153018272367902752) (lf 783705509597364358)) (node (lf 8781505959783715651750) (lf 7527082324569524437036) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027432137) (lf 1130511268005314572) (lf 14027432137) (lf 14027432137)) (node (lf 2089199) (lf 1153003977508569102) (lf 2089199) (lf 2089199))) (node (node (lf 14563877015) (lf 1080958477629521964) (lf 122056797028388) (lf 14563877015)) (node (lf 12752142502) (lf 8486340039101441851438) (lf 12752142502) (lf 12752142502)) (node (lf 1558312547386998810) (lf 1022407286104293408) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 16443547829) (lf 8560226076996030562318) (lf 16443547829) (lf 16443547829))) (node (node (lf 12013838499) (lf 1008908577555300357) (lf 120959432949816) (lf 12013838499)) (node (lf 14161600707) (lf 9371954894725486215220) (lf 14161600707) (lf 14161600707)) (node (lf 9445746397715736690848) (lf 124808529051708) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3514795) (lf 1044957169273602068) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1253511) (lf 3342663) (lf 8560009910810986151962) (lf 1253511)) (node (lf 33538393350181) (lf 1135030259721961477) (lf 33538393350181) (lf 33538393350181)) (node (lf 112713566560397) (lf 9371972927815693402198) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941707) (lf 990883186882166796) (lf 1941707) (lf 1941707))) (node (node (lf 10805715085) (lf 3449251) (lf 7305766425083811184672) (lf 10805715085)) (node (lf 11879702697) (lf 9297996777246626889772) (lf 11879702697) (lf 11879702697)) (node (lf 745555) (lf 1022425976594284558) (lf 745555) (lf 745555)) (node (lf 132507191877809) (lf 7231844330904412749838) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14698373275) (lf 963865986695086126) (lf 120957419585574) (lf 14698373275)) (node (lf 94905178124558541550600218) (lf 8855419035764380090414) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956382669815962) (lf 140754333990944) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007707) (lf 8559964871516177481748) (lf 1007707) (lf 1007707))) (node (node (lf 125905424130211) (lf 1135009369739460666) (lf 972881979022753852) (lf 125905424130211)) (node (lf 1630279) (lf 9298077849736501100602) (lf 1630279) (lf 1630279)) (node (lf 107598678076771388835266596) (lf 138003609010238) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195157) (lf 720658407778156566) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204359) (lf 3162407) (lf 855766396733685782) (lf 1204359)) (node (lf 11342766243) (lf 1135019265344110668) (lf 1153029269497610302) (lf 11342766243)) (node (lf 7047028807) (lf 8486529196882861523002) (lf 7047028807) (lf 7047028807)) (node (lf 131407277777063) (lf 1044959922079203408) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10403029131) (lf 3277145) (lf 1153035864151556122) (lf 10403029131)) (node (lf 1062946280693858444) (lf 1135033558861054054) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027415695) (lf 9298185957018279116896) (lf 14027415695) (lf 14027415695)) (node (lf 8389501005) (lf 1153040261258608652) (lf 8389501005) (lf 8389501005))) (node (node (lf 14161240211) (lf 131950321729543) (lf 990910676015448096) (lf 14161240211)) (node (lf 1466531) (lf 8486511174787770613804) (lf 1466531) (lf 1466531)) (node (lf 12618104419557713788950) (lf 140752723279892) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 974931) (lf 1153018271159943182) (lf 974931) (lf 974931))) (node (node (lf 4228128795) (lf 963869285229969460) (lf 855780690384879664) (lf 4228128795)) (node (lf 8523341883) (lf 8043618184630142189620) (lf 8523341883) (lf 8523341883)) (node (lf 53332287299617) (lf 124809469280294) (lf 53332287299617) (lf 53332287299617)) (node (lf 1720444884832141422) (lf 1153011674492731412) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1220741) (lf 3309873) (lf 8560145016600784257046) (lf 1220741)) (node (lf 7046832169) (lf 1135024762902249558) (lf 990910678431367236) (lf 7046832169)) (node (lf 15638143177) (lf 8855419052257054507084) (lf 15638143177) (lf 15638143177)) (node (lf 13282160193960348811304) (lf 639588116927201292) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 13758472331) (lf 3424613) (lf 990883188224344096) (lf 13758472331)) (node (lf 105015240155303) (lf 1144052852877934716) (lf 105015240155303) (lf 105015240155303)) (node (lf 1071971074081079438) (lf 9372081028500401651824) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 8523751535) (lf 6124994650483552600078) (lf 8523751535) (lf 8523751535))) (node (node (lf 1677910037) (lf 981879285827190828) (lf 1153018272636338212) (lf 1677910037)) (node (lf 99517816152213) (lf 8043591159733843034158) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510288969) (lf 1022405086678351898) (lf 6510288969) (lf 6510288969)) (node (lf 2007157) (lf 8560145012202737745934) (lf 2007157) (lf 2007157))) (node (node (lf 15100813465) (lf 1135006071070359604) (lf 122060556075056) (lf 15100813465)) (node (lf 17181425840) (lf 8265105214304626065460) (lf 17181425840) (lf 17181425840)) (node (lf 141302345474265) (lf 16844816440) (lf 141302345474265) (lf 141302345474265)) (node (lf 2105597) (lf 7969849205141493235732) (lf 2105597) (lf 2105597)))) (node (node (node (lf 598023) (lf 3195197) (lf 1044957169407819798) (lf 598023)) (node (lf 12550774955) (lf 1144034160575987717) (lf 122060556402776) (lf 12550774955)) (node (lf 1679437) (lf 9372081008709192351820) (lf 1679437) (lf 1679437)) (node (lf 893027) (lf 7010483400919983849484) (lf 893027) (lf 893027))) (node (node (lf 3288473615) (lf 3375473) (lf 936836688792453152) (lf 3288473615)) (node (lf 8781505959233624260750) (lf 8412526040109193527340) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16175079633) (lf 124809469067276) (lf 16175079633) (lf 16175079633)) (node (lf 62129856913489) (lf 693632411967373326) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1269787) (lf 1135001673158066220) (lf 1153025969217847332) (lf 1269787)) (node (lf 104465551376534) (lf 7896125293534955274286) (lf 104465551376534) (lf 104465551376534)) (node (lf 122610379350219) (lf 124805307662368) (lf 122610379350219) (lf 122610379350219)) (node (lf 17248985321) (lf 122060555796494) (lf 17248985321) (lf 17248985321))) (node (node (lf 8338730055520019054755) (lf 1026922978548154426) (lf 120960238354488) (lf 8338730055520019054755)) (node (lf 5167980613) (lf 9371972909123995729972) (lf 5167980613) (lf 5167980613)) (node (lf 811075) (lf 16846143548) (lf 811075) (lf 811075)) (node (lf 3227913) (lf 6493947550754970746902) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1253509) (lf 3457357) (lf 1153012774407028762) (lf 1253509)) (node (lf 90673421238059478307651620) (lf 1144037459580928096) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724033677) (lf 9372026971011221946454) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958091) (lf 990888684440387596) (lf 1958091) (lf 1958091))) (node (node (lf 14027071633) (lf 3391869) (lf 999903581618815008) (lf 14027071633)) (node (lf 11879686289) (lf 8412634126500250615852) (lf 11879686289) (lf 11879686289)) (node (lf 14430134467) (lf 1044959917650018318) (lf 14430134467) (lf 14430134467)) (node (lf 141303419347121) (lf 990879888481452046) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10805797005) (lf 1035923578652311557) (lf 140748628918310) (lf 10805797005)) (node (lf 105015911276699) (lf 8486511175887282241582) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832853197) (lf 124805576097828) (lf 14832853197) (lf 14832853197)) (node (lf 2056411) (lf 6051252713483388846100) (lf 2056411) (lf 2056411))) (node (node (lf 99517413531813) (lf 963882479503720524) (lf 122058944577596) (lf 99517413531813)) (node (lf 12027736542807803314182) (lf 8412679170193105797178) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 128108474179749) (lf 1022431477776384068) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162391) (lf 7674566193072293806102) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 155655) (lf 3490079) (lf 990882088041611286) (lf 155655)) (node (lf 8412490009117514285188) (lf 1008918473160097799) (lf 122059749982268) (lf 8412490009117514285188)) (node (lf 15503794375) (lf 8265123232001670463546) (lf 15503794375) (lf 15503794375)) (node (lf 9003056068993060733092) (lf 1044959921273897028) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1646737) (lf 3260753) (lf 140747823579162) (lf 1646737)) (node (lf 97318390292621) (lf 1080989263820882020) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793800333) (lf 9371954915616207143002) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056363) (lf 855760899175579660) (lf 2056363) (lf 2056363))) (node (node (lf 3422724115) (lf 3539325) (lf 990899680899006496) (lf 3422724115)) (node (lf 8855234388183685070992) (lf 8412679162496524402732) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5973368901) (lf 1022413882368851988) (lf 5973368901) (lf 5973368901)) (node (lf 141303419117745) (lf 738668408241160206) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10805747853) (lf 1080959575597105159) (lf 8560262118987189125158) (lf 10805747853)) (node (lf 1126002723126591642) (lf 8855464071760653877294) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1135030266232520908) (lf 124809335046180) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1711436586065756220) (lf 7674566191972782178324) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 1597579) (lf 3326247) (lf 140747555143702) (lf 1597579)) (node (lf 15503581351) (lf 981902375437156438) (lf 999917877283455038) (lf 15503581351)) (node (lf 7047094345) (lf 9298194943326812946490) (lf 7047094345) (lf 7047094345)) (node (lf 8781695141208057757862) (lf 140754334449752) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 13624270987) (lf 3490139) (lf 140752387784730) (lf 13624270987)) (node (lf 26941189316623) (lf 1135039055815114757) (lf 26941189316623) (lf 26941189316623)) (node (lf 14966988943) (lf 9298240000213807661152) (lf 14966988943) (lf 14966988943)) (node (lf 16175177933) (lf 5534689832924518449166) (lf 16175177933) (lf 16175177933))) (node (node (lf 12147925139) (lf 783720902088310828) (lf 140752253616160) (lf 12147925139)) (node (lf 33538930286643) (lf 8855464070661142249516) (lf 33538930286643) (lf 33538930286643)) (node (lf 119311441649815) (lf 124804636540950) (lf 119311441649815) (lf 119311441649815)) (node (lf 111830139851395718072385586) (lf 1044913185855307790) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 4228079639) (lf 1008905281503756340) (lf 990896383437815856) (lf 4228079639)) (node (lf 1564847) (lf 9297996781644673400884) (lf 1564847) (lf 1564847)) (node (lf 1585320401054597152) (lf 124806381404208) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 141304358756543) (lf 999895884231999508) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 188423) (lf 3178809) (lf 990900779739562006) (lf 188423)) (node (lf 11879653541) (lf 1026940570734198874) (lf 1153040265150922822) (lf 11879653541)) (node (lf 6107521035) (lf 9298167931624653324364) (lf 6107521035) (lf 6107521035)) (node (lf 16175145191) (lf 6051198665889813790732) (lf 16175145191) (lf 16175145191))) (node (node (lf 7527046280383705464964) (lf 3457383) (lf 7010555469509138186272) (lf 7527046280383705464964)) (node (lf 105015105904807) (lf 8264925065921484406828) (lf 105015105904807) (lf 105015105904807)) (node (lf 62127843418185) (lf 1022405085738827788) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194343) (lf 7231799294908138962958) (lf 16175194343) (lf 16175194343))) (node (node (lf 3825410069) (lf 1026915279751708679) (lf 120957285367844) (lf 3825410069)) (node (lf 1098977826827436180) (lf 9297969756748374245422) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14564384921) (lf 1022435873004388378) (lf 14564384921) (lf 14564384921)) (node (lf 7852564533) (lf 8560172033800502018062) (lf 7852564533) (lf 7852564533))) (node (node (lf 15100813457) (lf 1144013269854748679) (lf 14764441656) (lf 15100813457)) (node (lf 1597507) (lf 8855419039062914973748) (lf 1597507) (lf 1597507)) (node (lf 141302345441489) (lf 15235530808) (lf 141302345441489) (lf 141302345441489)) (node (lf 2105569) (lf 1153029266679037972) (lf 2105569) (lf 2105569)))) (node (node (node (lf 335889) (lf 3178821) (lf 720660606801412122) (lf 335889)) (node (lf 12550758563) (lf 1026943869403299936) (lf 17181688028) (lf 12550758563)) (node (lf 12248998395249496195084) (lf 9371927891819419615318) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 909355) (lf 6493992581253686394892) (lf 909355) (lf 909355))) (node (node (lf 3288604689) (lf 3506545) (lf 855771894291857440) (lf 3288604689)) (node (lf 62125695672337) (lf 7527109346167288709164) (lf 62125695672337) (lf 62125695672337)) (node (lf 123709085556881) (lf 1022398488803180558) (lf 123709085556881) (lf 123709085556881)) (node (lf 111225344864161882050265136) (lf 990876589946519566) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 6107389979) (lf 810743599364210734) (lf 140752253648932) (lf 6107389979)) (node (lf 171527639466008) (lf 9371864819434403758126) (lf 171527639466008) (lf 171527639466008)) (node (lf 122610245066955) (lf 1022431475360464928) (lf 122610245066955) (lf 122610245066955)) (node (lf 17181868264) (lf 1153049057485979662) (lf 17181868264) (lf 17181868264))) (node (node (lf 55528357437477) (lf 1035930177937129530) (lf 140751984590904) (lf 55528357437477)) (node (lf 125907840311491) (lf 9372026952319524274228) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859747) (lf 17181925436) (lf 1859747) (lf 1859747)) (node (lf 3195149) (lf 7305604289999667413014) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 286739) (lf 3359011) (lf 1153012774138593302) (lf 286739)) (node (lf 1368103) (lf 1035940071326973957) (lf 140751984590908) (lf 1368103)) (node (lf 127008023044291) (lf 9298140900131284402234) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273252903) (lf 1022435875957178438) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7379454317793767374980) (lf 3473749) (lf 122056125939738) (lf 7379454317793767374980)) (node (lf 130304007577741) (lf 1144039658134208517) (lf 130304007577741) (lf 130304007577741)) (node (lf 8117504253868195217548) (lf 8855473103149164445786) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584194661) (lf 7969849200743446724620) (lf 7584194661) (lf 7584194661))) (node (node (lf 10403094675) (lf 3441023) (lf 999907979665391648) (lf 10403094675)) (node (lf 3557187603) (lf 9371909854331165917228) (lf 3557187603) (lf 3557187603)) (node (lf 1531287650886631444) (lf 1130511268542185492) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 9445818464107209818288) (lf 792711603501269006) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 87971266199692) (lf 1135002771930857479) (lf 140752387883046) (lf 87971266199692)) (node (lf 68723570810925) (lf 9298194936729743179822) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202833862871) (lf 140754334023716) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224719069) (lf 1153009475469443092) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 7158066364012550996100) (lf 3522861) (lf 122055857504278) (lf 7158066364012550996100)) (node (lf 3288670247) (lf 1035945568885194757) (lf 140752388079678) (lf 3288670247)) (node (lf 14564270279) (lf 9372080998813587701818) (lf 14564270279) (lf 14564270279)) (node (lf 62129454243941) (lf 17181728988) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1155085) (lf 3408225) (lf 738678303845810208) (lf 1155085)) (node (lf 61026049777679) (lf 1144046255204073477) (lf 61026049777679) (lf 61026049777679)) (node (lf 14966939791) (lf 9298194966416557129828) (lf 14966939791) (lf 14966939791)) (node (lf 15906676909) (lf 7674512145478718750734) (lf 15906676909) (lf 15906676909))) (node (node (lf 5838675991) (lf 837764097616855084) (lf 747687702123823140) (lf 5838675991)) (node (lf 29140480991253) (lf 9298194935630231552044) (lf 29140480991253) (lf 29140480991253)) (node (lf 999917878962176198) (lf 1022435872735952918) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 2007219) (lf 120955809005582) (lf 2007219) (lf 2007219))) (node (node (lf 1288063580436119566) (lf 1026919677798285319) (lf 8560172052492199690288) (lf 1288063580436119566)) (node (lf 17114325179) (lf 8265060178308352278580) (lf 17114325179) (lf 17114325179)) (node (lf 141302345490653) (lf 1022435874480783408) (lf 141302345490653) (lf 141302345490653)) (node (lf 17249067261) (lf 120956211626004) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1237127) (lf 3309881) (lf 8560226081394077073430) (lf 1237127)) (node (lf 1400875) (lf 1035947770123173978) (lf 140752388145222) (lf 1400875)) (node (lf 14698520779) (lf 9298185946023162839116) (lf 14698520779) (lf 14698520779)) (node (lf 16175145189) (lf 675616913677795340) (lf 16175145189) (lf 16175145189))) (node (node (lf 9961448974183116652550) (lf 3342697) (lf 990888685782564896) (lf 9961448974183116652550)) (node (lf 131403384938639) (lf 9297942734051098345516) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192721) (lf 124803965485068) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114718439) (lf 990874390923231246) (lf 17114718439) (lf 17114718439))) (node (node (lf 5973155865) (lf 1035922479140667399) (lf 882795691481989156) (lf 5973155865)) (node (lf 12819259543) (lf 8043618181331607306286) (lf 12819259543) (lf 12819259543)) (node (lf 1794139) (lf 1044959918455324698) (lf 1794139) (lf 1794139)) (node (lf 2007221) (lf 1153030365788028942) (lf 2007221) (lf 2007221))) (node (node (lf 87650737709102135901454371) (lf 963872583764852794) (lf 122058541875256) (lf 87650737709102135901454371)) (node (lf 13624713411) (lf 8486511179185817124916) (lf 13624713411) (lf 13624713411)) (node (lf 8302034753247350751392) (lf 17181925432) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3293443) (lf 1153040261795479572) (lf 3293443) (lf 3293443)))) (node (node (node (lf 79791760605869320014184452) (lf 3227975) (lf 7674566195271317061658) (lf 79791760605869320014184452)) (node (lf 33538124898341) (lf 1080987063388209157) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912724082885) (lf 8486529212276024311894) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958125) (lf 7674584201973245181964) (lf 1958125) (lf 1958125))) (node (node (lf 10805715087) (lf 3506547) (lf 1044923081459990560) (lf 10805715087)) (node (lf 11216124826914660876304) (lf 8412553061706957799468) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8855446076609772716176) (lf 1022408384407977998) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507192074449) (lf 720654009463209998) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14698111123) (lf 837765192095219719) (lf 8560081975002093977638) (lf 14698111123)) (node (lf 34638576050203) (lf 9371909855430677545006) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956933029675162) (lf 138003608764448) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056315) (lf 7010438369321756573716) (lf 2056315) (lf 2056315))) (node (node (lf 88255274378863047984037892) (lf 1135009369000722437) (lf 17181687864) (lf 88255274378863047984037892)) (node (lf 1026930679425286276) (lf 8412634134196832010298) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 107598678076773038304280644) (lf 124809335259198) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326221) (lf 1153006177068728342) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 999895884366217238) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 1080976068271767559) (lf 127558247841852) (lf 88859811084653856798556166)) (node (lf 4899528773) (lf 8855446063959214129210) (lf 4899528773) (lf 4899528773)) (node (lf 108202919607636519910162470) (lf 124809335406672) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 2885787659) (lf 3424599) (lf 1153025968546758682) (lf 2885787659)) (node (lf 8707655931444491223180) (lf 1080990363332509798) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898083468) (lf 9372026973210245202010) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389501029) (lf 1153030365653811212) (lf 8389501029) (lf 8389501029))) (node (node (lf 12013723795) (lf 95666437472263) (lf 999913477223612448) (lf 12013723795)) (node (lf 12148170915) (lf 9298140892434703007788) (lf 12148170915) (lf 12148170915)) (node (lf 48934106488855) (lf 124809469132820) (lf 48934106488855) (lf 48934106488855)) (node (lf 958547) (lf 990888684574605326) (lf 958547) (lf 958547))) (node (node (lf 120957017686156) (lf 837768495663366196) (lf 122057602302000) (lf 120957017686156)) (node (lf 1564735) (lf 9372080992216517935150) (lf 1564735) (lf 1564735)) (node (lf 17114587351) (lf 1022425978204897318) (lf 17114587351) (lf 17114587351)) (node (lf 1153060609606910172) (lf 7231862348601457147924) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 303109) (lf 3178801) (lf 7969849206241004863510) (lf 303109)) (node (lf 3825541157) (lf 1080981567373705302) (lf 8560181070686570725444) (lf 3825541157)) (node (lf 15638012101) (lf 8855401037858544992332) (lf 15638012101) (lf 15638012101)) (node (lf 62129454227529) (lf 5903597691702104670220) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 9887797121270329483268) (lf 3514795) (lf 1153011675298037792) (lf 9887797121270329483268)) (node (lf 97318524510375) (lf 1144052852273938437) (lf 97318524510375) (lf 97318524510375)) (node (lf 16040845455) (lf 9298240003512342544486) (lf 16040845455) (lf 16040845455)) (node (lf 9298240007367613317292) (lf 1153002877996924942) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14429642899) (lf 963864887183458348) (lf 7010555471708161441828) (lf 14429642899)) (node (lf 33538661720085) (lf 9372080991117006307372) (lf 33538661720085) (lf 33538661720085)) (node (lf 999917328870719638) (lf 138003608682518) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1859763) (lf 7674701296663068655630) (lf 1859763) (lf 1859763))) (node (node (lf 6509830161) (lf 1035926877187244039) (lf 990906279042613296) (lf 6509830161)) (node (lf 17248542881) (lf 9298077846437966217268) (lf 17248542881) (lf 17248542881)) (node (lf 141302345490641) (lf 1044959919931719728) (lf 141302345490641) (lf 141302345490641)) (node (lf 17249067233) (lf 120956211658772) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 139271) (lf 3473723) (lf 122060555862038) (lf 139271)) (node (lf 3959775243) (lf 1135026961791287386) (lf 1044956073788506192) (lf 3959775243)) (node (lf 1663115) (lf 9371981929517390020684) (lf 1663115) (lf 1663115)) (node (lf 16175145129) (lf 6051252709085342334988) (lf 16175145129) (lf 16175145129))) (node (node (lf 1187857) (lf 3457387) (lf 87964957212704) (lf 1187857)) (node (lf 8781442908838841073806) (lf 7896017206044386557996) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15101206733) (lf 1022431474018287628) (lf 15101206733) (lf 15101206733)) (node (lf 17114718383) (lf 5903651735997144842254) (lf 17114718383) (lf 17114718383))) (node (node (lf 14563877013) (lf 1135001672419213317) (lf 1044925280483246116) (lf 14563877013)) (node (lf 12752142486) (lf 8855274920576303972398) (lf 12752142486) (lf 12752142486)) (node (lf 12765696388194831515674) (lf 1022408385615937568) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 8523800679) (lf 1153035863346249742) (lf 8523800679) (lf 8523800679))) (node (node (lf 11476983971) (lf 1008908580038639674) (lf 140750642249784) (lf 11476983971)) (node (lf 8338874188302428700867) (lf 8486529193584326639668) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9445746396616225063072) (lf 124809065988156) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3383707) (lf 140752387735572) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1384583) (lf 3195211) (lf 1153009475872096282) (lf 1384583)) (node (lf 26941055082509) (lf 1135030260326170720) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793849485) (lf 8855473100950141190230) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941675) (lf 1153012773467504652) (lf 1941675) (lf 1941675))) (node (node (lf 11879456909) (lf 3187075) (lf 7674701306558673305632) (lf 11879456909)) (node (lf 11879702673) (lf 9371783753541599313964) (lf 11879702673) (lf 11879702673)) (node (lf 6107619411) (lf 1022431474152505358) (lf 6107619411) (lf 6107619411)) (node (lf 132507057856721) (lf 7305631307199385174030) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 120409073868947) (lf 981880385338818606) (lf 1044926379994841126) (lf 120409073868947)) (node (lf 94905178115550791936065562) (lf 9298140893534214635566) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123709890977997) (lf 1022408385884373028) (lf 123709890977997) (lf 123709890977997)) (node (lf 1007675) (lf 1153003977911222292) (lf 1007675) (lf 1007675))) (node (node (lf 99517413499043) (lf 1144016568860000314) (lf 122058541875260) (lf 99517413499043)) (node (lf 56630687899719) (lf 9371864826031473524794) (lf 56630687899719) (lf 56630687899719)) (node (lf 130307766132933) (lf 1044959920871243838) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227925) (lf 7010483406417541988374) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1335431) (lf 3211559) (lf 936831191234314262) (lf 1335431)) (node (lf 11745435815) (lf 1144026463994478597) (lf 1153030369009254462) (lf 11745435815)) (node (lf 5436416069) (lf 8855464078357723643962) (lf 5436416069) (lf 5436416069)) (node (lf 128108608413863) (lf 140752723771472) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11476770955) (lf 3359067) (lf 1153040262198132762) (lf 11476770955)) (node (lf 1433647) (lf 1135033558995271782) (lf 1433647) (lf 1433647)) (node (lf 14966988999) (lf 9371972933313251541088) (lf 14966988999) (lf 14966988999)) (node (lf 8389500973) (lf 122060555780108) (lf 8389500973) (lf 8389500973))) (node (node (lf 7748434236364146507923) (lf 138547525812229) (lf 999917875270189088) (lf 7748434236364146507923)) (node (lf 1466515) (lf 8855446056262632734764) (lf 1466515) (lf 1466515)) (node (lf 119311441748167) (lf 140754333892628) (lf 119311441748167) (lf 119311441748167)) (node (lf 974899) (lf 855761998687174670) (lf 974899) (lf 974899))) (node (node (lf 2214780943) (lf 963869285364187188) (lf 882802288551755824) (lf 2214780943)) (node (lf 8523341871) (lf 8264979113515059462196) (lf 8523341871) (lf 8523341871)) (node (lf 193520556769360) (lf 138003608813606) (lf 193520556769360) (lf 193520556769360)) (node (lf 14093884496544902529086) (lf 1153012774004375572) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1351813) (lf 3326257) (lf 1153025968278323222) (lf 1351813)) (node (lf 7046897705) (lf 1144031962157006934) (lf 122060556238916) (lf 7046897705)) (node (lf 8560262142083443769540) (lf 9298140910026889052236) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13282160193960214593576) (lf 7674485122781442850828) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 112711552835723) (lf 3457381) (lf 999890387479085088) (lf 112711552835723)) (node (lf 97318524477583) (lf 6641611587432091074604) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071978771065159822) (lf 1022395190134030348) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7584210991) (lf 6493929531958414721038) (lf 7584210991) (lf 7584210991))) (node (node (lf 2214797335) (lf 1008900880973791237) (lf 90163980468260) (lf 2214797335)) (node (lf 134702322458773) (lf 8264952088618760306734) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288921) (lf 1022413882771505178) (lf 6510288921) (lf 6510288921)) (node (lf 8389566565) (lf 1153025967741452302) (lf 8389566565) (lf 8389566565))) (node (node (lf 1319057) (lf 1135006070465789959) (lf 140752253747248) (lf 1319057)) (node (lf 17181425824) (lf 9298122882434240004148) (lf 17181425824) (lf 17181425824)) (node (lf 123709890961569) (lf 124807723647032) (lf 123709890961569) (lf 123709890961569)) (node (lf 17249050865) (lf 999903580813508628) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 139269) (lf 3244349) (lf 140752387751958) (lf 139269)) (node (lf 11611234443) (lf 1144034161046044762) (lf 1044956074325377112) (lf 11611234443)) (node (lf 44535388921869) (lf 8412697199984778100822) (lf 44535388921869) (lf 44535388921869)) (node (lf 893003) (lf 7674566187574735667212) (lf 893003) (lf 893003))) (node (node (lf 5435957263) (lf 3408241) (lf 120957016932384) (lf 5435957263)) (node (lf 1450033) (lf 8486313016404165951532) (lf 1450033) (lf 1450033)) (node (lf 15101206673) (lf 138003608600588) (lf 15101206673) (lf 15101206673)) (node (lf 62129722499121) (lf 7010456380421731205134) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3959644179) (lf 1144008871808172037) (lf 7674728330355460833316) (lf 3959644179)) (node (lf 1405154423310975000) (lf 8043699246124900122670) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 122610379350171) (lf 855771896774901792) (lf 122610379350171) (lf 122610379350171)) (node (lf 17248985305) (lf 1044956069359321102) (lf 17248985305) (lf 17248985305))) (node (node (lf 1351717) (lf 1026922978682372154) (lf 140751447654456) (lf 1351717)) (node (lf 6778593349) (lf 8855473082258443518004) (lf 6778593349) (lf 6778593349)) (node (lf 811043) (lf 127558583386172) (lf 811043) (lf 811043)) (node (lf 3260681) (lf 693636809745448982) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1384581) (lf 3490125) (lf 7010555466210603302938) (lf 1384581)) (node (lf 90673421184014633310388236) (lf 1144037459110920199) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130306960662733) (lf 9372081014206750490710) (lf 130306960662733) (lf 130306960662733)) (node (lf 1958059) (lf 999895883695128588) (lf 1958059) (lf 1958059))) (node (node (lf 14027202705) (lf 3416479) (lf 8560145022098342395936) (lf 14027202705)) (node (lf 16174686381) (lf 8855355984270085161004) (lf 16174686381) (lf 16174686381)) (node (lf 14430134419) (lf 140752723230734) (lf 14430134419) (lf 14430134419)) (node (lf 132507057660081) (lf 999887087736193038) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14832378011) (lf 1035923580733145134) (lf 1153025969352065062) (lf 14832378011)) (node (lf 105015911211163) (lf 8855446057362144362542) (lf 105015911211163) (lf 105015911211163)) (node (lf 16980353243) (lf 1022424878559035428) (lf 16980353243) (lf 16980353243)) (node (lf 2056379) (lf 6493974571253223391252) (lf 2056379) (lf 2056379))) (node (node (lf 125905692598437) (lf 981896877879017548) (lf 1044942872669356092) (lf 125905692598437)) (node (lf 98531217821732469624815622) (lf 8486466146488078221370) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130307497435301) (lf 1022435875822960708) (lf 130307497435301) (lf 130307497435301)) (node (lf 3211543) (lf 990879889018322966) (lf 3211543) (lf 3211543)))))) (node (node (node (node (node (lf 286727) (lf 3522847) (lf 999889287296352278) (lf 286727)) (node (lf 8412526037914533249156) (lf 1008918475777507404) (lf 140751447654460) (lf 8412526037914533249156)) (node (lf 127008023060679) (lf 8412697184591615311930) (lf 127008023060679) (lf 127008023060679)) (node (lf 9003074083391570215076) (lf 140752723673156) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1384601) (lf 3342673) (lf 882790193923850266) (lf 1384601)) (node (lf 95119232770189) (lf 1080989262411497479) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886822541) (lf 8855464095949909688410) (lf 130305886822541) (lf 130305886822541)) (node (lf 1663147) (lf 120955674787852) (lf 1663147) (lf 1663147))) (node (node (lf 5570207763) (lf 3359103) (lf 999906880153747488) (lf 5570207763)) (node (lf 1466419) (lf 8486466138791496826924) (lf 1466419) (lf 1466419)) (node (lf 5973254165) (lf 124804502323220) (lf 5973254165) (lf 5973254165)) (node (lf 9445818464107210014928) (lf 1153011674090078222) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14832378005) (lf 1080959577141149742) (lf 1153040263003439142) (lf 14832378005)) (node (lf 33539064504365) (lf 9298185929530488422446) (lf 33539064504365) (lf 33539064504365)) (node (lf 123710025195735) (lf 124809469263908) (lf 123710025195735) (lf 123710025195735)) (node (lf 1711436586065690684) (lf 990879888884105236) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 1335443) (lf 3375405) (lf 855766396733718550) (lf 1335443)) (node (lf 8486285992611741450374) (lf 981902375571374166) (lf 1153040264614051902) (lf 8486285992611741450374)) (node (lf 7047159881) (lf 9371981919621785370682) (lf 7047159881) (lf 7047159881)) (node (lf 1044962122311188646) (lf 15235530972) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 11476885643) (lf 3539291) (lf 1153049058291286042) (lf 11476885643)) (node (lf 34637904994319) (lf 1135039056419192944) (lf 34637904994319) (lf 34637904994319)) (node (lf 16040730767) (lf 9372026976508780085344) (lf 16040730767) (lf 16040730767)) (node (lf 16175177901) (lf 5682263785514463297550) (lf 16175177901) (lf 16175177901))) (node (node (lf 12147957909) (lf 783720902222528556) (lf 1044957170078908448) (lf 12147957909)) (node (lf 31339638579237) (lf 9298185928430976794668) (lf 31339638579237) (lf 31339638579237)) (node (lf 122609976631447) (lf 1022424877619511318) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056437) (lf 140747018272782) (lf 2056437) (lf 2056437))) (node (node (lf 4228079631) (lf 1008905279020367879) (lf 1153025970023153712) (lf 4228079631)) (node (lf 2089151) (lf 9371783757939645825076) (lf 2089151) (lf 2089151)) (node (lf 1585320401054597152) (lf 855780692867924016) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 1153061709118554334) (lf 1153018271562596372) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 319495) (lf 3211577) (lf 999907978994302998) (lf 319495)) (node (lf 15637749925) (lf 1026940570868416602) (lf 122060556255302) (lf 15637749925)) (node (lf 12175256454401242972170) (lf 9371954907919625748556) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 132506789404873) (lf 6493920523659648335884) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1171471) (lf 3178857) (lf 7231916398394055458848) (lf 1171471)) (node (lf 96218744414351) (lf 8412499018511429255212) (lf 96218744414351) (lf 96218744414351)) (node (lf 62128917192781) (lf 1022407284762116108) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114734831) (lf 7305586271203111387150) (lf 17114734831) (lf 17114734831))) (node (node (lf 5972893717) (lf 1026915282100977708) (lf 1044925280483213348) (lf 5972893717)) (node (lf 1098977826827436180) (lf 9371756733043346669614) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101272265) (lf 124809334964250) (lf 15101272265) (lf 15101272265)) (node (lf 958517) (lf 1153029266276384782) (lf 958517) (lf 958517))) (node (node (lf 1335331) (lf 1144013270459334708) (lf 17180360760) (lf 1335331)) (node (lf 4765294659) (lf 9298140896832749518900) (lf 4765294659) (lf 4765294659)) (node (lf 123709622460577) (lf 16846143544) (lf 123709622460577) (lf 123709622460577)) (node (lf 17248952545) (lf 1153030366190682132) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 598033) (lf 3342661) (lf 7010483408616565243930) (lf 598033)) (node (lf 12550758539) (lf 1035951066443415557) (lf 140753059414120) (lf 12550758539)) (node (lf 12249124497688531386380) (lf 8412724221582542372950) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 811051) (lf 738667308729532428) (lf 811051) (lf 811051))) (node (node (lf 5436088337) (lf 3359091) (lf 936836688792485920) (lf 5436088337)) (node (lf 11215841098488869093392) (lf 7896044227642150830124) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 132505178579089) (lf 1022399588314824718) (lf 132505178579089) (lf 132505178579089)) (node (lf 13577312605488510795824) (lf 999883789201260558) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 50031738707987) (lf 810743599498428462) (lf 140752387866660) (lf 50031738707987)) (node (lf 1405154423310975000) (lf 8043744282121173909550) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 122610245066907) (lf 1022435873407041568) (lf 122610245066907) (lf 122610245066907)) (node (lf 17181868248) (lf 5682272796012252938260) (lf 17181868248) (lf 17181868248))) (node (node (lf 55528894308389) (lf 1080966174076698682) (lf 14899970104) (lf 55528894308389)) (node (lf 125907840344261) (lf 9372080995515052818484) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 1022424880303865918) (lf 1876069) (lf 1876069)) (node (lf 3244301) (lf 7674539171474529533974) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 548883) (lf 3457315) (lf 792716001547780118) (lf 548883)) (node (lf 56628003282983) (lf 1035940073407561804) (lf 14899970108) (lf 56628003282983)) (node (lf 15503909063) (lf 9371927876426256826426) (lf 15503909063) (lf 15503909063)) (node (lf 65427854647335) (lf 1044959921408114758) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1138699) (lf 3490133) (lf 140747823611930) (lf 1138699)) (node (lf 130303739076749) (lf 1144039658604183652) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707800064226900869260) (lf 9298194960918998990938) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389533805) (lf 1153025967607234572) (lf 8389533805) (lf 8389533805))) (node (node (lf 12013707411) (lf 3473791) (lf 1153030366995988512) (lf 12013707411)) (node (lf 3959840803) (lf 8265123224305089069100) (lf 3959840803) (lf 3959840803)) (node (lf 1531287650483863572) (lf 1022431474555158548) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 9445818464106941382832) (lf 792711603769704462) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 120957017735316) (lf 1135002772669693998) (lf 1153049059096592422) (lf 120957017735316)) (node (lf 1423171021246464044) (lf 9371981913024715604014) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 17114603743) (lf 1022413883576811558) (lf 17114603743) (lf 17114603743)) (node (lf 9445872513900345131228) (lf 6493992585651732906004) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1089541) (lf 3359023) (lf 1044917583901851670) (lf 1089541)) (node (lf 3825541159) (lf 1035945571099918422) (lf 1153049060707205182) (lf 3825541159)) (node (lf 15638012103) (lf 8043744298613848326220) (lf 15638012103) (lf 15638012103)) (node (lf 57731273498697) (lf 17181925596) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 9887652990688889487364) (lf 3440993) (lf 7010501426313609642016) (lf 9887652990688889487364)) (node (lf 91277957943850287122169894) (lf 1144046255673950320) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16040845511) (lf 9298240002412830916708) (lf 16040845511) (lf 16040845511)) (node (lf 16980484301) (lf 990873291411587086) (lf 16980484301) (lf 16980484301))) (node (node (lf 5838659603) (lf 918828890909671468) (lf 1153012775078117412) (lf 5838659603)) (node (lf 33538930286629) (lf 9371981911925203976236) (lf 33538930286629) (lf 33538930286629)) (node (lf 999917878962176150) (lf 124809334931478) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2056403) (lf 122055320633358) (lf 2056403) (lf 2056403))) (node (node (lf 1288063580033433614) (lf 1026919680147488820) (lf 1153029268558086192) (lf 1288063580033433614)) (node (lf 17114325167) (lf 8412634130898297126964) (lf 17114325167) (lf 17114325167)) (node (lf 123710025212065) (lf 124809335144496) (lf 123710025212065) (lf 123710025212065)) (node (lf 17249067249) (lf 140747420925972) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1368199) (lf 3359035) (lf 1153035863883120662) (lf 1368199)) (node (lf 3154485291) (lf 1080983766262743130) (lf 990910679236673616) (lf 3154485291)) (node (lf 13758980235) (lf 9371972922318135263308) (lf 13758980235) (lf 13758980235)) (node (lf 15638241481) (lf 999881590043754508) (lf 15638241481) (lf 15638241481))) (node (node (lf 11745239183) (lf 3359083) (lf 999895885037305888) (lf 11745239183)) (node (lf 131404458745999) (lf 9371729710346070769708) (lf 131404458745999) (lf 131404458745999)) (node (lf 12396644407632368042000) (lf 1022421578413490188) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1958119) (lf 999881590177972238) (lf 1958119) (lf 1958119))) (node (node (lf 10268893333) (lf 1080958477495304236) (lf 936838887815741476) (lf 10268893333)) (node (lf 12013854871) (lf 8264979110216524578862) (lf 12013854871) (lf 12013854871)) (node (lf 1558312547387064394) (lf 140752723329050) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 16980549861) (lf 990906276760911886) (lf 16980549861) (lf 16980549861))) (node (node (lf 11208532131) (lf 963872583899070522) (lf 140750239547448) (lf 11208532131)) (node (lf 14161584323) (lf 8855446060660679245876) (lf 14161584323) (lf 14161584323)) (node (lf 9445746397716005191840) (lf 124807320944700) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3326211) (lf 122060555845652) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1106053) (lf 3260743) (lf 990879889286758426) (lf 1106053)) (node (lf 24741897609229) (lf 1080987064797626464) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082829) (lf 8855464093750886432854) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941731) (lf 999889286625263628) (lf 1941731) (lf 1941731))) (node (node (lf 11879456911) (lf 3539315) (lf 140748226265120) (lf 11879456911)) (node (lf 11879702701) (lf 8486340038001930223660) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 1022413881966198798) (lf 1728595) (lf 1728595)) (node (lf 132507192074417) (lf 720654009731645454) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12550627467) (lf 837765197262700590) (lf 1153018272770555942) (lf 12550627467)) (node (lf 94905178124558541550665770) (lf 8265123225404600696878) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956933029609626) (lf 1044959918857977888) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1024123) (lf 7674521155976508391444) (lf 1024123) (lf 1024123))) (node (node (lf 88255274414891845003001860) (lf 1135009369605242938) (lf 140753058463800) (lf 88255274414891845003001860)) (node (lf 1026932878448541828) (lf 8486421110491804434490) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 107598678076773038304280612) (lf 138003474792510) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162383) (lf 6493974572352735019030) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1335429) (lf 3260709) (lf 8560081966206000955414) (lf 1335429)) (node (lf 10847144904496058220550) (lf 1080976069815566412) (lf 17181687868) (lf 10847144904496058220550)) (node (lf 5436416071) (lf 9298167921729048674362) (lf 5436416071) (lf 5436416071)) (node (lf 108203214782563297027211302) (lf 138003474939984) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 5033271307) (lf 3490135) (lf 990899680496353306) (lf 5033271307)) (node (lf 1062946280693907596) (lf 1080990363466727526) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027415751) (lf 9372081016405773746266) (lf 14027415751) (lf 14027415751)) (node (lf 7315693645) (lf 1153035863212032012) (lf 7315693645) (lf 7315693645))) (node (node (lf 14161207443) (lf 98965106622469) (lf 8560226086891635212320) (lf 14161207443)) (node (lf 12148170899) (lf 9371927868729675431980) (lf 12148170899) (lf 12148170899)) (node (lf 12618104419557713788998) (lf 138003608666132) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 958515) (lf 999895883829346318) (lf 958515) (lf 958515))) (node (node (lf 2214813719) (lf 918833288956182580) (lf 1044931877552980016) (lf 2214813719)) (node (lf 4228341807) (lf 7527109350565335220276) (lf 4228341807) (lf 4228341807)) (node (lf 1144037465621479638) (lf 1022431475763118118) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 1139548161054703836) (lf 7674584206371291693076) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 565253) (lf 3211569) (lf 990896381692985366) (lf 565253)) (node (lf 7046766629) (lf 1135024762768031830) (lf 1153030369411907652) (lf 7046766629)) (node (lf 14564335817) (lf 9298122895628379537484) (lf 14564335817) (lf 14564335817)) (node (lf 62129454227497) (lf 6051171644292049518604) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 95117487743115) (lf 3375461) (lf 7010510433512864399392) (lf 95117487743115)) (node (lf 105015240155307) (lf 1144052852743716988) (lf 105015240155307) (lf 105015240155307)) (node (lf 1071978771065159878) (lf 9372026979807314968678) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1957999) (lf 5682272792713718054926) (lf 1957999) (lf 1957999))) (node (node (lf 963853893275631750) (lf 963864887317676076) (lf 999895885305741348) (lf 963853893275631750)) (node (lf 93091568025198314593337380) (lf 6862999539014284247086) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1777753) (lf 1044959918186889238) (lf 1777753) (lf 1777753)) (node (lf 1728691) (lf 990896381156114446) (lf 1728691) (lf 1728691))) (node (node (lf 1297089471455625232) (lf 1080962875541815348) (lf 999913478297354288) (lf 1297089471455625232)) (node (lf 17248428193) (lf 9371864822732938641460) (lf 17248428193) (lf 17248428193)) (node (lf 123710025113761) (lf 140749300326448) (lf 123710025113761) (lf 123710025113761)) (node (lf 17249050865) (lf 122055723286548) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 204807) (lf 3506491) (lf 1044956069896192022) (lf 204807)) (node (lf 11745468587) (lf 1135026961187028999) (lf 140752254009424) (lf 11745468587)) (node (lf 14698504387) (lf 9298239989218691383372) (lf 14698504387) (lf 14698504387)) (node (lf 8855486620552901755048) (lf 6493974566855176880140) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1140973581) (lf 3506539) (lf 855771894291824672) (lf 1140973581)) (node (lf 8781505959783715651726) (lf 8043591158634331406380) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16174948557) (lf 1022435872064864268) (lf 16174948557) (lf 16174948557)) (node (lf 1958063) (lf 6493947546356924235790) (lf 1958063) (lf 1958063))) (node (node (lf 14563942553) (lf 1135001673023848492) (lf 140748494700580) (lf 14563942553)) (node (lf 11946737814) (lf 9297996778346138517550) (lf 11946737814) (lf 11946737814)) (node (lf 12765696388194831515674) (lf 1022413883174158368) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 8523800663) (lf 990910674807488526) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013854883) (lf 1008908577555300359) (lf 972886377069330488) (lf 12013854883)) (node (lf 1613893) (lf 8855464075059188760628) (lf 1613893) (lf 1613893)) (node (lf 827491) (lf 15235514428) (lf 827491) (lf 827491)) (node (lf 3178761) (lf 1153049057888632852) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1646727) (lf 3375437) (lf 1153011674895384602) (lf 1646727)) (node (lf 33538393350157) (lf 1135030259721961479) (lf 33538393350157) (lf 33538393350157)) (node (lf 121510062301381) (lf 9298194958719975735382) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958115) (lf 792710504258076684) (lf 1958115) (lf 1958115))) (node (node (lf 14026940557) (lf 3219847) (lf 7969849211738563002400) (lf 14026940557)) (node (lf 16174686383) (lf 7896125292435443646508) (lf 16174686383) (lf 16174686383)) (node (lf 5839151171) (lf 1022435872199081998) (lf 5839151171) (lf 5839151171)) (node (lf 132507057856689) (lf 7674566188674247294990) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 981886983751221386) (lf 1008901983103090734) (lf 140748628885542) (lf 981886983751221386)) (node (lf 94905178124557991190806554) (lf 9371927869829187059758) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101305051) (lf 1022413883442593828) (lf 15101305051) (lf 15101305051)) (node (lf 2072827) (lf 5903651739295679725588) (lf 2072827) (lf 2072827))) (node (node (lf 125905692565667) (lf 1144016568994218042) (lf 140750239547452) (lf 125905692565667)) (node (lf 56630687883331) (lf 8043744288718243676218) (lf 56630687883331) (lf 56630687883331)) (node (lf 130307766132901) (lf 140750239850558) (lf 130307766132901) (lf 130307766132901)) (node (lf 3277077) (lf 7231844335302459260950) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597575) (lf 3227943) (lf 120956345843734) (lf 1597575)) (node (lf 11745419427) (lf 1144026464464650316) (lf 990906279982137406) (lf 11745419427)) (node (lf 5973286981) (lf 9298185936127558189114) (lf 5973286981) (lf 5973286981)) (node (lf 131407143297191) (lf 140754334384208) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 13624254603) (lf 3391835) (lf 122060555894810) (lf 13624254603)) (node (lf 34637904994347) (lf 1144040757645852677) (lf 34637904994347) (lf 34637904994347)) (node (lf 16040730823) (lf 8855473106447699329120) (lf 16040730823) (lf 16040730823)) (node (lf 7315497005) (lf 1044956069225103372) (lf 7315497005) (lf 7315497005))) (node (node (lf 1220629) (lf 138547391594503) (lf 1153040262600785952) (lf 1220629)) (node (lf 12550824099) (lf 9298167914032467279916) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748119) (lf 1022401787874983958) (lf 119311441748119) (lf 119311441748119)) (node (lf 811091) (lf 936826793187803150) (lf 811091) (lf 811091))) (node (node (lf 4228128791) (lf 981883683739484212) (lf 120958090706992) (lf 4228128791)) (node (lf 1564859) (lf 8412553066105004310580) (lf 1564859) (lf 1564859)) (node (lf 1585320401054597152) (lf 1044959919260631078) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 1720444884832141374) (lf 792714902036152340) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 1613957) (lf 3375413) (lf 990899680227917846) (lf 1613957)) (node (lf 11342766245) (lf 1008926169741606917) (lf 1044956072983199812) (lf 11342766245)) (node (lf 1663051) (lf 9371927886321861476428) (lf 1663051) (lf 1663051)) (node (lf 132506789404901) (lf 990869992742436876) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11611021453) (lf 3506533) (lf 1153012774809681952) (lf 11611021453)) (node (lf 131403519221927) (lf 6862972516317008347180) (lf 131403519221927) (lf 131403519221927)) (node (lf 1071978771065127054) (lf 1022398488668962828) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 8523735143) (lf 675618013189423118) (lf 8523735143) (lf 8523735143))) (node (node (lf 3825410071) (lf 1008900880973791239) (lf 855774093315080228) (lf 3825410071)) (node (lf 99517749035156) (lf 8412526041208705155118) (lf 99517749035156) (lf 99517749035156)) (node (lf 12691792317210438467608) (lf 124804905009178) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1024117) (lf 7305793436785970806798) (lf 1024117) (lf 1024117))) (node (node (lf 15100813457) (lf 1135006071204577332) (lf 1153049059767681072) (lf 15100813457)) (node (lf 140750240481440) (lf 9371909858729212428340) (lf 140750240481440) (lf 140750240481440)) (node (lf 141302345474257) (lf 124808529051704) (lf 141302345474257) (lf 141302345474257)) (node (lf 17249050849) (lf 1153025968144105492) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 204805) (lf 3309885) (lf 1153049058022850582) (lf 204805)) (node (lf 11745452195) (lf 1144034160575987719) (lf 140752254074968) (lf 11745452195)) (node (lf 42336231399437) (lf 8486484176279750525014) (lf 42336231399437) (lf 42336231399437)) (node (lf 892971) (lf 990879888347234316) (lf 892971) (lf 892971))) (node (node (lf 2214731789) (lf 3441009) (lf 122056528560160) (lf 2214731789)) (node (lf 26941189365801) (lf 8855247897879028072492) (lf 26941189365801) (lf 26941189365801)) (node (lf 16174948497) (lf 1044959917515800588) (lf 16174948497) (lf 16174948497)) (node (lf 62129454063665) (lf 7231817309306648477710) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 6107127827) (lf 1144008872278605868) (lf 1153029267752779812) (lf 6107127827)) (node (lf 171527639564328) (lf 8486421103894734667822) (lf 171527639564328) (lf 171527639564328)) (node (lf 121510733439179) (lf 1022421579755667488) (lf 121510733439179) (lf 121510733439179)) (node (lf 16443580633) (lf 140752253468686) (lf 16443580633) (lf 16443580633))) (node (node (lf 29140078338083) (lf 1035930175722176517) (lf 120960775290936) (lf 29140078338083)) (node (lf 6778626117) (lf 9298194940028278063156) (lf 6778626117) (lf 6778626117)) (node (lf 1876195) (lf 138004279394364) (lf 1876195) (lf 1876195)) (node (lf 3293449) (lf 693636810013884438) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1646725) (lf 3539277) (lf 999895884634652698) (lf 1646725)) (node (lf 90673421238059478307651596) (lf 1144037459715145824) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121510062301325) (lf 8412724223781565628506) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859787) (lf 1153018271025725452) (lf 1859787) (lf 1859787))) (node (node (lf 1204243) (lf 3441021) (lf 1153025968949411872) (lf 1204243)) (node (lf 132503030833297) (lf 9298077842039919706156) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569923) (lf 140754333843470) (lf 14698569923) (lf 14698569923)) (node (lf 141303419314385) (lf 8560009904213916385294) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10403094669) (lf 1035923580867362862) (lf 7969876236634862157862) (lf 10403094669)) (node (lf 1126004372998078634) (lf 9298167915131978907694) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101305037) (lf 1130511269615927332) (lf 15101305037) (lf 15101305037)) (node (lf 2072701) (lf 720657307998093332) (lf 2072701) (lf 2072701))) (node (node (lf 125906229469349) (lf 981896878013235276) (lf 140750642249788) (lf 125906229469349)) (node (lf 12027736550504451858438) (lf 8855401027962940342330) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 9003074085041039229124) (lf 124809335308356) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227927) (lf 999887088273063958) (lf 3227927) (lf 3227927)))))))
set_option maxRecDepth 524288 in
private def p38066 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4dce405884991e22122426c8a910994dc627a851aa6df1a9438353598d764d629b6c6bb0f354dae365870ca6d32354335536788a64d2a999c77d0e6e0c7c19093330ae51f463e888faa63b1dcc220869b26391f563ea936591f21e0a9b1c77d04c20e841c1536184c21a229afd3310d114d663b988b326b24caa9adc6b326b54d7612d935b81860a5a9acc89d0f361f5438988f90f014d5e484889ca6571dcc2a985510cc64caa3d0c7710f414d562079268a6a30e7c9a853538d924b2a9a8c77d06320e02459c76f120e242c3ea87d111f2227c9a847d38fa622ca976c06d25da0d9a9a8c5530aa2197438a8780a69f14e428d534d85ba0ee23c3c69d0f0e1e6a9a5c6c90d114d2622a845100594d1e3b88781268b4c449a1c7710eaa1afc3ce46178bb2185a9a0c5e10d9e103c314531f88924c7a99fc69b0f171cfc3c54787a6221e1a99ec243047e180299dc5e10bca089a467c7d5119e19aa452c7d311494ce63be8796a66f23f444f533588b24cce22b802ca663113c225802c86ff0e841bf532f8f364a86950889ea65b4c3c486532b8e361e6a994c5e30bca00b2993c90110f7238c43d53258dc64c8e47d88fd11b94c8693988da905f1a4c98686e3105e242446d531f8d664b2a98ec90b0fa2227c48387d511f21e0438a854ea6371aec98cc7710f394c5e3558688a62b177c3a786a90c014c4e06384baa6234bdc483530586324c12987c8f311854c3612782e1055d4c2e33e867906fd49f693e866aa6131e8c97982aea60f19ac45188e311a94c1633e8679073e0dfa981c0c305314c0627885168f371dc43cd52ff89861b8297ec54f08ce4bee44e890910ed4be644e92f7921223e2419c8e310654bd63b8825307320acc3d192f39066238c48752f1821604a2977c36500da4bb642587dd91b21f72975c31d0e72045c1aa461b809e186c15f8226869300f411f81cf040d0cfe19f872d06914ba647b8808821f04440878738a5cf01940308093015d4b96189837ea5c70c441aa52e1a5c2430411e90d0a5c308e411d90e0a5bf178430f8688a5bb073c10282030ea60d0a96dc1cf04094b66027825704b2089a96bd0f3083643f296ad2cb0d121dec0bb52d3848208fc14952d18d561a9432b42c5858a0df40ea8268a59f12a49668411093a0f2c24552cd885210ac24552cb8efa096c34452c98d9e4b1e2248688a58b08e41ae40018016000411a81eaa587113434452c191ee20da95fc6ff09d94af6028842f0119204e47b881290d323d443443a98ef20ea2270c4e101194aee3b7884f10ae1f543e988f9114a15442a987150cba1e221d4c6d507521ea295cc7770d521d3c3c852b78eee16043a48792a56b0e941de52b38872023232dc65b0f1223e43ea884f11ce0dbc33387248cb7196c32f872506de4ac647588f310a54abe040854aa55b13c429c8516a5571b5c26052a99212213a953d2910b394a863e8890aa4d749ac2b952878efa4a1a947c5d70e8a1a64947528186260d1a6f0c89d09e60f7c3ea88890a1132ae29c859c991b177c2ff4b2b8ef611342b84379996e0de465a92811656323445287d31955323665b8de1191a0de465a87490eee1dc495092a70f2d4a8627992a0a54f32dc6f08c8d06f232d43bb87710cea1abc62884410aa6056c0b29283184537861bc8cb5152f1d243bb857d152d32ae45f87490eee2a543dd87930f2237842c1868b0d52314465583df23fe17b41f8862b254b10cc3b14b2b86f232d43a487770ee231d42be8583191a31442798441254222743ea8877116e1eec3c8868b0d521ac46558b2b0bae0f7c23482790be54a8e0b28376a52349cc4555281996e0de465a87710e264a0461192910f3e242c3e8889f0e2a31d4950c57d0b06323462884410a9d4a06389877107361e7c48587d1113e31d42be928102ca323263ac7490eee2a5e3dd879286f31dc41bc8c2318ea1f5447c873f152e2a543c2878107160e2434586950d362cac5ee8cab18a2030c3a685df04020a641a083490c0e096412e810f253f0f94016529d83724a6e0fd808ca4e31dec27c859108a615aa63ac39b0ee2213c483879f0f421c743ab866518ea0ddc0ad8165191a0dee3bd84f90b22114c2b943798ee24a4494d837911f21f5448387a10d860eac5c54379a5361dc41bc877124e2056c1bd87130e2a1e7c48581730fa2323444f8550a4e31df41c2825b24e22caa1bdc77102b61e0432c865d0f42242c0b987d1191a227c2a94379952a1cb4190831306f60de45ee874125322cac3c0868b0d363144061829707660ec43b3818d02aa04a294cc7410d3a4a6294dc771251a098412d8b8b16561b0c3d089070faa23e49385299871a1e0a948c77d25214a5e3b8879f0f421c4c32c8782a52b242c428c8fd10a14a4e184836ea5230e541ce8b8b063209841bf528f83d217ca940c5830afa31449408c8ca51b0c64945c77d06fd4a263b8889d113e1f543e888f912161e0432c879aa50f096c1c1528582ca094c2a8872306ed4a0e18c8384a50311042a9471f8ee21e7c48587d1113e110434f92810e3e153a940c7710d86093c3ce927f8cd6242c93ec8fd11a149ee3b9927989e6153a93bc3cb08521d2c1f652758ee605941b952739212241a938c69d0e7e1e02937c5710e6e0e12936c57124d713fc280802ca4d3178436882250c51) (ReplayFast.packedGroup 6 0x4ff434e93e712ca26ac4ca824f0e7a0e9c4e194018d86241e3b78906a7ff051497753fd807200f49fe93e112514ff61ca93fba7da00e401e93e10e821dbc01f85ff124a24b44a192930d2a1f529f6c06f00fa005c03f807b27d94fe601e915aa7ef175c45b85ef0c561d929b2c73d0d2a1dbc9b253f58e7a4fce34a93f18ede1e0a9f7c5e111394fb618c839f19a60d5499d82270c8a1b14383876b0c42149426d854aa7d7175c45b88270bde09ec31582dd0e114fa6421882b91c620aa9f3c03b007a4f968ab8fb90666471a3c2c76f0f094a4e1299292913b191444e53c1841a4e5e16e82aea5ef07a48ab52b18c8a1b14384512d89ea1542483c78325ee241a469c03b007200540098195031a213e2ae81768fab1f5442748c191a6191454d862b007e17fc544803b007a44b436593c712ae0bdc1d48ab725624bec35f87550ee21a642eb87450bde22dc484884f11820e94309820d05a6093413089ef06120e1c9cb52b1807600f40f492faa25b4f048969279a7aa26ea896c98b00fa01bc4698645002e089c958862b007e17fc54485d70e8a44b41a98307063227bc3ba825324f2255c34c83870bde22dc484884f072e0dba896c98b00f200e4009806f007a0ec41cf89ef0536034c4ab8387225a44cc1528f04a7c30bf414d53c1a7820bdc1dfc3a5077d4f5601d803d067d4f4601d803d250122f645e88e310854f1e01c803d05e2095c14a53c1807600f44c592b125f600fc2ff8a8911a618ac1e187450bae0b7417e89570d32093c2f788bb11e620a413d8387077a0e7c4f75313917623cc41452b1807600f495892fb867e26ea958c03f0bfe2a240f4895724f30bf401e80390535387e95887249c23162c2e94e0983d235ea6c6c22b1b3d35fe9ea806c9a1b01b49ea80b499a70e7c1a94b9f87be457a46ac12125dd1b1e36387a891a700fc2ff8a89007a1b24384870709ae28641ef915f007e17fc54487650e9a26ec0f482fd12ad2346484884f06dd230e36484db0e0d227636286228f0f227448488ab0b391db697d84628cb71b2c17b87088bff177c3a5864d0bfd137e5cf8039007a4f0426f86850cb61c0c14a84d70c8a175c3bd87790eda1df43c386971186295455b89ef1536255c22082510d7e19ac46a88e31146110493c48c38c56230a418c8e311791e1e50f8a0f1392286449787550d7e0e2c3c3465b973e00e401f93c10c8a18ac26f877b0ef21db434186790efa1c34247883105fa0bdc39e803b007a1dec3bc876d0e621df439388c3143e283c4e4892f13fa25c43aa838b09e60e6432d8309068a265a461c73d0d2a00ec01c803d007e175c3b687310e4e0f7c2f68cd31a1a35fc45d88f311fe1e2413c8335068e24a2418c2dd0bae295455b89ef153628643aa86bf05fa0bdc34b844112ae262c12883990cd6234c46888f311fa230c418861105620fcc98946118d7e18423edc8f10fb601b2441c88300d92e7e3938b9f2782195433c93d10e1a137c9e393dd0c8a179c3988e1f1ae6039c9f08dcd02920c0c046854502a6055469c8d1d008a00cc7048e11082e0d0c17e820b1b1a08d497753b980da4ee40f553e3917623cc47f4e099a3a00cc073841100560f2c704841d05ee34e40228dcd0292089c6d0822f25dd4f863938766a7bf0aec11353dda7921d9a3fdc8f50ff54b062a4808c91d323f447487248fe723dc3f947e58fca4b0417653db87122baa9eccae307122bd29ebc06d015e4f569e587d8a7a7202c0db53d189b61dec26b85851c5d4ba697487e489d713ac04653cf8e8a23ae47988eb0e49226647888988fdf23d43f753cd8eaa1afc25d83f30f464cb430853c78d0619e49e353cb91ee1f929e4c15701f202329e3c04b00a212ea9e2c38b071224a226fc72709be4eee3268764973f19e439386530e0e10dc3b149af81f6023226fcb9f0e4e1d9432a86531b9a379426f89af070e0e241988b27278a347226fc6790efa27744ed93bb09be02324d7c7310d0a19e439389af068600ec9e38a8b011a4ec426f53c7871600ec9e28947011a4ec40de83c2a78b1a1417e83c32787061414b49af935e2f644d5838b011a4ec456d80bf052d2e7e398877d0e4e4f043268de50ece37340ab8155068634741988bd9173e0f0c1c582fd15b54f063938764a77f135c2c253bd87ae142226fc4df0e1929165238a450119298e5318a6501194eee4ee89db27614ee640987d891071f6c4788882a76f0bfc046481591e220529daca8f152202329d9c0f101194ec6181830101194ebe128838b06e54eb617886cb05ad4eae93d873f0cba1e022abc3732742155a9d4c23303d54e9e9c085710d12140427f825d274b096401653a386420c7c99853a190b2218c45346cd8ef21b343d4489591e622529cfc0fd01194e764318858918b238c462539b8a7249829ccc40f0c41241e483884f0f3b1dc43ce871d06dd4e5e1cd836ea72b1d5c3cd5393915a16829c8d2a911f14e3e37182dd05a54e363ba81650aa54e2e13b86e6a71323f4456538782e64d8a9c2c173250d4e0e3aa86bf0f354e0633f87330ae14dfe2298688a65722cc995537d8dae1a229bdc77d06ff098418c837ea6f31a8c3de8790a5071df4941537789ae12ea9bac44909154cd621a808ca4db1df4936838524de0c7c19093348fbb1f74036526d8efa1a1c132826724d9)) (q (ReplayFast.packedGroup 6 0x94c1bb53698bbe323430187270ea60914344828304054bd606492f4897319ec25c530d87961042984c6d30f4d4c0e452854ea5fb052497752f58f921f3a96ec44124f54b3e3a293f6a5471dc49e64d0d80623432949c77b274d155e3ba8556a50b1dc4984526f8ee64bf2935c397250944b61289422814b012c05242958bbe0a52669c76f275520be170882e92131dec93548fd807a4b7247bc6c325e923d602892ce91e71df493748f18eea4a8a477c771283d23b62ec940c8f471dc43d148e78eea4a4a308c5d90c21238e35393e091c3013c9ef48d98632334a46bc771225923363ba93ae919700d49d448b98d7a4c3245ac6b3260518562ec861486e71dd41b945ed8bae17b2091c033024507b601a81ec83df00d40f741eb806a07aa1f0c03707c102ce01880b2815f00c405740b1806202c205ac031016904c60228130819b010c0664215808e085210bc047042d084e023821283e300d40f84219808e08621fdc04907f50ff602483fc87f301241fc43ff80920ffa3cfc7710f3d184e2ec8612912323f445c47e192121f823efc9090fbd2216484889090432364410481791b2205a3f4c8d90fd121be46c888490db236443747cb91e21f2a40fc8f1103d1ffe47887fe8feb23c43fa486391e221b2416c8631059201e4318806912f22d444b488f916a223a43ec8b510f9201645a88049177238c9b441cd91c60732454c8e311c121064798840911723cc445486791e622ea430c86110cd221e43088cc90eb2184443487390c221ca42fc8a91195216e454885e907722a441d48239152208a40cc8a91031111e47b8446903723dc42d47c991ea1f22407c8f510351c964778724901b23b439247e191ce1c92335c8d70cd5111e43a8446839b203c0e647df901a0732036c7e100d91f663ef806c8faf1f6403647cf8fae01b2008c7cf00211f363e680108f971f2c00853e787be1a5c3a18469015a0a640ee85f290b3216443189132631227e1cd816506e21c8c3b883730cd21c743329319121623f444f855486df1dd41b743778eea0dda1b8c77506e10dd63ba83748f031dbc3c045538ee6154a2a7c7730a9d15463b985508aab1dcc2aa45ef8bae17ba2f8c5d70be117ce2eb85f2a75b178c9f346c78ef21b1a9a2c4d726891e0e3528782a6bb1acc9ae44df8eee137a9bcc25727594cf63bb93788c37090430d52f18bbe4cf2972c03b25e14b6e3be92e4a56f08fc96d42c5814e0b12113c04f044d104602884108f531de43d447a78ef21e9a3d5c7790f55081601e82048adf1dec2b7456d8ef615b22b9c77b0ae515ae3bd856a8ae31dec2b847938eee1e4a0edc5e503b50f562f183d48c5317843144137809a04da069c04b01a5031601c80c4825300ec09446018bbe1802302c5df0c09189e2f086268c4b178431246238bc2188a310c5e10c41080e01e8202841700f41054207807a081a104c03d04110fae01f83ea87d300fc1f443ef807e0fba1f6c03f07d90fc601f83f087031df41c043838efa0e0a1c2c77d07091ee63dc92b6a5331dbc94c46038bbe180a303c5df0c0d1e5e3bb87968f2b1ddc3ca47918eee1e423c7c7770f1d50263b794089fef00f47fb45ff8d4217fa9e3c6a7278d4e063bd9380a677013c99d43a98f620ea293bc03f24ed508e1c58165257649d2a10c27704e639c2a0fc39d0f451f263e48010814b034c05180a50d1141ee83d90bf03323c2aa0ecf650332429aa0dc4110bc60f4c39c54198d02099c1328739282f13ec27e802ca82b43bc903859b2419504e340867f01564ca2a08c0210a05503e0ca818f01360312a06c6bf0c250ade15b82b506a522762f082251139502e34c81e904f550263b98771192d4e6636485e10c8a4e62299c0510a651e8e36087550f450a562f28681040e0a52a03c5d70bb232b2a02c7550eae31daa01c13306ad41be099906ea7fb1b0c35f8b8ca7f744142f590b0a7db1d7c0ac53eba58217529f3c42d08660f52960c54725814e260a98766a68b1b2422484bca0df151429950698caa1d927fbc075003a081a468c04d009e0d6a460cef31fee068c83447d5a0de3ff40d18efa8f071b2426b870c86ff137c01e803b11824e241bf8783067e4ff23c1c03b007a0cfc3c147898ede1f523c1c78309be4e24365865b0c8a0dfc31583a9118200fc2ff83a511a21e244ed839b151d1e269a2839b0e7a175c34e876f138607a42f788bb11e623fc3c453458e7a175c34e899513c227d40f485ef27062a0e93988b691a31a7446889db13562a0c54782510e824f9a468c69d0ede1cf49a2825111a2270c4d993e78d7e241a468c25103d20c2446893eaa68b00f49fd89948f07137c9c4865b0c8a0dfc9e388c1007e17fc4a589430d2a24a43a083a912be24b43b7878307364d129c4c03b007a0cfc26f88c127da00fc2ff93fd27ce1b1c9c48965135626544e186950e7a4fe61299400a713137c9f386c711824fb49fe803f0bfe1d049c4869d27f225e44ed8a8f049e50061cc9400a7f3137c46093ed27fa4f9c9c481e90d8e500c4b5899107364fe2a01c4df0d8e500c1cb839d13e9500e01e93fb83d2456a9c4c039007a4feca0248fba71223ea9fdd3ed27f60e5ca0153e791824fb49fe93e6a80b4f844925403807200f49f0892ca7fb00e401e93e1278a26541c6892ca7cf0e549f6803f0bfe) (q (ReplayFast.packedGroup 6 0x153aa96c91112061e843cf86590e261e0293ac25324e9548e18c873891a714dca46459faa12167c3dd88d2a9fb229c452939d1222548a469c58111a55386358879091a754b4469858309e64b74a7e855091a715342cb952d114620c42c192b911a654c43a492b90f221a2c35888a7273a228444588a3106253843b295150c5614dca9954e18e8e5382a99c4f30a1a54cca9a889f070e0cd42f78b24aa6b13cc5f893df183954ce2798bb327be2f5aa98d2b90eee1d44a89866f0d620c4439c83430682149c01d92b706ad234e62c8cb10d2e1d2446952858d864a12a97c319073e4a2aa96c7bb2a2d54ae367840f0c4154a60f487450bdd53863a18bd691a7316465884f30e864f7c1ef8537291a17b22cfd5090a9a167ca9394e10b2e234ca948c28a9c313cc2a8854f02ca1104a7048d3aa564cac0b28cd31216234aa95cc2b2a530594a7a552786320e7c1c0951d82b653d29f9c39d0f3d167e2a69509114e22949ce8903122254742cf85ad0b2e4fcc6148cbb2a4b0594a9153f391a605949f9952387361e84a87c79f0cca1c741bb53f38e7e1e143c0838907161a545f28b3319624ea6188945691a730ac9c18379081e49a45aa8807873a54822cfd51d114a240c45088a31062167c2d4858b0ee6537c3b3876b09e61cec3a5862b0afe201c6148cbb18f22f8c65787570612175c4754807aa1e4ea22cfd51d26ae22ac45289111206229c9ce88071142222c2cf88d3185232ec1cd92b517221b0ca86871d2631234e2a6859711a64ad41de83c32a460c44a6f874d0a861514291876506820d5c12481cf009e089c9f08641256d167e2a68585030e05f4a62859f185232ec5f1889f06120e1ca868b31299a2e422cfc1b10e7e167c3b3872d0e96548c1aa812b27e654940b2839b0355549660e86950f014fce6158be519620e249f95523872a0e94a918c2b17262f94537c38911cd167e0d8854d0b2e14dc2a185230b3e0d541dd83590e5a090402793dd0b4229ba2cfc395074a167ca91d52116aa53ec44f55218d861e82a62c311288d167e1ca8c2b194e1cfc279912d0b3e2ccc26194c4aa3b153418c839f2a2e16b42cb83550a56149ca8e88d9073e0c643be9305251651341dc868104ca090439c82272a3f1d6c310551d82fa0e02a8dc39f0779546620792691721545e1cf8319070205f41de53a997e2307434d93a8aa2b1d243b355138ea21e42a88c31b044d543e3c087850d360e245d9550d872e094c478550b86220d02a84c7b12a014dc60cb9370aa0f095c14b55058ea61ce2a81c2570d1154061d394c6a9ff05941ba54fd82ca2fc2a7dcb5507122d0a985c7b1261553e60f48336a6170eb418c930aa9b31a6ca6c54f78d2a1a7459254f589e61542a79c3df0be553c61008346a9df20e44248366a8af1d4ca2b54ed8f024c443cf54eb89aa1124a51c6cf294553a635594e78ea63232621c69b1885539604c802ca9c71a743c054e18afe2fc25c5c6c317154b6e1d092daa9bf1d343b354dd86260e12a6dc2010c01536634e8afca9af1df43a6831328320d0c0c08384a9ab22cc3cf54d38c56188aa68c16506ee19a49c652db84c24b6aa67c7410f09533606186b304ae0bbc14b54cb90ba1fd409154c985ba4d72a63c6d30f514d3e278934ea98b1acc061850d0a12047c1eb818d091e0ec4a61c687052d4c2e98587a8a9831b4c3d554bf810213b2a5ec3a3070152ee10094b98d5a181aa5bc73f286e4be496e54b5889a526aa59c25106120dd2a58c6b10f2d52be12d928aa95b11342bd8570a9571cfc29c878511f61682441c88309a152a634a873d0f01529e35785830f2d52960fa8292a51313cc944542b889a50aa2bac4d50aea1742a51c40f096d528639f87570a72524c2d0549f879e0fa2a4ec3a12899526e35980c309215266183948f8e8e23aa944c73f19a64a242a7890b291d525e94a879ea92b066c2d05493915a22ac3e892730f0219643cd5491a4e6153ca47c6630f3552363158762910b0f7c34b874309e214244468889106222142f685170c560fcc310548b914a1542a44d31127e1521e3688620a90b074c101548382e649b2a40c88f120551fe0cb851aa8fb1a5c29c874309e251ee1ef850908c621ec446547992061e02a3bd3370a9d51d61f984b6a8e707042e954718e7e50da3c7c6a90e9e1e3aa37c0a5097551b688f910f0a2a400a449c7d1112551ae35583e7191951a63b8839b06124c64474c8e912154f7e1ef93dea8cf028406954658e92503421d8766a8c7096c1c254618a724e4e6699392a8bf20ec3ec52cf83d24b3aa2ec66d1919516e3ec883b05d5516634b93a8a7bf4f7c96e545784020d02a2ac90b266e4b72a29d2f927e1514634e93f0a89f15fc2ea544d84c24a2aa25c57b0915334e99b87d119a551261ef853909e21d0c28454478e9a0d0aa22c1310ff61f3aa21c1c10781510617a82f3011950fe1848376a87b17b4a1dc5092873223c45f54378d361e02a14c453285150d697c8780a867160c3578794a8631abc2c1878ea85f13d4a16c4410a9d50ae2ba856a8f4f1b4c2c787a6a85315dc2b554279e02067c76954258b2a4c22a11c23925dd507e122820aa81b1d243b253f78492195a9f0c2fb05f202329efc509111622829e6c7d910760bb29d7c69b268d4eae2c384f90ad54ea61ef85eca74f) (ReplayFast.packedGroup 6 0x340ab39c331066635eab38cdd30b3637526bac237046235d2b37c425084237ea9dcc1c9277159b606f80e719a959ae3ed87d70fce566e3f9959a99db011c0218cec85d31b7c1744d8f9b1e36d41168d9e9b1f08ec1188d8eacab10b4b2a4e239ad638642cd8e22acd334442cd8d0eaccf0a9467d56659c2a1b7c6d75663a55220fa694c049008a34a2b30c7330a621274297565f9ad238542cd8e20acbb177c2f28247040d50f634b83df2879596e27a855085ff0bfc38656598bbe178c1f6429580f2020c07b80fd0529595e42f87d8acab17842f1852108210ba615282e8aca74f2c057564180765902b28c62d2c9f362468c83331b91593621883ecac970ccc6c25649886203dc23d84ecac8f177c2f0807700ea195aad6c0f72b59517ea2f82e6ac8b0d2416956438482089ab20c10d01364ca2b1fc5df0bc258f604480870cad58ee3a78796ac7305c40b6802ca9b71d4ca6d5277808a49dc76956378cda19d416b5633869258bca0dc6ad191949dea0d874d008e3c2c793941b00923d34b188eb52c6e3d6493b874b0ebe3d1c1a496331ec958deb188eb50a0e3d1ca0d804924ee3d32b1ac3cb07d958ce78383330bd626b2a0dc0471e1601247a68cff2c661494216804d069e1d9430e941aac67011c78580491e9a33fc67e96330a52564ab19c0471e1601247a69633008e3c2c0248f4d19fe33f4b1a835125d604dab1ac08908220f4cac956338c3a1d8ab18c14f25c958be0e78202ac5b0c641aa562b840e0d241238622863f0c7c132928aac53181c1238c8cac4f1aac1f28606ac4b1acc14c551faa3e1ce2744ce8922a609d48d0562381ea03f42475621877a1c141dc526d82e615ec936561f81da519ab0ec6fd0de61a22999c7372665586e343826504ce2422b0cc5d303860714b0c86530ed5586604686550ed557ee1ef95faac2f0bf43845615889a15aab09c6c50c8a1c1ab08d4890f351c469d8870f8e2219b4387560f8d4a138c383560d8e924cf2b05c1a91ddd58260a881368f531ec43d45607920222a437053338ae61164999560584460d5a9e9c7db27a54b262f092c8a857089c1a945878b0e50aa41bc0e105ce02bc9e58836ac074c64332836eac0318fc3628706abff15043b355fd9062228aafdc5ed08c657e643e88bea54b0fc421a92a4abef091c10555f5886a0fc2af9c6410ed157c61888738abdf1aec34895ed898e1b82af5c25106dd57a631582dd0dc5579e26a9374abcb080435682929123224446e55e3862e04941a155e185360a5c0fa825d0059577e31685ecabbb18ac45486e2abb71d04aecc38927e1575e990879aabab183493355d3860e056c1bb55d189f252b2a6dc6ad29b5573e39f8780ab9b19541bf808cab971d7c39c55c9866607aaae3d2c90821571608b81150e71540e22486d72a05570e36882d2ab33054cacc55c18c52195a24ac4950ce6123223ac48908ea1a22adfc31f04ca0e12adec1232b770d74adcc84d0ff156de3568600ab6b203c109829d01a556ce33a868709214b1e21c84ed0ddb1bd43768688a08f1d4c30344bf885e187496892c6897312e425f483b8092011482342e98fb220ec17455b18b364982878d0f1102156be07e84ecab5b11fc27655abaada13b2a5ac57b296956a6336867b0921540e3599502a64b1a3c99255a788361f6aad2c31106a5567e36882250c45560e3398687052555fe3a88796aadb11bc2408688a5af112424850f5809e01341ac50f1901e085285bc0eb2ad91faeac190f7216e104cabf90fd25ae109421090f521e20f2c1f4959f0fd5568e2fd83ecab43046439c559fab0643dc29090faab3b1ce40e9c1d3040d0cf61238027021e0cf440cc5f9040d1fae26a854a80d701a4033806b03d620643fc87eb2b37048c00480aeab33149409b55978d5656563a58600ab270d3c39c5591902a563e3f380aeaaff560cabf90f6ab0b0f2c1f450b7a16e43dcac1c41921e6108cac190f4a16f01ac209815521ae3e0c2a2958521ea105c20e842521e643c487e930d0816187430490b707da179c2fd90af066607240f7958d842e562e4078810ab1320643fc5585aafe5612ac3c3cb261a19041f65585a5ae560e24e90faab030244066557f8ec243faabed3cb01611e7693992a90f3955ee39a8356aaf31c643909577a63255d694a836eaae709141035325a64a1e02aa2d3492a8955c639f8784a66b00fc99a556f8bf60fc2ab6c099018955ae1168216aad3387c4735567a7c617b2ab2c71d06dd432606d80d92191558e07380dd1dd53e560198037006a3e52ab0c22d0431557e2bd8596aabb1d549a1932d0c21556e12982b0a61b10a49865559839207aaaabc2890409555639e9346aaa71a5434e8b04aaa31e84aa7d2910b45167e2cf855d26a15536315876aaa2f1df4a9154d78616077c19c478d89e214322cfd30b0b3e545c2d685970f1a535aaa5c6cf2a93088c314478d94a2293c3c654d7aa2e16b42cf930b192a535c9bd88f916e6551e93988068ffb048c3f987fcaa8b1b3c34455438d864c62a9bc1a31de1224e449934e8f1b1df4a8b8319073e1e34a9b54d7949e2944649859729ae0c641cf8bc5295e4a6458955418e7e5142a5ec319297954fe29c85a0aa7b1a5ca79553b87a6140aa9cc44108d154dea0c928aaa6b08941ad5533822604daa98c71b0cc6)))) (q (q (ReplayFast.packedGroup 6 0x5ea641888a90bde09cc37157a78da20b4caf48622af4b18ac37157a384be087c0ed57a18d2a1cf42f7579f8aee5e76bcb96390ada15bc280979b88b200b2bccc22303b55e5e27f84570ad55e5622680c32f271acc24944e58626518a270c4e509c15e46bc887370ad55e462b7856b0e5613fc1a081f52c715e3e353825b05255e36127940aa71f1b44acf82250c564e3abc5c25b25195e2612b86a70d11155e0b287a10f3e1994331871b0aad5e1e94c9311100d4d4e353845326a5161e27c8586aae71accb129573052d5e163b886c304a60e6445d885511460ddc3918554af070e3412782e125325e06a059489905a2412275d489263113a627484eaaec3576c9c88a6eabd70c241c395eaac331f14b0c55ab81ee56aaae6c6532b9912fe12184beaa8b1784aa252a38bb24a8a93fc77124fd5ace11896b2aa3f1784a8f56738cde59caadec1452b7950663be9418a4df1104937526b8eea49aab7dc4272ec155e699d96fa8cc31984abc53df8e864f7a417c6bd105d23f611f88fcaed70924bb549af809a26bab5dc1452d755b3621096ccaa0b177ca82568184565a02ae4c2352b91561e21a9586aa2b1eeca8a45758b1215d20e6c5dd03991f7e2ee87deaec7091cbb14819848e2062b6ec14f2db95b462d896d0ad9f10d4b6755598456556214ac66f05295a5e3379696ac031a84b00558181ae5602aabc2452aad432606e90c8aac703a4ab154d98d1e5362a7bc68f29ed5d3e3d894de91db1d5447646118eaa1842470c24111c15b0e07596c2a4ef010c93b5635885258d2b2cc4332cb152ee3a994ba89bf19c426f52b7807a4ada93fc5d924fe4d0a791c19d1e450c5e18b974eaeff4cc49d1816b07094e9606185df089a4a4c249868902da05c41f293a4aefb4e744828784aef71d4c10088b52c4e097412c802d062e04941a35779889a15ec2b75777a7420dd2950d2a126315dd632c865f2aed5dce32687c32ee31d2c3b2576f87d60094062576d848a080a0a0c04502821f6aa73c20329ce08120f6c1c903d95dae37b828b06095da6027822300595d9e33984bcaecb1b5c25d556f886a55babb1c5fb040d5d8611e975f829a1f6abaec0ef28cd5d6e33e868709815d669e5970ca5d34ba40db5757840a00acad157558cda19f4149571381ee5c4a959c24925655d4e05480a70d115d4607e82490e060c12ba7c31500595d360158204ae971b2422486a50d115d2634d844108c526be0a889aeae8f160cabf574582de05ac99457438d4a11249a29741ad7e5cfe07780a4ae7b4c8c37342d98e561d9a168c2d90cfa0b42b9dc6bd05615ce62ec86b9119d5cde65c8b9519665cd6320959eae672e049348ca2ac771aa4b1d573192261e82b97c7c30c8a1daab96c319073e52bab93c1512e4e04dc280856a891b123424886ab2c695cae48088310be55ca618c839f06a9577e34695deae4f0544b5695330ae15c964028910ae471cb41aa57218d1e576ab8fc6c50c415c763958768ae375ab439c57198a5604da44dc7dd113614fab8bc4b9261a5bc422486cf09795c5607393d2ae2711ec062571188f60fa2b87d6d50821568608d95a0ae1b0244b864e7781ae39dab86c0d701615c2e3558600ae130a1c34457078392084ab82c037083a1f7243ac42d01191fb63f684cf90ea133a1ffc7cf10d20ffaae2c75d2b895c0e04996ecae0310b40ab85210b66152ab7fc09301c635fcb7656fd86660d9a14dc43b2df90a46148867505355bf60ab80f2adf70c7439c56f9878e0fe2b7bc43507d95bd62178410ade7080ca0d8206aa0b0c44a8256f1879610a41f456ef8866152ab76c0e308c202c2b75c09301615ba62ca94c0adcf105c1fc56e58c9a1a8438456e3ab8a04dab70c34d0e715b7e3d786c6adbb042c09b56db848e4af2ad3c0492b4d5b6607096d8802b005400d808c8027004c00c808cab374f2cacd56d9828a08e413b965386620d94ade88470012594ab6bc3cd07d54afe21c85bf257d137626e92c0adab1b3c311409f813a027c34456d38a465b2ab68c43702a6148c2a556cf8bf60faaad1c4352b4558be11f962ead9b0f1c30683fa85ff1a9c17f56cb82a654ca079c03901e60232b64c49b094e1a22b63c4370b8a13b2b62c4b9089212dcad496c38dae59f2b60c3cf07dd230e35088c2895712ac2598688ad7f0ae41618688ad7b03dc237809f01895aee081833302455ae6117835cad6f17e41a456b582a6148c09b56b3808e106c30687d91046085ab58c3ed005204a2b57c02b040d5ab62938117026d4abe04292aead5707041d385972d53114c2b856a7844e008c06956a5845607240f752b381fa4acab51d2d311c20d5266bccd50b36335a6f5cdeb0b3637a2b50c0a126515a7e1ef8e049a8b35142cd8d42ad2f1a04b4b569d809a013cabd569b9b7e166c6e04d039a0635e46dc83351a0d5a6606c8cf4ad2f0a64b3a8296ad2b1b7c6b256939a02051c6b356918d625a3e394968d8f761e42b45c46101c602d2b44c331028a048ab43c8132d0b211c1ae5683876650aab37c6b10f7a1e426c6d66f1c0a107470d4d759aea36346c45681866a5562688c14b02863442b3fc0eb2cfb0264069567b807a00e414c56738d021cd42ef85e50e520a5c14996412ce559e606f9677812602bab3ac5df0bca55cab39c343040d340eb398d09065e) (q (ReplayFast.packedGroup 6 0x12b434459058ce619ec384590383820ef2c80c6a526d563fe141828b0d1163f60e083c2b1f70434bde58f98d8a1892203c6470d8a101c31058f78afe138c2e858f585ba0f0ac05c5d707be602aa75c58b29d563ce091850eb1e302ec2278490b1d31aac99898e9005963be0b9856eb1db0f749e958eb8aee49c2c74c3e509156156480932510620b74c2a97a0aeeb5dd427558e7849e0b8413e58e58bc2601ac71c6c92e8531ae1bd8c6ab1ab006cc6a44e785fa4d6c33e84e6af2b1a9417e84e72f2a1c2294ec78906dd139e35382fd0e125ebc21c80c309ce238c94e83c2b1c304a40438206b1bf1ac43ca589fb13e4e92bcac2fd0af6030c9ad979511c6637612c9762b1b7210419b586f8af661bac6cd7bb0c51635e3478780b1ab01cc09458d381020c12c68c40907a905d619081750701633e13a8ea0af1f0bf4bc74579889a15e4b01872b0ad5088612f8220a72309441c5989527220dbac66c6bb2729632e17b8782b1930bf43c158c7872e239ac62d2b706ad4c4e989940a917b07a4a9488bd0671630eb1a848aac071abcb015663861209440f483752cc60ce2c60c39b2bd54dae17b936aaaef0e6436182532aed62fe361932eb17b1a8cc5dc7bd0f2962e695488b6b0f70e2cc3d9540b16f06e41e058b585ee0b42c59c4f330e962c6938817d06f562be2bd9270b15b19f414b56158af65852c55c21f06a562a639b980308ae15cac53c8ff11161432c52c3e507a95e6ebcb979b0ad5628e0b884590ae562863538296b13f19f49ad5225873a489230bc6bf0c2d50061c582510d3a5002c4ec2ef0771626e9bd831f044d60e60b99350add3021cc1c43ad875a5ba2c4cd6310319625e2bd9794b12b0e2caa0577d87125df2ae1c25705de570ac49d2f929e9624608195bcb11f4aa4a7f588d831e065404d8176af635ec4c26808cb1170e5cbb0588981f2621e1208304b10b53dc3c058838e52177c95b8340b1030e9cb7456df874e5b7a93ac39724e961fe0b99462b0070c6cc01587d81e2519ac3dd391119961e60b9837a868f00f401d8346a983164ca60587782b60dea93fc6bf24fd4cbe99792dc8ea71ab43a9587582ca53f42a85873914a4b72c0dcfd124be141c92056038af21e5a330c7710cc11c969c0981b0ae1199e35d868f09d51986330872511d64e7448696028cc3199c330577daefa239a9b0c6cb26c161c690691ff0a0e3ee2bc4c6cb2f1161be0618190ae875d0c3c1586d9eb20674829586b8b264c22c34c44d0af652b49c0981b89fe1404c0d8688a5af1a9426b92d6b0cf4e84a7a58659e6e40dc0ce90f8b0c7135cc30c449091d617e26b84492935617621883f0b0b702b41484c418d363102c2cc1652fa13c360ce8f0cb0af5fbc249585583ba0a42c29c311024e0d0ac28c43307e1613e45488b0b09b00fc01e8606aff318aca9553df89e64f7a823c44d09211d4e10090472ff21d4ac25c5370a11612633f8738b08f177c98b58458a6e60f22b7c5770add610e3678620b0830c5c39c583f8e7e1dbcbd3c4f12fe5088611097a6b07b1d343b4583b8d56123ac1cc13706a958a63a59628b06f10943ed53bd8a6e4ef2c1ac6d709792cbe594862d165d60ce3968768b063013c0288628b05f23fc3c2582d8332153c33482b0b057073c1ab5829839e089ac13c6ab191960960818122b04700cc01b850eb0431aac301581f8c561da2bf9c5d92fe5607641187ccaf470c6cbd1456f88a616242b7581b84c6097c0165819a56e5692a1cd4390be5605e3a186912f9e5162c0ac3df0e86175c2208691106221ec45d94590db6118ac09c45908ae0c5c01681f5068160463a6950aae735ce446d580f8a0e446aad9c0c32b664d6ac06d5f92a71602e2849809911e2032c03c4f90e71601601583e52c51600e18e802cb003056c1ba57ff841a189a9bfc6d726fd5ff61128352aff708941ab57478d5e5d1abfcc3d7023e143abfbc6d7096d5ddebbb97d0afe71d6447554d3906622a415786e3041a534a983c4f30d7a094c3ba86912fa24c1c38c87212fe55fd60868128afe71dd445088a711d64e7433383769137051c44d530788824c1abf8c58f29815fbe339868705315fb612f822103b55fae24a842909195fa601e803905211b560bb810d03290ebe36a83af0f555f9e06080bb01a5117622e86e6afcb0f3c21a83e8afc71a443468c4cafc3135496b557daafa1f5abefc02902ed53c6ad081768ea71d4ca7852c38d4a4b0abeed0cd2fb73c540ce9012afb303d40625307a60e5f42797d02d033a3cbabebd0df1e473c8c810561b841a22e2999d61b26660e1294fc753253d11ce23984870d115f5645486e6af971d0c1ef97cb2fa313ccbe857d3906221ec9f357d188821552be7c8910dc55f363f088b6af9757f42f957c988660fb2be3c6bd0dc55f163208622af87065407a940eaf833cb4874819d20554a7e3558c8d253e18021e6c3cd07d1133e267806caf7f1804302842907961aac1f457bd82aa04a2bddc051081a00b2bdcc62d197151be33e86810d0e51babdbc153026d570e11295c2af6b1b4411081db2bee188abd9d1df1f5a141c8e957b1ac52022c21a97b0a5e34bc411357b18406180294fc1f9253d58a6303962904055176a2e8620a8ef4e5427a947712155ebe17e97ad8d4e1c32bd5d15b04f23a3aa52c2592949) (ReplayFast.packedGroup 6 0xf7c22092dd098e1db2a14c75525114eee3ab9288a543242c937c6bb0f41309e47d953e984b23ec6554c2382b64d425d0c1651741306ea2c93e327e1304e316993498134d5c954926a97fb056c5d04bef8d1e573a5d0d7d125f251c25a9c72d2ff92bbe37b868893cb624cae749e3881214d24efc5892851235e95088d690c307041dc458791f249cc9f9426f84de11a228bd6570c75077e0ef85171825077e0e68c250e92529c0ef41e1898e4a9a0efc1cd184a2fbc0ef8c270ee21d243dd94e1267a1e443c992b915de308c345857d18361aec2638c090bae13cc96e84410aea49bc451826f1175077e0e68c250f5a077cc358c0883bf073461281e10e92077ca188bee83bf0734612874903be2ff428b8c130a72078496e93df26ae306c45593bb0b3a131c6114575a5ba57f4a9e4517839a1ee461241e1839a655a0efc1cd326230920e6c1cd0a2e304c10f8bef03c215d4613942517fa077ca9f45758aea07840e685171826087c5f7839d16a6658c480890310621f4c2d0853729be1d9c3b58ba10e9618ac60d952932b115d60f081cd043e2fbc2c3922d10c25094613996311f24d5c93987a10cc616442ba4861839a145c609922b043e2fbc5fe946132bd161e4308587184d218610f8bef32c623e493989e28aeb49ec60441e183c2073428b8c13043e2fbc2ba859b121621842bd925f24ca277c91589e3074e309a4f1c807074a2d4a4efc19b033e4284b69905890c315d4485821f17de30242c38c2732c623e49ab927b29ea198c0cd87a08b0f0734a8041e1839a145c609821f17de07842ba88ad19562ff4cb188f926ae161c604927b29ea198c0cd942532ba309a2c3c517182615d44568cab17fa087cc578bee8aeb073410f8bef0e7e27844f287d119a61e04a718c090d1e2bbcbca8c2283c3145c609821f17de168c0efc8ad0fa2658a0e6c5171826087c5f7857532c6240c3e985a30a2e304c3d88c270aea1f0c61184cd0996087c5f7996312061f4c2d0853d11f249cc9b6871d0e36201c5a9935711fe222c48094a117fa1cfc4f189df299a2bbcc578c0924f653d43348443088a057c2c3806d0fba1f643e788610fee208c3e48219039a07840ef83e131e5161e2ba851718261ec4613821f17de658c48187d30b4214dc3e18c230d761cfc17193250c5618dc3b4874b183515d63e187b1184e087c5f78c230d76658c47c935724e61e84c66819b17fa53d4c578c088a2f1f1410f8bef0a2e2ff43d38c270eae4a2460481c10ae9145e3e2995b0f8a087c5f7858718121cfc669890b0a82201c5a99901074a1dac611862b0d764c9416e9442843f51c447c9357043e4b74604421f843e63ac5fe821f28e223e493985890a2e51d4cb78c26a8eb1d5c9b68c230f8e136c92c4517843e16245fe947111f249cc4f089e50986145c29b87c52c324c2461198cd184d145e261821f0b12114c5fe84f128e223e493988ff112a65bc61387570f36145c35b9474b2df1ed4c355967896e64ae2168410843f51c448187d311fe222c39f8c13043e2ff42788cab0a72142426399671845087e609947112061f4c47c927313c2279427c996f0362114c2c8837b3102309c4038b53074a1b5cc95859d0986131c25b8c2308120bdcb1c821f04be0b4ac95c3a513c2279429b852f0a5a04cc201992ab2df304c22992710b220dec0be818308b6168c73084c3098e118461191070d925bc425b58a1898652d2a78c2fd314150d634d871b0e2650d4a1654d5a63a54b43cf88a50e3650b2a3cd75329e14cae459932b29aa1e8445287130cb251e2cb6c2771d4165ae0508176b2d33d8c0ce905cb2cf0f5c1ef85ff183565963159528b2c71cfcae794a929c61a3c60d8aef18461f0c17e935b0cfa5b92cb0c25f26fd657e2bd8c08b2bb1e84669890ab2b750946135959a99a2bbacabc7ad18496556279850cb2a7165c25b53b984564ee2ca8c4d70915636e94c838d03d2636c47f536f89ae1b249b7537d84c24df2ca7d7a127c652a2ca6c44111754c5698a962f0c45155e1cd855683df08ac0f758838e6a620a9b0c77d26c153ce3a194f2b00b1aacc0252c38ef64b0ac72c77b31c9570e1d295c2aa7b1d0ca9e46178eaa185ac31c6a530c551663a19458afc71a3cbf1579986365e62a94c6992a5164e62be8173070a1cb4c9c88f288cf1104233594b8d4a1c22ca4c3c305fa503abcac2fd2f29583e2718491092a56a422596f72c1d651e123833eb28b0e1c59a5943848a0f0aca0c1992ab564fe2c08750b27b1aa4c265795a6b619f4bca589fafd21dec2bd989eb2770fc41ea59398ce61e5ac9bc8ad0b3964d635c86e0b267030c14859318f5a5092c97c3cb07d564564289337322964b636484bab25751041dc5929898e1a4437359278d761b82c92c69115fd57b635d95ecb2471124249537f8ef64dfaaf4c87307f55796a6d95e92bc964063e39900b2431dec229937f0ae205b499445d389b6174ac8fd33730b1647633d8492b2371dd4361825311751d463a88792b2331ef4a1958bd8b0262f2c8bc77504a21a4c45d59158aaa19a44785455a8aa4c62c89c2511599644621387da8aaf227c94a8556b21f4e744898857114a13d498c86630aa964062719900b2171a1c16a50f18aee642a0f7c1c921e207bac86c40f0a69642e2c485d0b21301ec09397c2b20f))) (q (ReplayFast.packedGroup 6 0xd54abd83a533e967e6394981e9a0b34142838da8b3ef062424559f584864ceacf9c5df0bc267c604280830cad67be085802ca70358e49c04b2f8bbe178459759eb8e6a0b0415e8352ad2b09141025665acca38aa9e1cd6f2d2a355a704c297040932de0f48b32955b36142f58dfe917b1a049e1952f185622f470485df19622ab455885e1196e67ac6dc8d5b1b4a377411e814901ca18bc97759ebb3d62f941c3838916665a4465d59eb87862acc55786810cde1ca43dd8cbb07162ccc14b95e301724ca2704c8bd0e523824cf599ed87661d92704c6812a5e30ac2ef8cb10e6a179439482f305de0814599834117ca0e1c70459eb8bc21cd42f299e7ac860d4a45ec6812a5e30ac9e18735117a679c1a983b9048667a6177933ab3cf177c9e199e519621a04a978c2b117a5a4465d873d0c5619bc1d9829303ba5e8443388ff286e4d6c62c59e58bc2177c39483c333c71d9c21d93f6ad43044cb5059e18bbe178439482430ece599e21d8656a787177c34087350cde1784394952f1856599c45e99e1298a0d040fd865708761d9c1db93c2b3c359745f29697030a340a45ec62b0bbe32c42f28b33204e1a64c088be50e8a340c1848387023e22f2b33c6812a5e30ac2ef8cb10e6a1ca43b287bb076a0edc65d83532cce2ccc95b9883071635ec0f48be4accf1a042ef866f0bca0a4c14b92d3040e0614a624d9facce367acefc331066645429d9c6750cfa1c22996c4372765185e9c1932d0c2d677685a8e6304ea434acedd12524be166c92b57678cda5d9ac67c039007a4594c6791bcb3af1ab43209594b3ab18acb8559d3b0061ce2cdfc6530caa0232037d9bf13b2012c03780510972171c2dc85c5339f0134ce5cf5f20b2067489259bf8b3201cc03b854b00de6696cdf8737009e01341ab593780a2013427c853493bb114ccd245958da6112426041e1b3ae64da037c53733962764ce789f333a62744cea89cb286a01bc36981e113ed01be29b99cb13b2673c4f999d313a267544e58051009e006c00c806f003a012c98e99d7115a167426184c7097627ac4ee88f926ae50bc4e7859531b227dccecd38303bd2776a5489dd0c9a1f0cce459d7a66e1f44a168715286d6756028804b0892675425d84c30b3a334c45659d58da61b3c4fb942903bd674ece5807300ee674a0f0c6b70d921e6c0f089eab3a716442a559d180ee01cc2a559cfb39e27743a499d1294e272ace8d9cb00e601dc29b854b0b224f7c4e853778d920144025844926ed673e00f8077339e27ac32685ff0f6e4dbc1f459cfac761aa43a799cb00e6007c03b854b0b2216544e889f70d76160c4e583e9265e32343aa864103bd5076a0e912ab39716cc2d485370b1616244e789d109ea672c0ef99cd8d9e60c2ce5c75900360064025804d0b12163c0bb89d113ee1f5435f99cb2632235c486889528fd672e0cf819b1fd16726364867309321c1ace3c42d086e12dace2d1270c1a4432ce1c6450c415b6e01e96dab3831f0c3b259bf809a014429a59bdadba5312308c61103bd66ee18d8738b3735afc05259b787364fcc94a93a6b36b145482e487580a221d2cd9c44908f60f2c25d59b1a3f23ed42839208b35f2434420890f105620c434c825106120e1c3a281e92a5209ec19b9973067217cc210823b27fd66b60ad89e48aaf0e242ab55e9abd201b2cd5c38b04a20e64cd4c6c3120d542e3a681f52a15669e0cc8f38b34b1b4c26059a3848a0c12c87c4f5321e64541bb890b0cca4c62c1ac449306966869a1932d11d965becb7890eb33f10ac208584986121d0494e58418e9a1dec33f8459308115ce3bd98490ae5198627887570cc1523e279948e9137038c44d599d8f5a1e42ccdc0bb092566663c4837486e7094c1b952bfaa66063a235c0f7257d1196235865d08c955d6a3893e32a79241e48399990e2e55d2cccd3190e26241accbc68f27e166563ab9318a1cb1a3cbb05027848e0812794cf2921ca06748135993a0620674799599188b61612cc7d35724e6154c2a886630e364c62cc6c09b0059555634a9554b00f1decc03598b841a5fe441748598e461c6c1cc8859274d0d1e3a68346b3130e9c97159879e4e40940ce90e2902b08cc1738839102a1f6ccc2c00703d556360e4958d2ab14ee602393b8b3070594a7f87230aa166060ee9932b2ff130cbf7848eb0af1accc2b597d893a0f52c2ad855295165ee0e88268aacf1a54ab394a8a8971134352944ab2eb65d4a2c56178d4e585acbcc68709151b361d386ccb2ef0e6c1c584eab2eb4f8ca3858c3b1865d92cb9c28101c209eacb8c5c50b8e44a2a48d35729214a161cc9284b2df20c4a2c5963881212dacafc14926e706dc9b9835cb2b70664877528584a64a12cacd22903423d6acabd52b03bd64c6acf8b6ab2030e6cab258f3a6221e823c6c5390f1963ae0c1848a86e70e5c1b9589387321e82137c66904dd61aec86840f2946552c09a9348aacb1e843cf86652ac9513e271944eafcf135c22486c9268a12dcbf3963530c560361eb961989e25862bcac4f307be143ab2bc6a72eaa1c323fec10102761ff2b0cc5390a1151d622084f30d2e0f7c3b885d70aea4b749ef88a3114220c443d88bb1116516423484630d7e143c11b842501c6051c28b546187be6034a9e5443902e212a264c4c908d60384373476d8d1a) (q (ReplayFast.packedGroup 6 0x62e608198b8b2ab37ec2ef85e501d2037407180e71b5233c46688d612aae65546e88d7d04d65a022d8c5b10a9567a6080813b02610d8e1b1944303d567961db8e06b3c7002c05759e19b1237e2ccdc7350e520d0cb3a59558cfe19bccfb90b6b28b09243808656b173050c09157b9845e084abd0c7450e822c9ab95c0d901ca33bab46c7c50ec9339eb4681970332339ab4fc7290eca1d9c0aa99be9bd71ae49924d5f9bd6357aabdc14909964bba386c6770cde55ec386568f8bbe178439499e30ec95a3669081a319d559ce01d85e50bc60284086802ca7b3094494e4e1ba7b230b4ca28be69b5b36b47054d559aaa358a6d6ce1b0c1a365a6aacd550c1a35ba68cc6950e7a5caca544c1b8e86306a682cd051b5932de6588cb717c90d1e34087351a3102de1a380b70e524cf2b38d529317257aab28c5df0bca5a52663cd81198e11846be564f9aae09cc6ad53d9a7b20e341c58ba69a3f33346e884611ba5306e34a8c1a99d3347c674819d1a75592e121822685ff354c6ac832f1ab502de1a380b72c961cd417f83b106a5592e05b969d068e06e43e186770cde1c34384957b81f657326cfcda31af209d46654b2f846a08e46bb42ff8bc2179417f486d90da212a17fc30105ee089a05bc0b7068e1cd439483411b3e22f417e82ff165e2b8a17fc735068e367c17b830126760d4c1d9839505fa1a04a9780b705fe1ca405b873506822f9c5d3838b1bc5367e1a388938f860f0a17fc5df05fe30b44498d9e85ff177c94c838d11f235ec95481e92bd6308205bc72905fe1da4b2e80b70e52614a05bc3470e520bfc3b387690e02177c2f290270ca6597401e969d0e6a0d0c09280b685ff55ec1a38729338200f4b4e86770bbe19bc2f287290ca61954813876105fe1c340469389117955ee01e969d068e1ca437f957b01f6055ccdf99c08dff1ca43b486ff0ecd55ee1a3872933824ede3e1870307854bfe11c80e505d94a6e10e824a9beb177c2f2803d048a4edc1024d898bc2178c2928410816f4ca433785e32bc202dc94d4d19ae8a0e1245ec7350bc217941aa88e12af50faeb388d5a868f177c2f08729117a0fac1a3862b0eca1eec67dd7b919650d1e2ef85e5068e0c8c67d8dc91a325a441048d889a3333ec6e4834706461cd42ef8d1906a60d246c4cd89065e377268cc3eb073e30b41f58ab719f637241a383232d3a1cd42ef85e50bc63774198832f070e34646c48b3506925a5c1ab80b933dd33ee67d83469b3f0e1c6bd4cfb86465974cfa8b2fac62340a1a3c7350bbe17843948b2f19f60d1c12493f708761d9c1d9835333d2620a1a3d69d0e6a0d1c34085df0cde179439483412bc6409c99480b9052d33ee1f5866f0e525a345f34b2f87d61cd42f085e50e522cbc5f38343068233ec0fd8d9f05de089ccf683529b3f0fac340952f185a2adc6ee969d0e6a19bc2f085e51b6a0a5cb398d4d06d637d41d28227172a0d5c6cf810b01324ca267dc7290e6a0d041f588bd0bbe179459a9883040a0d4c12283a51b6a337e1708b94965f19bcb474893996607a459a43eb917a17942f1969d165e5a0c44992ff2c96372468c814507d6593c6c4823506ba56f442380ff02064f2c9948d4d2c7205bc04d80a117922e9c66f8cfb17425c321f5c6810bbe17942f19675040e08240458ddd26b60cc41f58bb72d3e2f6ab25c8bd165e5a0c44992ff2d3a19dc33f86810e6a177c33785e10bca178c39499f90eca5944b259675040e08241a4808b01060a5c1a9835726b602e41d296c7005a034c09a8411097559462ef85e133fd592e5978d02ac7f0c24af5825103360dd297fc5df0bc200f44e18a8f2ca22a82449c5df0bc2224c03f807d0cad224e59796832cba67d4b1f85df0c5622f42f1872911261d9c21d96f72f424bfc2a581c133c94bfeb4e877f0e66150429181352652628c97f85851a26592c6e157a18bc6177c59788932dee22f4394876708765a0cb2e99f52c7e18acb4e9955026a5e8499459558cde152c2bf95e6912717843e28b2f2d065974cfa812b2d3a22f434785e50bc6655401681351a062f845e98bbf0eb2224cae759558bc6177cb7b8b2f2d06597431588bd2f43340c97fc68f0cfe177c33785e117b62f84cba86b92b9e2edc48080bb091e22a497f56838e6a1ca41a14b2fad3a1a0439a85df0cde17842f2872900762cbccfa810b2c624ca41a09027048e02e432b829708760bbcb418766965f2cbc2ef873f0076047cb4e88bd0d1e17942f187290ed214dcae788ff1116143427884f318e6322cb1c837aadb700d411a93d2a5a719fc337999a965f4b4c45e86810e6a177c33785e10bca58c41aa957b33ea0e944708349044e020c04381290042043406982932db618b45978be12f062e3ab6dcd371a9a068c67d52d38e521cd41a081dd024e578cb4e86770bbe67f496987650ece6784cf982472db610ecae052d380764ca408f877f117a1f1496997a132aa67e4ca759558bc21d84caa8e2b1bfe18b41ef8c54a70317942f19380b2ab1ccc39a872903021614b5a8572af431cf445e867f0cde178405d84930af652a448088ff1062222cbd099f90c5a14dccaa8c90b3fb5964cfe59ff97b618b45f059fdad3a1ca43b4963f33e64cd41239810b3f70394caf52d38d021cd433785e10bca0d54abd83a531064b4c11359f58e6a) (ReplayFast.packedGroup 6 0x12cc052461f8c3e1b7c80a4ce180863b3c023900b107634d469982c70955187e36c80431d9e011c805883b1a6a34cc0778241057a0c1467084ab25b2011c80580431d9e03bc15e8d331a6a20ec670861f0149338636c80472016010c76782bd048203bc1829021051a393c0218ecf04d6000c02a80592b2220ec0038d351a6609ac67584ab05063382675c26b051633868169007065e07aa667d5c92b125aea665c6df084a516a661c69d32ed330612083b106b132fe11c99fa98db1a5cafd45af902216bc6368d21031234ba636c5af102231b40c2818b1ad132f61a4835698db16bc4088c6d02f6060c6b44c6d8b5e20443998735023a31b465e87330e6a04742d78cbf01b622f40d18d3c997f06246368cf8997b339c69d4c339ace30cc6804c6d807217942f194e49867141c17445af90220ba41eb8cbd01c216bc45e8d571b5e061c68245af997a038c2d78e1d01c620446b280e1076e36aa2e4c6770cde66fc3e187088b5f22f465e80e101ae33bc25085c902ae10dc2d78733094a14d42a545c9997a035c4088ceb094a20446b545af997a20442d785c90b8e16e46b445c981c620446b285c91c3916be39985af0b1614ba2d7ccbd102232fc2d78c6d198230cc69085c11a5d33066b385c11c4131b617483d70cfe19bc24985c10b7e35c2619c0e101ae204417485df0bc233046758d571ac6358499d85151aaa30cc1ef8c6c9983172c2e08e2c8b5f32fc65e80e3102219dc33f8d651c2a16bc25b4cbf997a035c07187fb19ea12c470c4cbd999e330465e8cd501d2332465f810100ca666c6658d032b7932f666d8cc3094a32f2661ccd91022331406d8cc902fa330a667cccf19aa03a4664881119c23312667c811198a33dc65e80db199205e4661cccf1985204640880df01b232f4b368cf7894a336a672c8732d9920466d880e701aa33946a6804b01324cec6e98d97102233dc6a1972b033637a267bc5e50bbe555c6c082e907ae19fc33796411a1e5a0413598eb018920460738ce50bca36c42ef95571b02353499d8d970392026403280d52b6a2042672cdf119ca19dc33f84c119ee5b446d88d611bf933de45e8db099cb36c406c8df10e661fec215849d19f2339429785b92b5a1c1467e4ce581b237c42158cf91b1233dc1748507031633926f8cdf1030612947134df1813212946f8572b8582034a6f8cdb101aa37c46a44d61887235826f8c19b01a60b046f84db181ca5cac0738dab094a36c2bdcc4170fb95d7e20d87dcad4303bccf656798bbe1784b3c5699847608e46e456798dfe195a6cac049008e3652b39c1491b81353607396989a6f35340cb8d36acb31cd42f085e5044e0b2c1aa4dfd8e521da2174c2e90bbe178cb7b8dfc9c07177c2f099449bff14dc3b44dfd8e5259643b44dfb8a4612da6fcc22d04ee0a9441b4de78fd202ba667c1a70762333a670c3b719c1374633b867f097535862ef85e11ac136f620c975e9ac31c0c9fb4d4187164fc2693c4f10a1d342e36c865699e30544a994343809a044c1a14cd18cfe19dc25e47ed885a36221a2c7ed2e190ba61748d0b1c06349c28996731bfa33c42958df9009210646ff8181030e062c6a08dd11ac233440a5803101be0d14b3c87e711321f6c29f859b1bf6379c6de56739a4e380c2918cf09a4f0ba468596dd19e3349c6ff82e91a16061c6788d60a9cb012ca72559b8e0a56ba678c2e91a16065c0ce8d411b2633c2703c67f0cde6542702c13f2f7220861b28821109536a608596b49b27012cb394d7d83ba34623fdc5e10bc6667a3f8d3cb2ced0d16135827904ee35f4b288da885d30ba46de811f047208d46d4999b1af90ba61a28dfb1b7a05141748d270202566c09187f101d222f46d447f1820201146fd8dbd028a00cc2f085e30fe21fdc3fd87dd0826105c6fc84110a2604c2174c3451bf636f40a28033009a6784caa87f733ca381c67880430fae204c1748d7d06665aec0918d4101fe00340f5834333de33421a1c5e50bc600e4cc642e9868a37eccf299e11c0e33c408f87350e520d0c08f999b1b52010c6de81450066177c2f283492cba08246c98e0504d60ba2703d9550fee01346de814533d635f401e96a11a82040c7038122b3d765543fb99eb1b520d146fd99e533c201346de814500660cccb5d81231a82001400696a10fae00e44098cd104ea07aacf5cdbd023e666c6be96bb1a8267acbae59e581d2039c6d499e51ac165561a28dfb102e67d407480dd32aa36a46788d932677090415e933ab3eb00cc1a28dfb33c236f40a287dd008633c40248df90962380acf0c4130846105ccf08dfc868b0d146a099f71ac20664cfa59f7b3ca36a41a28d41020636f40a2959b02461fe44268dbd028a4b12b41c09301c202baacdce071b790d161a28d6102fa37fa1a2c34501b267d21a2cdbd1bce0d14703c3311ba1379e2ef85e1045208f411c8e051b521c0c21c8656868b67dc6f399f90fce20e4b4183450766381a1a2c11f0e6a1ca41a28d7d1b7a05146d499fd2b3633440c18dfeab3700cc13a80af2b3624ac005806b0fad67f6340866f05255a0e08f85df0bca666c6d4968304120d2413582951b260b9c14e82a528ce33c2b41c11f2d0567e66de8849028a0d72b7ec145046a5bf2cfbc1a133eb380c2528cf0b3e7024405759ef84f23742cf6c2c128cd))))) (q (q (q (ReplayFast.packedGroup 6 0x49cc9c398cd0d761e841cd89c9043e27325cfc54116a61d9a505d3d500b2187c01f85f5270e4a742ff87c305ee282cae788f9173e24b4803891e973f00e401e8b9f1ce244ec13b9156a8b70bdc3e183bea53b4e1c2fa93d500b21cfc30f89b7129e279c1c383090d3a09441cd929ca88b00ec01c81c10aee0652a1ec3df20154fee3a586049b134f3c3e18d88a79f2a143c48a129b1301643bf803f0bfe0dfc3528a08973f187c02c93d50e7e1a746aa88f924e62e7c4ca81e92706276cb9a81de973f187c02c85f527aa28569e2891fa55249ccc8048158d4a0dfa02cd37b102a28544f793d5132a016449681e90f7600f401f9433173e272240acd8927aa26ec48f861f005e00f401f85f512ae20543e287c314ea2a9c34993cf27f6243ccd788a915121814965862b2bda28629fdc7c3154e187c9f1c39b24dd4f3e2fa895727aa26ec1d2891f0c3e00bc9e748158bea255c9ea89bb074a247c30f802f102a4f3e3a58b5315122a6ccd787550d7e0e6c98c48158bea255c12893d513761d1c1d2861f0eca1d9c31593e3154e4f3c35d8541038228dc1e0875709e20b7440a8a890c822a6c2ec9468a7c717d44ab861f0db237c41cd9670a79f01fc03d87670a9629d43b2862b0c3e2a9c34993cf0c824b2c54d8a192706131c9ecc90f1152649a9e7c7670eca4f544dd807d00fe00f4544865703d249a429091669b13362436c87bb0e9212ac03d807d00fe24c4a8a87650a964d5432b4d8980b21d249e7933d129e4f5401e803f0e921eec3c8933d0d5e26dc6c48a12a79f37c42558749267a2a12989c74d0ec94b2e01e803f0d56181a8aec6bb0dc544de01e803f19c1402e94c93e3251d401e2fa93c51259386630f86bb0d7e293c44e8a4a9be300fc54485ff154d37a639e94369ba75fe4cba4db1a51224e26d5d3d5132d36261ef81e9070e45326b5cfcf0a0e48f26aad29927e20e2c4ca4d4d808a511269ec1e9329d343e18c97fc843f187c9c19355043d341638d936c9a03131cb034cfd8bae4f3a67bc277226d33d6347878a99df4e34334998299d7068c7ff4aa1a1560cd486a4923a0ce54dc7fa461f8752187a41dd105301e3e1a30fc61f27aa01644af87bb09562a3c4e181e9107631d455784ab151e01e401e803f00fe160c2c08a1f09da29ec1ef84c722b920ee2558a8f007a00fc35198bb0b062e7c50f461fa7aa270c55b8923151e187c0f4869d071a1d1c01c803f27e22404418952929e6287cc31883a80ab00e401f80549247270c30f869d071a09ac3a38017007a00fc2ff874b2c52181455786ab0c56190450f8aa10d724fc448088ff1152222c34e8923007200bc01e93250dc20b7417182e50986131c2628a7b03821f1487899dd14ba4f4c279814302961432670c74b297120ee315959f10752a569fd9122950f292c54d8a9514671a3c4f24a1593b612ac4f74a0b8d2a1a744a149e98d3a4f624a8c7c50b9d25362eb88cf104e502a4a2c743287924c62c087bf0f251e26355878890772abc3168aa0902b54a41c393128f131d2cc2646b186121d1c34d86b08deb1d3418898068d630e243c483708c3f257c2fac2ef2fd112ce347934689571d3cc9e44298a8254521d7c39b06120e24bba42db89b651ca02cc2570d6259ea02ac4d50afe1252029c04f00961a1c33d82da8007011c021883b20163b3c255800300aa393c02c80530d4a1aac95b8057200e416c02d901504ea25444a2861f0bd6412c23c904080b703bcc434053895620ec02986a113d2016c82580472016016425580530d424adc80380551c9e11844988a0b04ea17ac80a86f720b5016e023900b00b212ac02986a1256e401c02a8e4f107610ac37e86f5325e405482d904104ea17ac4a2405380863b3c41d84b300aa393c41d805b20b6187c50a8053075d016e02d805900aa393c00184ab00863b3c023900b048617d42fb9041200e11844988275202a03bc18243af80aa393c41d8a1508c25614820405b80b201547278047201620ec95b8057200e416c30f8a87142a17ac029992f2081016602a8e4f0956011c805883b0d661a9c356805720b6016421580532096187c50a405989561ab435980431d9e20ecc979041096620ec023900b09561a9c356805720b61acc02a8e4f0c3e118450a4057848610bc30e865680ab010c76780032cfd014e2158429209611848204003808e402c0218ecf057a405414e800300b240b46708053106e393a029ca331ffe011c80580431d9e0af480a8ce1053a12ac029805500ae016c1d790b7051e06148038f71066a20521d7c047201608941d784ab00921acc4b08617129928ce023900b00863b3c15e90151466338625580431d9e011c805826b04e609dc8038e4f256e1aac85b4a3380863b3c023900b059640e415e9015053a000c02c88371c9e066c7f5818320a927a682087ab885264ba259c4a1209512ae0218ecf0966033c0218ecf107634d469984ab00863b3c25980ef008e402c3d580f12096020c41d867d03aa089c30e905b0e16187c4c2839f074e27a4558840f11ee1d5c51947ab8f56010c767883b1a6a34cc25547ab80863b3c25980ef202a40e4078904b01d6393c0418047201620ec699867d0d0e07543d582270c3a416c385861f130a2ac41cc92e313d24b2c4a8962f04ea401a259c0431d9e20ec69a8d3319c2) (ReplayFast.packedGroup 6 0x1f417282dd060a5fbc38f492d87322496b9689ee8e3f005c0e68aa7005e1b0c01c803f0f8a44dc53a8a890e3e1a3446d86e70986131c50c891b8d66123a172c017039a2a9c01782e5122b0b84bf4895685cb005c0e68aa7005e1b0c3e2871f11b60b94544874b11ab00f401f984d0c0a1a2cbd2471faa8e00ba172c68d14ea01ec01f807f0dc618ac31685eb153654ac51b854b0a7246aa0e6c71f002e0b949ea89bb039a1b6401e8df10f864bda172c0170e3e0b940e6802f04e609dc93c8017007200f41c389ef073e0e74734471f85ca073401c87bd0e3e235413a8e8a91ab073417287bd0f131c7c01e91568e3f00e401e94208df70cbc1988f9a8cc300ec01e9149066a3eba172d60d002e49e400b82e5005e073401c803f070e27bc1ce880712164cdcc318a190cc260e452a4661a85a1c6c38f42e58db2005cb0682e51be1187e184957685cb005cb0693d5137600bc0e6824f0d861dc434c81e9281625344148867251e10fc01c803d007e455c8998e670e0a1bec22f848f1431073600b8039007a58344718956805f4f5402a896500aa005c4c5802f124a01663a487bb29c100be02a8017131612ac4bc803d007e07a43dd915f07be50cc4b8401780aa01e403e80170db21aec34781cd0c3e17d41828661124a01644b29299071a240441888a9005e1e244bc402f80aa245401d803d03d254a431a863711aa0b947c88055122a00bc01e812125de44f246ac03b007200bc01e86e71cca3e3c89880e311a9231e01e803f3041198600b873f13c2201a30fc73f002e1a3c30f866127aa246c463892c9237005c0e6873f0d761acc3478039007a00fc14897ef05ba123c261973d31ad241e1c4821e8cc3015433093d512c9198602a801712d65c8448088a9039a187c49286b30d1e1aec01c803d007e5fa416e997f0dcd187e00b868f0d76015430f896b071609441cd89068c3f073439f80170d1e1aec01e803f28020b849ea89951aaa5e0c48089db11521aacbd286028beb00e401e825b2c4907360e6839d002e17d495088510fa2187a2fac5f512161f44a3845f5a4de005a0e6c1cd007600f42fa805512e207344b2972d126a2494a1e8978839b01540e6897112d64f544b2839b06120e2400b805528e223e4954873f0d1e57ac9a38661124a25f44b991371ba625e20e6c91b002e1a3c01d8039129e4f540e683992ec226940e09445031a2ff44cf41cd929e246c4ea839d002e51c447c92730e7e1a3c9a3931b039a1d5c4e685410f8a1dac315864132ea276a10fc399043d253e00b868f13920e64bb08daa9237005c48d894b921624e63e88bee9237005c34786bb00aa6334403897112e6131ca38890111521b843158055270654ac4be48c7a78a4fe240ac6c53385087e12999a883cb0e2c48340178efe00f401f80170bfe1f0c1bf86a527aa0794504821f132e0e3497b41e5a7aa1dfc3e1837f0d4e00fc2ff803b03ca24a44a1957507be18ee7e2833323a9079601f85ff0efe1f0c1bf86750e7e01540f28979280254bc4ed41e5a8e223fc445873f007600fcaba83df32ea50f40f28fc523aa18acade876b020e612a30fd3d500aa25c44cb881525322724b96892e802f187c47c92a911fe2104480882b106201544c186c312361cfc3b8802f002e01f49ea89b7102a279cb96894f0d3a093c1c689390bae07a4a94928f281622ec140997304760f741ec809711b2089c304863b118e221c03681210672535c18687c892734f544db93cf0c3e23e49548055130620544f3972d129e50f4542893580aa005c01e803f00fa2364113874b0c82181240ac39914dd187ea3894a9279d17d63a69280843f1a94353892e80b31d349e84055a7aa087c02c861f00aa17d46d885f500aa187c3aa894b0c3e1d5cae18225268224d202ac8150c3e1d543ab893900aa28a49aa8a6880ab01544fc481580b2266c4fc881508b6087c30f87711366293c6c484f3253223fc47c8cfd26ae0c244f389fdaa3a4d8a4d9c0590d3a266c1c6873f0c3e1aecb08499b93f224e410f80590c3e267c4d293bb133653aca1489b293f327f449c80590c3e4a249dd8755296e280c4fc8a0f0f8a0e945cf4a138e7e1a6ca2992dc93fb087c4fe821f1c320e9449c8a410f8a016430f947111f249cc9c1879b14961d5c5a995ff1449282e9b689e1a622635a49cc9e10c3e016410f8799007200fc49c9863149e4eec9448a310eaa4d541bc493993c2187c02c8599043e1dfc2c2893927764a24a5b8a0b0eaa284c9cc8a0e9273278410f8a4f278e1f0c17b98cf1271205602c877f0f86205250ac675091d278630f805917de23e493998cd120222a434786bb13c2285431586e1098e27e49c19355141d28564f0861f00b22fbc47c9273319a087c9c18a0b2a56292ca5b8a0e9417016410f8a25296e27e24f0c449007200fc505848f0cea016430f8bef11f249cc48088a90d1e1aec9c187a1072a0e6c9bd938f13c1282e36b861f00b22fbc47c9273319a2404454868f0d76130c373992705ba18ac50a87a109420e541cd82d704c2282a50ac61f00b21a3c5f789011152649c31589030fa623e493986bb0db2087c3bf93830f42168c0cd8621150d282e30f89cd2a56676210fc0590e7e187c50593d50bea4e1cc6b88f924e6087cc5798cd142a273210fc0590e7e187c50598d711f2)) (q (ReplayFast.packedGroup 6 0x83c9b6890f115220ac39d82110b2e114c25d86b72eca265424880ad07ee52d42ff898f12b61a4c12782e104fa1b8c0ee862b0c5a180454545ff8e26252c9b643f780a2012c25c82112c06165a108c211041e0fdc93889ff009601444ca804f0bfe260c52c947111f249cc9c19341149917fe93889d1073649c44ff8c7514b21cfc9d799cd14990fde1089271041e006c00c89ab02ee0fdca5b801f00ee0fa463a844113e605941cd938d212e663c45288f9122217fa4d5c04f11b1260e3a493388bff0f7ca388a8b0bfe260c9b68aaa934b41640d18f5e933f0664766499b82ca53f49c643f7b166272a108c0510096112425d86cf0d6e19f44ca976509164ddc938820f0ee2007c03b83ed07ee29444c3837909e60e742ec87550f466574486890b266e2144a7a926b02b608444f543f78916007c03b83ed07ee29344bf839d32ba58ec54e43f78916007c03b83ed2706242c3e88bef07ee265c52c467b8c1a1b8a1fbd38312164cdc48687550bb21dc494484f329ea61d40ad82112c7627ca108d4dd2c760e14a4c89be841f083c511899b0d922acc36b89930cf6012c038804d00ea526c4b1830505c23c5480991bd035206748d283b52199083e4cd86cf15461b2455986d71326248453f84c7133e49c451e80cb80a2013c020804b009a41248c192431e9e04b40978211041e0fd41fb80cb25e9267e4cd86c915661a4453f84c70d9e2a8c36b89930d6e012c028804f14c21dcc220918324863d3c30682a92e721b824cdc04b00a2265425d844908a6288c5308997296e2aea4cbc7490f2d265633686730975264639585309317012c02690491e9e06742d1498380a2013c3aa8a9d0c82189a4bec051009a13e429849798342067c7674973809e01341d2835892e34b74afe945892d72fbc98898cc85834dbc3c184d70d4a112436485e30bc20ba4b7a83d7096e12ecc3196231c0e59f416086c70afe557a4b2c01726de1e0c12484d70d9211249a284b72e8603bc95e87290e6615149c4852e92bf07246674957896a641a4a7c74d2c61253625a973e9287005c975935e926b09dcb41492f81de519c22496be842b011cc0e8214925b1bf435a4929883a00dc07381490fad249601880d70f9d21a601887db0f9e1f9c434970d07f2116c1e2c3c507d1246e06f80e71d2d2456a63859691c70d64a88835491ab10dcacd48c7883a109491a47ad8d26093c170827a8f534534afb91fc8f131eeca1943418e9a0d0238fc0db01c238fa2fac17d022633c4b0f80a126f649c40bb40ab84c6034405545118e925232285c5110e2a142a270c857273a229448285550cba1e2a227c01709c2526a172c017011a09243b2407f802e4acc3b2407d86aa23841ab407b9e9e0aac8c140798e7e514c2a94055804a113cc78964d0925005e9ea8016807f19b433e8298807b1a1c247403985c25e32017c74131ad005e172803d005e005ca848ab7155e00e44fa9721002e0154a848991007227d4172802f156e23e4954839714dd00ee224891a8073005c01e9509155e00bc55b868f05ca1d0402a89910d7a00ec01c8a7b007e257c2fa8a1f286e131cb9e403f805e005c55b868f00aa264435e92992f06240454788a90dce1b8c263862b118e287a01dc01700aa264416e82e12fd2257a01cc02f002e542455b805513220b9403d8079007200fc03e807f0076287c26a84490bea123c4af86ab071a093c94c9781276900eea84802f002e2adc01d8039038251140c68bfd14b912ae347988a88bf0e9c3d4437f8f62531a172c01713861ec400b9501138500f600b82e5005e1f0c1bf86a5007e17fc01c803d11c600bc00b96df156e257c547943d143d0b96b6f89c2805f0b94a80802e85cb1eb401741cd8e8a53e2017c7bb002e00bc54b8a5c805f005c0179433143d00be279801709562a3c3a4942d07be13cc3a188a3114220c4445945911a6142200bc01700b24f5400b81cd005e0b943c487bb08be1d2401f8791122a47fa22fc925002e1eec01781cd27aa117c46a871e924b005c3c487bb0e9200bc0e693d505ca00f401f915f0f22245635783df125d1e2601781cd27aa117c38f801705ca07a43dd87888e3f26dc170892888bf073400b93d500f2015403e8305007200f422f89290f76198689d89351cfd117e03c81cd00aa01f41828017007600f43dd913b1f4e0cd48d142e580f2015403e8305095600f4542894313560b843dd913b234600ec01c8279066a391a00bd3d5002e26ec22f82e5039a015403c803b007200f403e8915060a249433097ef0e3e3e6a492c02f00f2073402a807d122a0c144928017154e44dc544868d08be1b0cb9689ef04a6187c473875510aa2a6c36794d2924b005c496466180f2073402a807d122a0c1422f8039007a0cc4bf7871f0cc1245622f82e5007600f47c791330c770cc4898445f802e0734553845f005d0b9600b81cd154e00bc172845f85ba2452172c017007600f497d8017005e117c4ab82e504a62492172c017039a2a9c22f8957226e2a2434682e5007600fc4a688db22ba17ac31d494d85ca00bc36180172e5a27bc1cc879d11ab0cbc330445f85ca005c0e68aa7005e1b0c3b8805500f200e401f807d04d6093c34981e9060a2a248d78e7f1b6e1d2c46a92cb11ba286422f927c926b09e48d142e5839a015403c8039007a) (q (ReplayFast.packedGroup 6 0x240447f88f91056222c95482810a1e349c4a48723145a4d4c1bd980103bd0dce189873f09e6608c445982e8627087c54986c9123200dc174831314920dcc4a484e7141a4c7c0ef838909ca26c2273c73f09e6608c446887b006200dc34d953889cb1f0c27343738e7e0c4c52484f33046222c47f94e286270dcc189894886e7087c549803705d200d49a981df071226c468c93a915010c4e1c5983903bd087e10f8a0d28e223fc445890110f6087c5068313149200c401b80330e7e143c23284ef098e277c533421f8d1e1b6427281df113e20b44a4821f071247f44d8421f806e0ba436c84e503be227c524877b0d1e112441689492a0625ec3598919043e2a7c36985930d12096412e89090e7e056cccb88f925520dca416c031006a0e2c92144e589ca24045f744e58e7e22a4415883108921a3c01b82e9006a17cc54086ab13f225ec35e84e51292532434786e7098620b4a5a8a48905b13ccc11948117dd1396018803531cd0c4e36c889f03be1a3c0188035006e1104234887710fe21ec9ab882d120250dc38a87410aaa26c40ad831309ca0e144a4824d04c209f4170897a913f2a4c3478d89113e4e74482878a9b131a3c01880371b122834220846910f62404a38489f95261a3c018803524ea25ec44f894924870944140882b1202550244fca930d1e00c401b889f141a48d6220878b264e11a244fc03705d2540c3bc889f153d362648c8035006e0e241c589b11292362468c8a80a3fb24646c48a810d2a00dc01a873d0be6219c47f8a490af6617c5f78a92a35f08b42e4c3312b79005e00b85c8a34b005cb4f5183802e4cb28afc0172e890d1e00b8346a29b005c9c0513d802e66fa89bc017308121d600b8874a12f005cce95049802e61aa388c0170e21404e00b9948a00f005cc9044e7802e139a7c8c01731b139b600b98e89ccf005c9994e65802e600a723c0172f3538fe00b98a88e4b005c3924e37802e506270cc01730d1381e00b979e9c0b005cc094df1802e5eea6e9c017253d36f600b97c29b6f005cbce44e9802e13a26d8c0172f2126be00b89ae9b57005cbbf4d89802e5dea6aac0172ed10c5e00b83169a83005c9d244dd802e1372687c0172905333e00b926c9987005cb1c4c75802e4aca5fec0172bc12e7e00b954496a7005ca0b4ab7802e5102557c017281d2a9e00b94129537005c9f04a8f802e4faa544c01725812a1e00b93dc950b005c9d14a7b802e4a4a53ac017276129c600b934894df005c9984a69802e4ca2484c0171211298e00b92bc805b005c016408d802e023246bc6c311ad297613b82731c6d295613b82731cd9293e745827522ad292ec7999969483005c21b939e946f509c0d481a120050fde02483f694631dcca474a29809236f2512c22f1c09287e1c4984894331d5cc874a0f8e7a559a504c035277109be32f826e91af1d5c46b4a038e82636a48ec685123927e63be937c93eb10e4b3c49ef8d3a35024f3c5e533752166361885893bb08acac649db8e865e524eac69728c123ce1c388f2939b1a5cbe5467b827619ea4e5c1032d11272620a96f88157115405549c381de5caa02dc2bd00b50eae1d58d0e937f08acb8344fb89f663424ddc59313b926de3a6985293671d34af14003808a000a40cc74d103126660aa876a9317066cc1649878f8e0f0a4c1c743301525de355989e92cf1a94b0749418eae51fa493c25f2f69247633a946e91e71d14b3148ef8e825df23d1c77330291e5e00b843b04924f2233dc101024517feb56959289231d34b5b43f781ce5ee21b7c6750f210846894922d03423d8a107c7d110a20c24aed865f06dd032e02580510972265410782110b2e114c25d97650d921b3c0658a71130e28d41bc839d0f462434485888b0fa20fdc4cb8aaa87ef1cfca1b8a17301a122a065c20f0422014402584b90b2e114c25d86cf0d6e19f4bb2899500e601c403a807701960fdc515897714d61d5c477890f121620c445487d1092229e434793f10bfe298c31685ef22ba5ea40ee82dd2eaa25022ffc68f0f2e2764661988b128257944d4449191de243c41884912c762992248c62d2bbe0f5c2459459140d0fde028804b097208442cb85ff296a014402584b90422165c22989950bfe122c107976509761adc2489383121e242c3e88bef121a225445488330eaa007c03b83ed07ee28ec4c7895b073a4ab434982e10cf622e21fbc74f07ed17fe0258051132a083c25c82110b2e114c25d867d0d6e032c248938312161f445f789110fa61d542ec85ff13f6286cc9c957f09e2272ca3489988f2f05cc4794491841e0844028804b0972165c22984bb0d9e28bcc66890b0fa212445f78a9c8923083c028804b097208442cb845309761b3c51798cd12221f4c4ca801f00ee17fc508848b07ee1d3c1f640cb841e0844028804b0972165c22984bb0d9e265439d871301964db448587d117de1e5c54e40cb80a2012c4ca80cb09221cfc53c44918e761e5a065c713041e08449b689110fa6032c24885ff13f51246389820f26da242c3e8873b04220fdc5f78a3a8197014402584b9041e08442cb8453097619f4bb2899509221c4c9b6890b0fa22fbc06545ff898e262a065c71326da242c428873b0196263cc9c957f296225bc4b398c1124d032e39d87971436247426380ca89231c4c028804b0972) (ReplayFast.packedGroup 6 0x49bc22f8b0096232a5c57c4b05aa9a59c257dcfeb033a3b9a576c08b010e152a56dc3df117e223c2854ac78592126c3444965873a2afa4a3c39d166d22761cb8b46853f0a7c44e839f15d90b064b282c131c52276a848b29053e0e5444e8b2524de242c3e8894717de2c9a4a3c29f074a2b1ca848b29072a2274592926f12164cdc5828adb2e8e2becc2c8946960b5424594829f072a2274592926f12162144184950d128f2a5c588489d913a242cb068947164d2276a848b29053e0e549a18807164622745634947a3822c64a848b29053e0e544a387d12b9e334ca38865916222bec3d0857b229a2c128e0c29f072a4cac56d91c1164e083c485932d074a2b1a996d509100e2ca28e0d8bd23814cae8e087c70e9a251cce094df0ca6152453a98fca3830a7c1ca8b252382242c3dc8b27041e2b6c3a694f72a122ca448788a90d761f14c7e82dd0dc618acb4651c1853e0e54a84926f16513ec68a591c106663ec2994c7c507790a7e14f88b38f8a640a14fc8b315da2c64994829f164e5424594839b245637b498f8b11160a49bc3e18b24960b2434485888b041e2b6c18894470dea047c582873f0f194c7e1cd8165265522ce14f8b272a122ca4c1c93511622056c459931ea6530a7c994932d15b6569495b9810a65b54245948b272f42621447c9273263e2bb41c4891ea6531f0c14f8b272a122ca41dd83bd05ee05f40c38ac726a25314403839d15da2b6c107890a853f0a7c3c48afa853f5424594960d0f722c9458c86bb0d22131c54b8b11265e4b7438c8755114622944a48b2311520984126938f0dce0a7c56341c5862a08120e1c1c503864ca489e85470b8e1c42994c1c5038644f43b5532784724f4a89bc457226d23ee2d188fb0f154c7e4039383158e0eac59153118056009c28152fb8c5a54a297bd94304094bd65118ab3098e29fa96dc691098e1baa824c7bb20920eea965c6bd119d4b0e1ef943b2a790dbe3dd874906de54ba960d7d5121d381e2c48e06a57b0224a5f52b38d22131cc9a529f95ae0e2c5cd49e193c2633294ec30919f92e2e35f86bb17154a4e21a83cf879e0fb2940c571022204a293ec1012d11117634888a908ba22ea107c389041d49e627c85911459490e02781cf1b6d48d62ef874b0e7141bea4582609d3f61cc1304e9384c21e7c3d088a52a61234e4b888d327bd332e3569594930b08ec665498182aa5bba478c18324e11e561cc954284c324443cf891104c21e82332c6412ee113f6315906e84c3198c27e8911268649bc3cc952d04c20de436187570756266c8fe44fd92224d0c93787992a5a09841bc86b730621b0c33287570e3a1c4c2f0885717222da44c289810eee1d24207952b2a9219045c288f123fa48d4a8b84fd28ea2e7c3578b6084c309843ca89111d3d098692192790f2a3a4c4889343171a077c13086cb0f860e8417b92db05a65b945ef8349195a5e3c59681e922b13a7e3cf87a10eae3a7a93cc91110ae5492921c9112a411e563de86a31d261e52837cba315e254a460e50498f761d24a0687670f2e0ef274fc6c30c8a4e64c984e9392221e843618e93120649e49a185990a9a58342c287c320923a7a749c9110f3e2444749890324f249f43ab926f26861e641bc87a10d8641bc0b29242a4fb4d0c937879906f21e7c3d087570d86546463c5279b2ba1964ae751fda3fa2d52936c6c316964e645aa50498c8a4dba749ce9312224124937879f0f421d5c32c86c313ca41bc9218c0126aa2d5a921d2432c1a2d52921d60d23fb4d545ff506f8d8641bc9bd91fca46b0994133877d16d21d245a99522a3fb58345b4859f149141be361937b16d72dac9cc8b90a09324449a18e9303be1df42cc854d0f321e8432c86bb06f258342c289e527fa2a7413083472e953a4e48888572a1e3a4a74fcb8d31961612749c9110f4139ce3d596c130a214b26c4c14d25d92a7e36486a30f7a1c1a54cc35706822a4e11f98289503027c0624a67887213b2524c6cf30624d04207952b0446090c5168b5308aa528c260843901e241bc0464a2daa564d041218223081e1b3cc1890490a5a643409a815314e2460c2604a0d8b3a613c37049b1a61a12ea4bdc2e12f8d25263b9994c9233030cbf7949a9213112c1ea490593460e244e948c3837a06e489e489f9d2639cc3068e9e910f1934383437386e657e4272c031006e139243fc44128ed21e632694da907b0c8453843738d1a0dca416c0f506091d3ec8597648da7043cbde45f18c9a230a2c9c63d110e20f21b9c035006e18b42f8421f86e6292410f8a9715311396263846486e7087c54c83730f1228321b9c373136200c401b844109ca11a443c888b09e61d1cc1144e5843e2a6434886970d3e2a4c54089490e9e59ba1b9c21f153200c401b9747141a11041b98a8109ca11a434f93a91291139610f8a992e8e283443b935725b90dce10f8a992e8e2834018803513a90c4e19c93e90501087e018803706260dcc506869b043e48d4524421f88a60dcc506869b0626087c54986c9006200d401b80330e7e4fc448088ff106221ec415888b108217cc23284690a1e349c54084c30cd21c8c5168281067216444a489b1096e5bc4a5d4373843e2a4c26b83731492139434e94b51291139639f821f15261b2401b82e906e62924961824d062600c401a803327e2)))) (q (q (ReplayFast.packedGroup 6 0x1bac32c86e8a7f31a3c349895a9be337c41ea537db24613b2756cf851ede067475649d5827e27527bbd09b2232065c8274f678786055c9be4ea79d4e3ddc0ce8f66a7d7036c77b53e98d6a2a029f0c19d1fcd4f7613b80b4a4bb49542cd925ca7ab010c76353d184ea2ca29e7c0db01c238d29e4d05f033a3d929e3c19d20b54f160ce8f709c9f06747274f6d833a06847b653b9833e3b4281dc19d034240ea9dac80f2ac14ec6024975ea74b03c498a53a3884e4bb29cfd5c5026d3aae0cf8eaaa73303dc27649298fe624a29c6c6ad27171d2c646465b8cb60bdcb1b538182ae5bba9bec1bd01194d8e20e96fe8ef31de43bd8596a6bf19bc33f848ea6a70ecc89453498cf21a0c25b4ecfac621d3476753458e9a0cec39c53398c1a087a8bac2892fb145a68b69169047608b48ba5169a2da45a41189196a2db08bc11e823922d94cce8bb822d233144fe1988335227d4cc6ab680c4a0cf1a242b49478a0cb0524b6d4fe182a621d271bc23d306d216ec12836b0ff2216c1c749f9863238da41ec3a1293a27e418f883c9ddf3bbc83281a31fe53b767f09067033a3b72761cec3034e066c0d28eb89d87248c0cc81971d854cb60e786069d9f147cb704ceba48233ac0cb8ecea48341c46758efc9e0729747878e3904f23c0a89dd2571d4211849204a4f846a08e489d46618cc25084527532b9d6a3de40d18f74a597094c9655315886213b297cc64f0ca202324cdc441133538462a08e10a5ef1d049d752cf84ae4a962ef86ad0d114966a7a92f92a81079612881e49937016464d51c18d3a66aa8c1c04b2305455621895ae850f0a1c837c1d10405412633c868309753ede019966a9e0b17ecba696ce9dcb073c30d804f086a17ec95b98ff14de5b5a76bc1570a9533ae0cc8cea9d3f021cc694e899dae41840ce8fda9cd7175c18487750eb25f3497d4d278a6e18ac4a24bc38a724a9cc664b258dae654a54bc12b0faa065c0ce8ee493ab05140a48f689267166c84d49318b363f2a469c0ef011922361bf859690fb438c8f2859b23b91eee2fd95f68f73112436784ba8f534d540ef46a9a52a49ba28ec16530ce53fa288c04f0486023202cca9700b1117e124830484e31d5c288405984e21eec95c80590e921e44336851d08be322a28ec7a9126622343dd92b904e201641b78c072bd64e74489960d24de321a02cc7b90f5209c444686a90a3a24cc3dd960d00b207a4469836f10f9234e0f495eb10aa20c4a9e487d8e921e4434592b928622c9460283df2a7a131c45f886710fa237c23184650cc64a949c591fe8f5309c43a480590f5224c458747a980b21eecb06827116261aa449987490f221a2c33684c70f52117c58b47a9a4de33dc487853711525234c93451189e26024693427186de1d243dd87910cda4ae413885110f52117c61047a99786234a288c8d3111a07a42ba86a884e3234c35484410ee6223428e87490f761e4434592b92862583402c8bc31cd6175c3a281e9164a1aec27983df2a7a4b0c4ea88b70a6e233c5d5851104e24554afa87a89cd7234c5e186a912661eec3a492b91d3e24c46084bc392662234af58857114a4b7435448d380b21eec95c829f11a61aa2446c6a90a3a01644468ad700b21eec95c829f11a71d24469488d8a3a22344d090492c1a14744468bc51cd61aec3dd92b917861aa43a48765074a18ac59d82e1302d39ae28e888d0f761d243c8866d1cd522361b786a90a3a1d243dd92b92c1a22344698bd6911b1aa428e87bb25721d247448f05111a24c45e5488d84a213cc3a183df0f46223428485372a293c1628e874912622e72744c6a912663a7c28e87490f761e4433692b91d12117c5ed4e898eda1aa25d5d5f70ed51aa628e89330f761d24a188e890d522eaa744ce890a3a24cc3a487bb28620dbc3548165172d3a26744851d12661d243dd87910cda50c4354845f176d3a2628e89330f761d24a1887b90d5239bc5d64de18e863784be84e6f89e641ba735c45f179133de953926e98ab09441bb4c518e861d1c5ed4c4b9d12312c13982791cf9312e67b8e6e8eef56c492c451db0221eec3a487650f764ae402c87490f26312ca23818725ee00ac1e18245256e26cc54b87910cde19b4b06877718a2572c21d85030a3a5702628c7bb29bd313e3a185ee98970c54813940c989347ec7db85072415307613c8b298bd60a7a593c08501160c1252eca5d1e0a09d471d4b25983a302c5788ba317e22c8e0f485749633131c61549338f761d241ca87910cda4ae4b0689330eca519482482493062195a588c037006a00c47354933872a0eea366d62f04160bcc16946a980b21aa448588510d9a57ac499830920920e94560950d16211b3602c86cd06de2b92366c6a9121e20c43dd87490eca0dbc315952925722fb2354c7bb16322c9c1b786a916461b345fa4b2380b20c8c3678b230f761d24af592a916521b3462746a9964e1aa41b7950917e91aa65938b192c1a1eec3a495eb25522c9462a8c510d264b3c3548c48964b2c9cb068b252a123162592cb19164e542462587bb1649312e31696708d531d243544b2796322c9caf592a90f320c8cb0680590f761d24937934306f21b3c5918c4b16531a649674b27ac1a0dbc9378bf0964b4ae462746a98d526672591c64126292c6602c960d15fa1eec3a487910cda) (q (ReplayFast.packedGroup 6 0xd5a8b1d16320764ee2354c6a906e1523e42483649e9301240218f48a08b0124822548d8f161cfcc535483848e076aa40d49f2de214d289ccd731a72067467f5113a272444aa3fd5c703aa5c3a7a2c19d1e413cfe7a2841b1e7d51e659082e1170151d621286389e2b03640728f14a81f503ca42546fadae1eac955447387ae0ba416782c908e5519698d9321a6424572a30c66d0cea0b4aa29d62f290a0d4aa22d127219e1b7c88a51b7a88a039c07291b6a88b433c07491149d4b3a9486d4f5181ce03647a84f5b9eb644840ce9054a88305cc2cb4e5584e609dc72a543b871a0e1c5f953c7ac5e4f1c10449b18f7226c27d6c24527913e667da8fad065e3e62a18c1431f59509e5d7862d176150660fe8ccaa7ff00cc9ff53eb81f65b1a9f0d5d70dcd4f3e3468693053d4f260e2820a93631124ad489b109294346a0c9120a18f07743d650a9a25242940cb905c9caf395c85490c721863074868460783ee181a78dc0dd01d23c6a7b0cf61224d2b1e56380a4a06708d4117912e9e2f3c5c86741bfa06606fa864c44100f13c5e78b90149f5f050c0a48faea02f10dc24a4f19a1a2405c0ce8f18a1430a7c3168b2ca137077c56e8ac92ec22cb2811cac515b22c7cc458aea9e573cac0ce90289f03664c877463b8c763e02792cf25033a408a848d3c9225541360ce904ca0e7036406f8e42a0db132caf44f9fa7aa06527b6cf6d22313e3e355860329d2080c01397bc99d304ec0a290248c7718ec7cf832f1f1d339e6738ce8a06703949e750018d660a5a7f3c13d02924092771c66d32393aae75593ea9d930a440e8962a933f267c764819927c13b2677181971d913cd679a8fe71dc606a48484f35a0023cd47645001834e068c8194ffd8716077a77fceff20e6068c8004ffb869618a27e5d58309751e4e3a487929def3d5484d81a3209d26964d290a09dd73bac7d344ad895a66e2775cfd70dbe3f2a762d0cd1ffa3bec85d90dd1d870a945124ebda4ae46f436f9266918323047618199032e3b126dacdb521913a2621b84ec9b6b36d4774819d1fd936d60cc81971da52a5e7448a970332065c75e4a979dd6068c7f742e581de0b924cfcffb1dee068c83647d59b6a2a5c4cf87d49e6b069479a54218c960232a0cd09f032e4152a0bc19f03423b02a09c57b28f146be08091aea18b3ff40d48efaa0c343140d29060a78f00acb87460188a611242c242878d561804c13828708e53d869e38f60a803026c062403d8cea00f29eac55d0b094956876818b26bd41160229044a1db19bc33f848a9f6719bc33f8492838b0714a234a859f6643b250ac381150a28541c141c5838a0cfa7c2c7350e663e12918c317288d46e65cb84c7173918ee7c083350c753da60228f68a32f431c36f9100879b10cc1e65131809201147fc4db5952e3fa26bbcdb51aee44c28a3cf7b24a92e0e31a8631170544c680a819720fd444e8dc9147226208dc8cb4ed59daa444a6e8d6551ba1470e2249792a29f052497651418cde1a0414c41d3a98a074c65e5133848a074c86cc34906a54356142828d0d1142ae3378681052d3ece86186df21cd3eae33994c29ed719b4c564eb79ed63ada00ac1d10411004e00a801302ed3e8653884ba9f0344cc8c883331f413dfe14797089ef7108420d923095432a847bd8f7f065e3e027cbcf971f563ecc199914ea1332a6c1dc4f979f560cc41978f96a0fb1a3c34999249f5745047d5833523853c26024804700863c22808c02321313da602493d49d6f3adc7b4813f1efd3f6e7ed819b032e40427edd07d033e3f6a72cd0d921aa43848558c1d1cb146e68a394009c8b00cc01a80311c893ef60cf8fbca1470094bef4edf833e41526dad0a3032e416a6bbc6df1dbd33261748291199236946da8c1d1aed458e77f9001035243f2463c417118d3e0e7b48f8303523aa281fd1b9046a08f48b14e3da07e415c2f59004924738f44915099804e05da7f1c033006e3f027ecc67532f13e1608e8a689dbf42640cb904a9dab433436f91229d77011475d4ec39dbe06747f144bd897a12e422884109d570394755492392463b0c76a81a91fb13df67be8f84a81f01d473253eba7d63aaaa06c197033e424a7b5c1431ed53b4676486df1da14fae07493eaa28f08ec11982392272451a8d9c043235b024401887db124a1f9c17080aea35346a48d68415236546a6210841b2351500689c90c0a7475d4c0165139845258cc8b450c1846a08f489c4f8b84e60a7a7becf7d0dbe3e2a752d0c10dbe4382492cea512493aee02380431d7547a6ada8844a373451411b91e8a15b013c120808c95432a841988333215935fe0218d7e9e3b3c740cf8ebea1ff3c6c84081a3203128de51b8f3d21fe067481e4ea78cea097c12b94e69cbb397475351b581c6035c7aa510b847a4e8a85cd1172202442cb6690b89e23038c0738e629dbb039c7884eb7828a050c09d8ff091a7012c4694ea58fde560272ece5d0332065c7524e5d9ed2068c7544e3d9d863b740d0819f1d6d06fe0df8eeb01ae395a71ace3d1cba038c06e8e349cbb397406b8ef69c7b037c07380d91c79432683a8f010346400a78bc19d1e2d3db67aa819d209d3dae0a4813d1ed53c4606c8f549d574324ab18f109c7346e42cd91b48dd73db47558ea4837f037c06c8e38837706ec0df808c8dd3) (ReplayFast.packedGroup 6 0x343cac28567094612746b584931c7a1a2c35786ab2dba1dec1e18ea9039e075ca8f8341025204e4b1e83b9072a3da40df83a52236350c52e8e1b2f812976588926f1716243c45499270dce109c77982e314ba4bbc8d68e59033a39326a1c3791a864e0c4b2c90b10a2259477ccbe317da30a2779c29f0c5a426a754c31b06ad35ae251885905d653cc226877b08f21a240ca96dd02e2343c1dc81d9858a0762672c539180507661d2826903b20d5a5c1c72d06ad0baeac2964902fe0bac41acd6b24b50bae42c84812b0a05fcb2494f302e2343c3bd85670946127471e956d04be65ec0ea81d90786564409c81c72a921ce43ad860305d620d45c181b521992e0e07280db1de6141c7544835a2d23c247ca87cf084e415a3e7c7cf25de203c790917323260a9410942eb9f2a0bac41a80e501b23c4a41ad0cb01b63be2175d1691e1233948d4917f1e2a084c4078845106a0d941758b8323c53396977806d23a2478c8eb8ce522e145fe8bf8421230956460b6813706ad3b2e2d2819f03423b2aa79c16d26b6625c061897704b210c40ca829109b2638409394f290b35614229885903224e6421c971d0ae154de39b8354a2ab3e24283910690b32164ac292bd02da04dc0b8953722aa38f40158deeaa6f21641dc4e3d88a636dc661856732f92166ac288591c79490e29c8c7ca21705348854f3f81ee500271ec16d1c7a4af409b831130223cfc80fd24306ad3cfe188874d0ef6159c39c4f15a3520a9479f4e3da57a54dc094939903292166ac2845310b21294078856b14ce5c7242cc3a52b0a4af40b6813708a6130c3bd8e3d025221640ca96492732022c209842b08723da4c218769271a5c7465e8eb730661dac1ab873b0ad63e541d992d909461a243458781207e240c3e985a31e2a4bbc7a2901ea4772e2c3d04e3d88a64ea4c088db103ea159c24e8cc3259a64ea42ccd0f2b0a4af40b6813702b6130c09481952c924e640458413085610e47b4984300b21da49c681d30e763e5442c8c5b18fa32cc1ef853924752166a038b8b280a1e6c42c89110fa6168c81f8e3d1e8b06d497e8f44a4932c9cad75057883249227aed1231eba067482b547f861266da966c43108560f5247ad74b0d921a94245967f04d22474cd988f5259a58d431f947eab031f0cac054c38d3a530aac6c3410e6e44dc2b855898d92114c3538a7aab0b1f0cced9581a76e1daa88dd11b20a206747ab557f9216554e3e895ce92cb24443e9890b0fa2573c6559552928f558c1cd8947071a2592abbd223243e166c87c55638736558aab3c41725d9558e1ce8b5697db0c249d3991306ed216660f8b8710b22f625d7cbaf07122fb2ab0c391287e0e4a94ec7752539557e2638bc2aa8f67c45335545b37a5502aa1d6dd25c5550618898c5302154de04280892a6304a4557552d9d9a129490f5525adba3f740c752bfadba4afaa91d8330681546690490e90b36480aa88d5112241545e0e8824529cd545612c802caa23494c2cd925aa9c30cbc1b14cbdb06660f465e53a381ee2a029a5cefd03523ffa831c6f120c54cc6353934aa4671b2426b94e10f05382e1cd8e0aa28f0ccc13a8ad29e970ba41eb80c31f653cfe79f8421082a3d2a831c6f90d1140de07b93309fbb4044851811327453b667ee8ed9033a418a766cecd033e067479b4ecda06e06847664fbd882e10749194f719f7a3dc273ec6c9098139ee07280df1cf9397e73d90cd01c2397a73dc0e501be39ea463c8c7228d543e21d84370e1d405e21990169c1f0ba421084151c1d53f61cb88eea9f308741ac4a6594ca0f7c50354f383f60232a75c55d326d53962bd914c9a5f34bc6a381971ad15386ba084baa9bb4e74b9854db8096014425c54d7844600b2a69d24b2baa4622474c7710eaa23a49c154c9a63a4e0aa63c75503bd301ea4888aa94630c245184beb8b421f4c1304b9b97d62ba4603943d1735530e34a829e9c170e745aa485990b251a26d6c39b1851365e6148399172135d661583971725350e65d8c2b30f62cca66ac5eb03dd08566ba82e9006e350c7058d9719aa36046d68093078e072410a4d379a6e35baa5fc4492d7e60d2172c04b05c94d66347935899eb1a3cb9e8cf4a4831294491506ba0d63fb67f681a5034e3b4a7f6cee903523fb2835cf3d207a068c84a4fe5881e1ee277ac0f11d113b861bd85849d8f33ac77a8ff9034641aa675cceb1dc206747f24ceb8332065c7634afb99d62bec92054bb9aa2065c69c4e3fb14638fa6a5cd4b1ad952e61708af4a96365a489454459f7e3de40d28f74a83348ac82c81a91ebd37be73283549aef35dca224d319bde34c2525c6bb1495015605d8054a81f1cdc1a94345882e0d12860cf2f21d53746188940e99d7056c67541c38f86070a478c8f106f525ee349897a99a337446684f7b884a3dea85dc23921813c161238f04a16310c4b8841ed845607b2225c44b314917c63e085f091ab171446a500f8ca2506227dc45109f521a606b8868928743d44a144c98d2213226a0c6ad1a810d160718344930b03a44c243af8e820eba1b1c23506c51c963bd87249c331dec70c4e058e9a38126d5c6871b553b1685d8ec5039242c26a5cdf30336352a6f7c19f1bdd3c36786900ea947077c3168c1ea93342fc806819d1e151aa61cd86a8a7736564890421b8436))) (q (ReplayFast.packedGroup 6 0x1cfcae788ff11161e34584838b17fd01eeb1d99db076655dca8885670ad254643bd81d105d601ec6de95431c3501eeced83b32aee0bac17c807b067e238a03dc6ad2eba1d2cb1d99db076655dc16e96dd032a1da414292350c561a241a786b700f61cfc992407b972a316c263807a85d758ecab1874b05ba0baa19fc6cf31fe675a175c68f0ed218ac8ae955311b9076e0df99db02b20ecca88856702e2561402c81db05de36f435a96dd05d6401a0edc059037e676c0ac83b32aee546468781db1b7a5b74173c2e725c6386a173d2e3128d076eac28d0f037e676c0ac83b32eba0164a8885690ef60be40ed82e705f2343cced83b300b205c419f96dd11c50cfeabb81d1032a45d419f88e3257e02241f88579098e2edc5fa8b650956316a0edd75d2a2215a40b8877b03b60b9e36798ff05ce12ea0edd57703a2238c95f80892c7a076cb6e95632a3206548ba833f07e20e44a138389073a2d221c8c4c70af10dce112835883a3382c6ba4159837e56141dc81d1074a056216ad2f92a4607e40ff8cc3011a0f8c200843c843f41bc16a4159ac761d2c1dc83952a22159c2b4816d02b65464687877b2a0a1da491a862b0c9e19043288307069a087c1b986ad02b206547b58297025209340409467097e446c9218ce50d1e287c29c8bbe86e7386c937890f115257bc1b9897b28762ce21b9cac115a62bfc2558ae4843f0e540ad951906f2087c0ac81951ed604a40409467254632ec5c98be511de30aa0acc17f017e0564046421f9c3648ec48588510fa23be4a6c95ce83a30ee41d281d0812f025c04a88ba83a301640e896dd02fe0ee41ca81bf2a22159c2b4816d33b6546468795850ef6112c1c897e3025202241f8862505221ad470d926f121e22a43e7821f06e638e48ae862b1cad1f3e1ca926f121e22a4bf187cf0c5657bc57f896b15ed1f3e1ca983306ae0b1434486cf1de6076a312c44b0c4a32f21c8c77b037e54442b383b91a1e112c02c81d10ad25464ac2839088971d34af84391adba0e540b8816d0252112c04086cf28ce12ec2058cc31cca581210fce9904ee087a1b9ca550b36395210fce392195076e92e912283a30ee40df95110ad205c468795850ef6074455783a500b2020c0e280812a664f2435a83b903b61b3c0ec868883b702141f8805907720e54a8c99f108963b541c8925c83a3531413581bf2a22159c02c819507720e542b4815b33b6546468795850ef6076c7bf8349096a1b3c36b84af1e123aac2258625197a45a495f8089010e04e41f88207038e074446387cf043e2a341b98a1c83a354641dc839500b2112c0e8923a8c4b1d6c123959c83a3244440280592fc60ee475583491e120e54a8c8cbd22d204ac95f808902720fc40e8862524ba06aa312c6df1c7206aa0e8c90b10a2243c45499272afe3dec0e8444b88960de491d890d1216222c3e8862529521cfc9d78bae83b70ee41d281da8c4b315c63c9449195d076ebaa8195017e09ac02c83b9037e54442b48d0f2b0a519c25d81db05cf102c66182592f31076ea3384bb2de23aac1ca82e702720564b1e835122d2076c76a857924ba1b7c71c43918af2131c36f863b284d076e25d96f11f2a0fcc0ed83910af2011c21292ef279a464a173c4bb2de23e541f9953305ce18ac217851114c63aec11483911d8a15e4265859b1e8a41422bcd24f2472141c7e444bfa4764a8c487890b03be22a442893a72bde2d7a1c8c44b25460de2173d83306ae08340ed8ed52fc6497471c86df1f2e67fc91d86172afe2f7a0edc44b0c2e0de20e8cfe300da1f6c439883910ba42e4ab083911c72094c17341bf90b206fcbbc81911656140405d84ff005a1cdc0c7877b09465b74ab681d506ad06fe42c95850ef606fc25280f1094236dcb0a946709a6129c3958737299a097c3b496c90d56074402d82cb07710746a4195c0837f06fc42c81d1032a5b740ed92652c2a0ecca9b41db83a206540df80fd02da2164ac284a309a6076c2bc84bf089a1dec3558d410d1204a412f8e9e8af30c540938341048a023225fc4d3005606540b683ed0252625c74f941f2f45076e0e881952dba076cce5444b97ca32c465d8b9318561a54bb041dbab0a343c42c81bf03a212742b38cc3089638f41eb805909a60654b6e82dd09860ecc0ed862b18ea09249fb8139024e081c93484bf0af235d437488dd11ca1f443e98ecb17de490a2bcce0b2ac61a3c374873f11be236c4339273073617b4c668bfa897f54b47b487eb1fea396c87990af21ee435c7788515046a21a20edc1bf0766343c42c81d102e212742b38e3d08f21134251877b0d120654b6e98332a3e076c13482eb856a0d620edc3b3032a5b7417c92d906b1075eb91960283a306fc0b8816d10b2343cac2877b2c92030c0bf84811c7a00ac91881d12c2a5c74cb0975083a3120406196490986128c24e956d04be07440ea97511d3e180c312813701860b740ad81d728660ef41ca92131c362e2c91d890f1152076c9e786e683b7386c4b2923a83af0ecc1ac41bf85d60654b6e885929e6113468795850ef606fcbcb8579241e36dcb0a872b0e6e1da41dc839503ae124c7718675098212fc75441d78c565bdcad195870c820d04bad92ab1c36076c1068c4b2476243c46288ed165a0de4347909a837f2164175819529e605b40ad844d0986) (q (ReplayFast.packedGroup 6 0x48248e28fb511de141ccef88e523f1076eb3f800302b6343c497817f091a05c42b4877b124e076c3f59175094612bc3678f4912ca21641d9876b0ece10043a597b3107615e4b1e80e71f7a54cc25f9065033a401242cd22321f2472c79b9159243e0364211906488031dac3b3874b2be9076e0018d0f02b624bc493967f02fe12342b385690ef60ee41e1839510b23aac20097b3107605240db886910160d441a6884903b645b41b24869836e5f6c4058239291d1006b7888e50801216648284c32c924e6495e849d094610e4bd984132a6641147bf938d13aa42ec56488f525de0c940728a94891b216424696a890b3216496b84d710d121662b388591a1e1dec001844b28b6121c3e183c31b7a5d74b6e97c095931a546204a8d8f86584a42cc6c90f865604bd746078d5a181a246c72b0f861d9a0ebd6a909fe140439b818f2dba0644ac4986f017e02e4016825906aa0e94b5484ff0e6e1cac3b497e5258e075a0ecd2d70102021c04485690ef607641dc835906aa3a7c15a822530664b449bf41d982b64b5c24388ef0e8e0e541d2892f28ce076424684a30d121a2c42c8a4b204661ec60c448d891a26c252ec7c3077929561778995874a0ee24b2c39d07362d3a192c32510b124be6348c1717a232a45bf875728fd249e60c838917a523d66088389179523be5e88b9d17a62f3c39f839b1495121e47a88ef071a4f6a239c77b090e658466199b3125e11cc1dc48f597a22e741c58ad891df2c7c1c38c1691cb030cab788bb118f1d2c3b448bb87e20fbc04596ae90d315a43bd944101361b2443488bb018223d43e198ca91771b243f5889290d31f0cbd74859982a2f3cbb08b7c907b1d04184999883575c940d54839b116077a41ad8ff1f591fae07a90d528011f3e1448fac8eb708f4ad34401aeaa3f2a001c40100065b740c7407b80f63d5a30ad25f20b214549254593a0e206947ff44018802000c86842eb8e620d5205ac6fd05fa4e8a03dcf4f0b363bea001c07b000618542009511016a5b740ca86f92d7a1204b1083b905d638a4b5f93b8816b483c22d859302fe02d49148edf224102d674e80312a2249941d98e5f237609dc05a925b23ce1f9c11c8a291eb612849234593aa22065426b85928e4f3a7c09446f982260e7cc4646158006100493295111e7e0654086861502de117c078849b01a60e84a26883d063e1cdc37c802d259a13b230ac4010006544479f8195021a01eccb584010006544479f819508bf5b747ad42d78dae0b5a001c07b08be01ec00180c3299a065430a840124ca0eccbae96dd24523b349a546f180aa05da30ac0c3032a0434359935d26b63eac12e8259092600b42cb996b07965d6a001c003257a185463a840124ca0eccc1986af0e4e0654086812906820a0c14586f08e4f49941d986af050a0a34378d6c927711abe39387688c2b000c03d859724ca185495e843914ce4e6407881951f563dac14884c1021a04a4100833b2a8e102c2818bfd0ce2076a30ad2bd0b260654086983d0251164e0bf9649106912fe7a08f570a0e3aba001c07b0006117e2cb95108007135c001440180f6165a001d72d00f6165c9db82fd0db209ac00185e723ce498c8dd912124b64bfc11c84270b25000e03d859707221bc49db82fd0d4e1b64135985d23ce38a493191bb2242496c91e8149047254940728427006e000c9e643e387324e9a1c8c59724c90c9635d92c124dd0bae07e9751060a60cc120835283b71d6c39c41bfa7b249ba03dc059037e561403d96a909fe140439b8453031e5b740c895191a1e5c740ed94b5018202ec01682eb0dae38643558325074a4b8a192d281124e58f2175c2eb08be0ee2175c62b09fe1cdc39596dd072a075c94985fb2b0e0d5caa5958d041a386c91d890f118a22a4476837903be0bac1c5897b17190bae5648add11de2cb20edd71d09fe140439b872b031e0644bf281d708a61dec36b872503b6193c32092cf082242dc4ca41db8e4a1dec35a80b91efe00b4ac697ed2c7a4a020ebd6dd2cfe0d5c0eb864f0c821044b2589952659075e229805709761b3cb25963d039e5634940407b837e54442b3817102da1dec03d82eb03b601ec0df95110ad2343cac2877b03ae0c94357892f31850c960ed95851a1e06fc03d81d705e6676c1d99577296a5464aa294531c360cfc192839b0e7e0e441c689e117310e464f08ae6864b1dc41a7839b174a300460f8757319a13c429c81e9121a33f41929142869f0e6c579433f9b5a0e6c173caf1071a2e8a0ebd9db076655dca5a95191d3e54cc0eb82e683b701ec0df95110ace05c40b6877b03b60bae73682d5863648d20edc3b9074a0ee41ca81bf00f652d4a88856702b6676ca8c8d0f2b0a1dec02c95451c36076c9e7926f121e242c45488512aa60b5417586cf069e101419f95f7278d0d3e7fd951e867f58d42058fd92f32330a175c2eb070e2d5ca51897a85d72d145ec8bdf0c5a25ea16acae117da2bca0edc1db12161e7c3d087570d862da20edc8510fa23be40acd4f72b9d01ee0df95110ad2676ca8c8d0f2b0a05641d9957703b658ec3a5807b05de0bd46de811f2dba0b5470d9735067e0baa16ad90905a90cfe177907d0d760bbc16e876906b218ac106805b22ba5d9446f88db07e64c3c939861526da633458381df07165012175cdad29b2) (ReplayFast.packedGroup 6 0x20446b280e91aad383670682e89e431ca43e287669bab0ba401b87d727a64f2c6b28d3b2e0633126bcc2e91baa141c6844d119a220ba401b93d318652cbe7908b2f046635e2792cf252ce6359a679c049008633ca709c2e9083a107c7094d119a225a4a79bc2e9006e1f6442683671b46367c9e64f31848e0d026b7cd531ab6331460e8d6e88d711fc2354f25829a052c6ac4f21965e368a691c047008a348a3a7c6d70e9d349603b807109d905062138140827b04f46ac813f1a4104f609e81491a492bbe3778aee9e2b04fc0a490029de71de47794f138d425a52784d3b51089295652a93329df73dd40ce8eb49df303e41824ef3a6ce165a76ccfdb20c23fba75fced91d7e3bb40d18ff09d7f06640cb8ebe9de33c94870493392664272771c6ef0dee5d4a76fcf3b207643f276dcfdf033a3b6a75dc1511d75383620a841f1c193b56b1a98609d970a44c6e82969d8b41bc98b820a9d830bbcb3f4ebb826e009c08a942a9d6308c49d84eaf806600dc7e24ea9a0e627547314e99a9722d62158c6c3056124be4978e9a9cbf0b64298461d8c3a592a72dce5b029250c272dd0dd028a3e1a72cc7370a612ca690a915323f6312c5944def9bde482a08ec3210239278e0168b5313c5395ec02802d03e707ccb854e5582023532727ce4f2222107c8804e4f884610748814e4da0521b7c8174e418dbe3cc271ec5450a86023271cc6412715192632494209c4f44fc7c9832f1f51381612c8b528a7f108c29f4df983d21a641404defa40a166c8754cf585c233d2441c417110536de21d8b7a910f1a844434db18c5637fa6d6ca75077535d63a5864f28d535ae3a5864f271a10cc3b44d498096014473e4d4383ba6752699d8432daa102ca6b4ce5aea21daa665c6c3199509fe34982e1049e09fa474c5d911d1332e3ab9454880b1b3c20286490c412ebe3e3936a8c8f191c5d74c4395360f0a475c77506121d1cab445db9056431a27bc4f1253911662ed84f711d5115e22c845700a600b2620c30914312fb63e196e4975f1014c214ba38e9657ca5c5c6cb05e25eb25c1d29507c52496021892496f71cac3b24593b39264b2246c593091a43ea5afcd49032e34ca595cb9902ca2ee2583c091054a23d2564d0f51bdd299e0488df894ab08bc11c916e93ab41cc06b8f0090d300c411c827710d1259617483d726bd242687a83551bde1cdc48449579f92476c1989202926724cc83a492f9cc6166c74b4927a59e095cb22486981d221a426393cc843f1b5c83785f712ae087a47ac239106d1dde3bb912891df091c9e448e581c208e43f2c2770fca24d2434c0e90472343210fd62f043d164e246859290b33ce484981a3207120ee84f9055034a48a23f5c31b06a9086e39b821a8df32e0c3b346f3886a1442312d21332da46f2303c6070336669a303d09303423b9a246c48d281a3faa2bcc68f1885159607e870314cd14068ba828900465db225fc539177902d637980b4891b066c0cb903888e706640cb8ec088bf03d486a8a80864b4f1475841d79022364cb208cf933e63362001c1d70006165c71341d7a29a000e02c800303ae4d420fbd67f15f5075e0018d0f03ae07dcb6e972883ef4dec0ca967f1eb61be49dc40a79cc2393c72040559e7240e40ce90fa8007000c0c781d72dba4342001c00303ee075c05340038006015424381d7241d01560fb81d700aa029e4d98325311901560fb90112146075c001845f01861acc0ca810d02ee29bc0538055092622d43a595a30ed1117e907925b08e60c94c468fcf0226141c82a923d0a2a5bc49234325821a65ac22f41f783ae07dc229856b0e6e511cb6e84530ad61cdc80f834083ef000c0fb81d7090e5e5c0b88db7064a123435599610a0205fc25f99b08a03000c0eb81f71b6e05c41928487091a1aaccb08195208e5b7426c9467218112fe858967f2e2d12366db84530ad65e5c24699b10a02114c094817f0112021c249820b2e3a19d4bcc92d0891b58d41f6808509a65b120fbc1d703ee05b47028db088e731a45fc8389177507de0eb84530ad61cac0018db704b211cc0fb8607199622d4bf24473838e114c2b5920f0e56056c135876914aa18ac49788f52242496c8f3994f029653821b0c7c329bd075e02c81d683b70e5c5c041d99d9a4314c3241d78b2e07640eb8d0f0006063cb5496dd0e6e076cc0892e306ae0e9411f81cf256e089c320983c83b7063cb6e8487211643a40cb902a83af07643bd96a90aca075a0ecc1db02e2159c6878003091a121c192920921d247140ec817f06c23ed436b84730a0e47e20ecc17102da0654b6e81d902510d860a5817f2cfe3ed47968033008603640db880b10920d84b7d850733be48443dd91f8891b1dec2254325890e4824874814b238a0c9474380df036e202c4248365045e08d48bc962f22a10c96874817f1e7e42dcbec8fb51d56480c796919f0066108c021823925f9076e2b4815b091a343c3bd800314aa076c061949b032a130c25294f309465b7416e98ff1a82604449797c1124e23d44b286950649076e2b3877b0896123452a816d0ace15a40ad8d0f0ef6000c49781db032a5b740948081257a519cbe08a55124e259425f99cb0766619225fc96505223dac1e186250e961da431586412546327c0ef8bcd09562dea0edc003091a29540ed817f1a1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbb6149813d0bbe17941768f4b04110bb604783c30ec20a4c10a429590220ba401b85e10bc6539471e859732563714707914e852704f404782e907ae1a0439a866f0bca0a5421b85b908fe331414b83c30ec20a4c191944731060d040aa81811b1e539c2a580750a26049455384a1094a0bb46ac8d6306be21b44e442ed9b2a383c6c782e9006e453c6e24293811e0f0c3b086810cde04f414a847f052e177c2f282091ade0a4c0c0963116bd0a4e1e187c3027a1ca4a53813d052a11fc662808f07861d8417483d70e52444c2f286810cde0a5c2ef82091a0615ec6b783850b72130c29b83b90f620e5405b829305da167467b88ad178a334c5f142ed85d200dc2ef98ed17950a5609e82e907ae1cd414a9255288d0a5609e89650bbe179414a80c304110a56394813d05da340ca53829485db0ba41eb9254852b0ba41eb8729011e0f0c3b091130cde19dc385813d0bc215ec1dc87b1072a02dc1498295178a2f74a148be2852b0ba41eb8d8d1e7200dc9e1914f08d50a4e2ef85e1137a26b4aaa89b4842b1a04337829305d20f5c2ef8dd71b5e38ac6c28aad1f1504f610a808f07861f1439a813d052a15cc1a087c3086e1a042ef866f0bca5b1c9cc80831c110a5604787610e6a511c3e184370bbe5b1c9cc8083052a082c40b8dd6827b085404783c30ec20ba401b83d71e72363409e86ff06460bb4c418d8f0e6606446c987008e670ba401b90b70e0333b46b4914f1b850bb679c826b1ad236bc6e196652d320bb40a494ee8dff04f404782150ae758c4bde810d1a5d04f604783c30ec2085439a85df0bca511c2b98209040e08fc13590ab05d20f5c3948735288e444c6c68f39006e063c1a1813d1a4636bcb3293cc8ae7023c3378701042b0f0c3e2821500b2023c3e185852d8e3cec1bd92ae842b016404783c30ec20ba41eb87c50d0219bc2f286ff0302062c2c28297042a539c1bd8aec842b1cd439487330ae659542ef8341199258c4bde813d1a6e008407f8ce706f634a4174803715da4abcb2c80d3053a261410a46ff8e6a023c1e194470f8a1ccc2ef85e50bc61ca42c286ff0412081c7fb90ab01722bb46618f850a4615ca37fc08f07861f142c2866f0d020a4c37f88f10b0a1feca75818c8dff674437f87fa902f0ba42ef8e2b1b0a307466c47fb8bca178c2c28cc303191c060ca868105261bfe85b8cd08a7f16e42ef85e115da599a235cdbf1b461b7c6e443858286052468342ff92560ba46b88e1d1b16346c6a78dcb046a24a4b5d408f85d20f5c2ef8f211bfa3c9417f8385021a364c29f89f508d643b4b2f8a6502fe29a471a808f1ad2385466c92e92dd914fe39a8087048e0d04bfa446b870a060417f438585fe37f439487671e420ba41eb866f070a11acb2f89f50dfe10e403a808326fa0d0c6c1446b9bfa1cd4a23965d1a061ca43b38f251e421a042ef866f0bc214fc4fa86ff1ac211ac11482432a8e0a4c662845b07721ec41ca80b70e02366c66d8d151b0e312c02381c900d63432380cdfd13ea090c1148d61098618ac2ef84a5093a33b47068f37279e06fa29fc38505fe3c8417483d70cfe19bc7118183091e0fae02c93d4870b0bfc0ad87291bfa3c8417486810e6a177c2f285e3288e597468189a91796330c8af83df17822eb445a94a715b2121c92c8bd085ff37f439487671e421cd417f838513ea01d412383411e7e0bfc0c7438585fe37f439487670bbe1794709965f070a380c217892b0322555c6b48dc31b0a204483243859e420ba42ef82ff2cbe0f5c8768a651e4a1ca43b38f391c4235a470a87b1036e000c4058513113214fa17fcdfd1e421a0439a85df0bc2205c1c283eb13ea1bfc1239547068215ecb1896610ff62d7c6908d671a760bfc6b1851516550fae3408735070a205c6fe87290ece0ba41eb867f0bbe19bc2f288691c0610bc38083eb140a123c66b893f204e0d041d98d5f165e359469d82ff08c20dac5cb493f99ae0ba4135893f1ace35946b1968b078e1f9c43185392dcd24fe6a2819b0766357a495ccf326763652380c8690d021cd41c28dfd0e521d9c79085df0bca1c04813834100b20ecc2438d5b1a7e066c6e74701902e21a40c58dfd0e521d9c38096472d2e0494553933b0e6a0ecc1a948699c261a0439a88171e4a37f42ef866f0bca24fc1f58a05052e335c8138341165e35946ac82ff1aa6593c6ab892b10d12cbe6a281972c6230ca502c18b102d24fe79c8e13102e3c946fe8f2105d20f5c34087350bbe19bc2f2925503160a5c8138341165e375449f8a05134e367c663832f1a3d30ce695859b1a59205e6fe87290ece205c235818c902f344439a94470e521d9c790881700b20ecc6bc8d5f1e8a30ca40bc7290ece37f438082dd0e6a511cb2e8d030c563c94790826b2d2237046198e1305d200dc40896691a8a360408181230fee1fcc40b8deb046a5a6a6f5d9850fad37062ef85e117962f345e78bd10e8637aa688ce131bfa1cd4a23965d1a063c8479c8b2f186637044d38d109af31a0439a8385090e35e27a2c19b1a89370617496691a8a36042838dc11e835aecadc96fc9e7f58c46c1c7b12cc2000a5afcce7094a2d7a6b7d14105d2177c6b74d819b06166c6c04ddd85d2177c6668d7b27a2377279dc5e50bc616146928cc2998b20446ab80e11989335e66b8cc49e73) (ReplayFast.packedGroup 6 0x2e1a666c76b0ece18ac3a58971183d1ea6a5b87a931662fc23d4c68f09e61cfc9dd878111f249ccc3a880727062fa43d48b48999316042bf8cc918b61dac3b3862b0e963072664cbdd0afe30cc62c8bf50d1e331ca6f8bb6998f059439f830907124fc403c88f90cd2623a662c6bd19e930ce34d844129be1dac3b3862b0e9625c46108bdb02ca0e2403c4c1d92e232ca5eec39f26512f5635d995c976333941e1472184a654343908948975b519ca5846edadba2bea00bc0170dd92bbe00b8aee96bf005c7714b2f802e3b12595c0171de5117e00b845e843f005c10f4ac7802e5b82560c01726892ab600b9960816b005c05a4aa7802e48ca540c01721a929a600b906294cb005c998444b802e112a41ac0171069282600b8fdc940b005ca5f49f5802e40da143c017050d27a600b8ac6895b005c25649d5802e504a4dec0171efd26d600b93e8935b005c7674997802e419a4b2c017273d257e00b8ee4929b005c54046d3802e1b4a2ffc0170bfd250e00b894c927f005c4a1492b802e63fa37ac0170de924a600b909691e3005cc0348d5802e4d8245ec0172ea5226600b950290db005cbc44869802e5d2a04fc017013d20f600b96be902f005cad04811802e5b223fdc0172e351fb600b961c8fcb005cad54791802e4b1a23ac01708e91ce600b95ca867b005c19e4735802e55b2052c0170149043e00b810e8e67005c9754729802e4b52344c0170d111c4e00b87388e1b1a3cc9347018d3a1a6c58046ff84a650fa366c6bb0d7e32d2340c71331ad161e2c392988cff005cb714677a8865bf2337c4532fed181e0d0901a8bcb2b045ae912d1691178e1c48c1a8bc30c441ab45df85fa0f0a2ded32127050c961928f888b5f567c0ef45938476517a2b9c40d1aa914fe7b88f88834f14fc3039071034e3bf229fc60721f5141e396876688d70e2441e444f8b2612e21c2c7371c7d05663bd8158868f02b44ea4343827e5ae217fd31d286a4db2174c4cd20d90a560199362802b005436642158e8a39aa0f2c6bb24d9075e2bf844e82b315ec6a0413d8d3a079207dc743258502de07087e4811f0084bec4017ad3a005a03fc38b13d1005e047807f076e056403f80b7011e04f407d84370b8e19bc17483d7002e06143e1937c802f056403f8761016e04f4047815701f61a0439a85df0bca511c00b93eb26b6082410a407f816e023c0ac8157027a03ec21b808d0b8e19bc4cb82e907ae1ca403f87650e1a090c123937d030a05ec6eb8daf1b8636646c28d131a8e09cc4af40b7811e04f4394815902ae02dc1db807e816f023c0c385e50e6a511c2ef81892d2e0824681834702b214dc09e85c1016e1d846648ddd03ae1f0c14a41d7ac1a160c9f540b7811e061c2f28735288e177c0c496970412340c1a3815902ae14dc09e85c1098619bc2f087290f221d94386853f284a0eec05b83951bc6121c67b8bd717c655545ee4159811e04f439a87290ece37f44fa8243076a0d4a09ec08f0e5205640eb813d0cde056404786810e6a177c7168761076a085417f8185052e4adc1a942ff8e6a177ca2390d8827b0d1c04781590e5204f40ebc797076e1d9209ec08f0312061c2de85370cee1a0439a85df0cde179414b94470412340c09e81d70ec21c2c02c8295811e06c42ef85e1090e1ec405b85a1115a22ac3e8927327060de45ea8bdf0e7a635a0ebc08f0e521d9421d866f0e521e440c489650b7a1614c588ed682b3023c394876702b20d1c1db82e907ae43b433787290ece023c34083b51bda38846eb8e151b5e141c689818502f2336414b8d4704ee11841b58ae482b31cd40478187288e06244b287290ece37f4b2e8d032d2e18ac02c85df0f861ec405b81d702b2240447c883124e64e0c2ef85e117aa51645d841d785d2177c5da83df17b104f639a94472d2e259417483d71b4a34246bd8ccd1a3e451c6dc408fad3a023c17f8761027a0ba401b83d70e6a177c2f2829502aa0e141a183412aae0914b288a4104d636340c88d931ad238ac6e18cf903ae38d40a4823d1afd0e160478295027a1cd40c0818b06860d044d98245154e03bc71e96dd11790d0e14a9631117a04f214ac08f05fe04f417483d7070a235414a8fb3031e0d0c45e4295827a023c17f838501fa10dc39a83b3052a15148568352852b0bfc09e808f0ec211ac1c288d508fe666c6b78d030f6215ec07e85e10bc664ac57685971256361c14a82371c610e1609e999b1a061cd404782ff0ec20ba41eb86810cde17842f28d8d070a43b40c78dbd032a0d0c13596a31b0a396c6cc85af14110e1617483d70cfe19bc2b9848f027a666c235808f05fe19dc34087c30f6215ec45a83850fda37ec33f8aed164a20b22b9c059011e04f423587fb19a23b0485b446b8f8a0bfe09e87290eca358417f808f0096334217fc13d0e521d94047843b2d1e11ac17f8e2c88d71cd4a23834102aa37d217fc13d0e521d946b0968f0cde1e4404782e907ae19fc17f9623091e4694ae68153070b02ec0c18f8485ff04f4b3a83850e521d946b0866f0f22023c2f085e50bc611ac2a281550b0a64ac66182fe88d704f43948765011e10ec53a968e870b04f43948765011e10ecb47854914e90bb62dc8ee0852710dc2dc95ae827b1cd409e829305da511c1a082e907ae177c2f28f4b25a60494102807514d1)) (q (ReplayFast.packedGroup 6 0x2e5c1a1884b2e0a2ea61fb8f1b07623c025cbc03700a23d347aa8417009a3b4c02783571e1608bc09f8019003e49dc799832f1e0e4bbc6e891b51e360a2472145b180a23d340268ed30a2a3d6403b80730a2616c47b14a4f809e3c2c115804d1da604fc5278eb531aa0c8cb4396a4949f0ccc3fec7fd33d11fe61178d4c8c871b24b244229929e0632076cb9721a62ea45cb90d30ff22e6c87f9019210206948d3919902123e9c0768e7f2cfe468c165833114aa56f2076cfa7172e434c3fc8b9b203242048cc810923460cc40dc95bd1f4e2e5c86987f9173643fc80c9081034a469c8cc91a324fa1fdc3f480ed009608a452a8a4f047a4b9c04682cb237e09acb53864311dd2e6e5cb8b9b21a52fa619895bb24f92f76b6e9631175b147c2254a8f829664423fccba91f4e46648d18b9b2102272c3fc884d028a0cc41dd8a8f06b9249e1488f6b1f56249a5d4c18723792e6e0be91bc973300acbb14b9783620f0a5adc44b2c612a3e1a88a5490db59fc24d886d216d24c64988fcc951706c47b6859b30d91f0606f80d71df908c6117823123dd0c86190816b28c506ee2a087c103761daa2e9c1331cbd06ee2c58653151619540dd85410f82174a545c5410b1614ca1bec7d503b20df40094a47948e2934cb79342950f2a2c52c89711435259e5118a6112e22a42245c48b172e19343e0857f12cd122e5cb864d09c61a943e084df150e2a3c026801f0036013c2bf944f31ee1d7cbe4835709160c6418886d316b52a3e5438b970caa138c3e080c10afe2a3a543c7c10f062e5c32986550f822e6454383b121e92e665cb86530caa1f043af81bb009a013c37c4b978f824dba5c5c43b328e02325c2c5850fa92dc61c4838b15792d865d885d496bb12a44954b5bb11a15a40c74b4389522bba57cc8c30ec92bde9c4867e95d32bdc94f838d07122ba257bcc0d162a0e1c5e34ae78d3a5144a44827a95af1d344fc952e95ab0ef41e18395272d14ce0268532913723fc445890110f620c4279869b0e7e0f7ca9e945913b65d24a9c8509046e109444d4a8d88b60f5cb788463087e13049d284b68583135c352844d0f862a341608aa7289616449864a758f861d343b294df20d226dc3298a751ecd2b4e1d28ad69587059427999148ddb14e43764a13b086014469949fb82b639ba44bc1c117b921e602c8879175230dc44b8c39041e2fa4b968af726f65e1c5ad420f87360e2448f820f11f2242c94b489790f22ea461b96df074e30d444b8be907125c8447c9357255233bca608c2e912f30dcb6f8c350d1e0e9c43c8ba90e8227ecb9694bd06322bdc9bd816b02de0d4ca718b5b2dd2626c48086bd05c25774699487990f230e4ba789b32f6e662243ccc370ea62d6c403890b0fa21cfc5f794a929c630d4618887915ed1d4ea6283a52a851c461288309070e1472376c8a50fa6225cb2d93710b4117963e185430a8a36b21b0c74d0f860d843b28545227911e612e951488db11e423686888b5316a437245e39856331c5f24549844a51822a3d7d903190efe1de96a107850b965d690a885b70b6c37285370b7616a42a085470a924c241df857f0aee2f743a9877f0bc6303c1728c430bc9178e16d86e50b76151c2a485a926120efc2bf857717ba14dc2a087530e221a3c2bb857f0b7616a498482e50bc61bb46638b468ddb059439f868f072e5d849838bb685cb15242a385410b5216ec3a6831131fa511c17281810dd91c4661581d1192a0594c3d87108ea71d4c39f98d711f249ccc668a1317ee0bfc5f44a138e7e635c47c87a9a4e64f8a3a9c1d10ea62ffc6058b5519962fc23a9c75318c230d45b481650d361104c5f87192f091d4e39f87570ea64fcc485933710a21f4493589ef18862c4a3a9c4f10e7e2dcc5b081651432663c6f0912d0d620c1c4448b8515961d4c5a143bf956e0efa388cc4316650b6e3e082db0c8a1dac16d86450f821c443e085b90ed51c462a385490e211e9e39683528e3b1d34380c67f25c5161ea4f923485b70b6c2a4854714ea261a16dc7c12dbe0b6c2c585ab0dca15dc2bf85868bcb1c0470d8a1317ea331c5db45e39792622c5bb4587a8b61e9c2f8876b0c561b24bd794c317ba178c99483950b0e1794663912d15a917965cc8be915ce50f45fd4587a986161c663912d15c62b4c6658abc8b0f1dac31581df0eb2179438e8bf5172e161c572471db17e30ca2f2cb59158617922f1c7a91736530c39f85e304a60e5c4f7807f143e23e438e8bc924e61e5256bcb5d1715178e57c829f0bc62b5a5aec86d09364de2561ca1312e2515414f86bf1ff91ea65ae8b71158650f459d47a78f82537a372c6e50f6a1e9c372c7c50b0215dc3d48c1b192e15fc61e8bdd181a1b9448788310ed61d9c315874b28b23222372c39b19261a4435d999518c61dac3b3862b0e963224a2c886711be0f0c16e86e50986384260dc7c50f5215dc664857f18762f7460594df0ed62f143b3862b07121d2c60d8c8699933324347873f31ae2404454876b0c5663d48ae4cc98f8a15dc3d48bdd181e15dc2bf8c3f29be1dac5e487670c560e243a58c1b19151ea63e2857f0b022f7466487a9199a62cc5f94ccd8f524b744528911199a30a41cd9343196a1dac5d1862b12e232ba666d2dd114e4e7445186bb0d223334390876b256a1d9c315874b12e2) (q (ReplayFast.packedGroup 6 0x2acc6098628855304fc3fc401d80da298453f805309860144027801f00ee00742c18a231a4a0fa422086a32a264ae45488c5107be51f46369181246e28f430693411545007600e807531be1d443c789630406271c54881e922c901b602980730036007c03b806d0b220aa426b83c715761a8c2be951307d26744094981a878f014c15484d7144601b42c88a3d14fe130c612947086b7012c08480530986013c026918920b25064ce589a5033a0ec40bd88fb01da299c75042a980da1644029807100ee13b42bd8a3d14fe032e29c99d124bd01b62298a7f00a601c403b8d4909da62bc51e99d12735014e03680530efe0aa455980cb038208ac55594db0b1628d42c493bb14a1032e3bf805300da0aa4a6d8ab30196167c42789eb055a50cc2be8a1713362942156cab300960134555820f1b6a26e40c394c4855301b43bf804b009a0aa4065835b055a52c21d0c05914864d6453c435b8efe01b402982a906b6032c025810900a2013c026817d030e06247f6906b1dee0ec406e8a55265603b467486df0742131420b84cb140e55743dc8a6a8743012c084804d236639440d18e5286b7032c028804f009601341ad83a102fa41ac1d8874e8743012c02694b1146e36d41d0884e86b7032ca6d835b00a201c40258993123a032c026817d20d63bdc1d892f501da4d6c170896286b7012c02682ad946e36d41cf884e85530134025877f038252c42c4804b0efe01340e08a3700ea01cc03b8db500e20e7c009422b80e601c400d8581327e50ccc6f953080db1dfca8040538efe1ebc03686c700a2012cc9686872a5e012c028992d00a608ac4fb839d12dd08ae0258051325a014c523406d8efe1ebc363877f00da012c028992d08a64ddc227862b0d92221c4b3406d8f5e1b643bf8051003e012c0268077021240f4910921d082e01b47df835b08b60ab41f4921a80db01b419187af0efe4884028921d082e012c08480dd009e45f4026903d05521b640398071008201d403b8033027619ec91687f710de3ac43ee81a309a248bc116822b212a5354076922b329e1bbc2ae8887148901b63d7877f2442014490e84170096042406e804f22fa013481e82a90db2010400e807500da5804c6a8fbf006604ec1e384d111062204116822b279603b48ad970d04060a2474743c7809a40f40258109245a068c84a94d52456157452692f713410d6e06e84d111024f2c0d1970d212a05fc747406d803e01dc7fb915b00da0fb490d406d809e45f4115803500a248740258109009a40f402083c700da63547df42ad88c248ac0c58e8e80db105c06e813b00da220c39f8873275e0fea154c7af0efe0aa4027804d267a1cb41ad42a980960424028804f009a64b4029898f05520aac0d4900c8553012c028992d08a629643b98053131e10fc9bb8a1b0d9204240278df722fa0ab415497af12b61a7c33588a5133d291e1cd8397132527fe027804d0bc11ebe3bf87af00960144c968453089e18ac9bb864d074e259a4cfca1b25ba296240ad6a52b1626fa3d7d37700a220541ca877f0096113cc96862b0c9a114c02c8a870f5e28444ff86bf32b91ebea5b8a468eff1ec4a6d87c50f5e1dfc66b8cd90d1e01344cf8a6113ca0594b9489f6933f032c025804d0af6157497a899f076a3cd266cc7c50f5e1dfca6d8cd7135625ce4a5926f100e0e6c4b9896e99af1ec4028804b20922acc065859f13d64c7c1078a51137215642254cd1809e012cc5a484f80360064427477f8f5e1f143d9877f00a2012c0658601325925f6028804d1cb11ebe02c87af0f621f1453c8aab29b6012c0268abb19a2286c2638bc31476335c4be8537019633dc2ae83951e69335e3e28585019533463e2805100961ee454e8cd10af6032a668cabb2706242c99b8a5929ea056c0b2935113e51ebea6d87bd0f5e2aec0288815153a334451d937700a2205454e86bf0eaa286c997859114b1334635f8051009664b421f845328ee2962314c051009e2a8c3678628999b4d042cb4ccb80a2012c0268ec6999313e43bd923498c31aac9c54c43832263ec0ca4211a9620d4410840f781ee031261dc74d062e1c4a61cc0c323851656025805129b616546924c378d661a2412e8e04986b30a45f18387166130ce3a397a698631b0ccca4c2f89e61104a3d4c1b9146243c682854e97f749cc9374ba9a20e3d0c0ce90408b9b1b942e649ad935a5b72560c14901ca4c9a527c239047a1b8a04fc09f0155245e0658fa0900740b40cb90ea8ffb2bdcaa0440d8f86137c160859684434e3c11292690da20884131840d1f22399409a95348b631a6c8644415866a62e21a3c5fb25262b021a1c1811ebd0426793804d1da60d0c48b81090ffa3ad2084c04d1da604240c2817f1e02065c77441099c8600c41a180511e9a007c08483470b62106c20a8f651e8e568cb7b8f070bce293a2d8c917009e0134785822f1da604fc93b92ec8213245c1a1804d1da604fc0bc8ee9021204c4401884d258a16c25cbc1850785245e48b8eb506623cca48bc32331a916c60d280ed07623cf21a1c5b106860c8c026804f003e0d5cc6a872d1d6a1d941998b971e0e568c7a343438b623d540288f4d082e013402783591da63c2c117813f24ee0d0c1ab884b0622245c5d487dc972f3d54026804f06b23b4c0288f4d1e1608bc09f9277006e) (ReplayFast.packedGroup 6 0xe1600983848c2b004c91845cb802628522e2c013213116de0098f668387004c0e145b58026230a2d5c0131c0d075e00981d68b4b004c520459580261e5a2c7c0132279160e00991368b03004c494457d802625da299c0131cd913b60098e6689d3004cbd844dd80263992268c0131c8d1316009872488c3004c4fc444f802638621f4c0131ba50f1e00984e88747004c6d5431780260c5a0acc01302b103ce00980f28743004c26e429b80260a6a1bec0131a1d0c3e0098cce855b004c661422b802631d2046c01317f901de009933480eb004c5cf407380262d4a038c013156d014e0098a9a80a3004c544404f802629ea026c01314e1012e0098a6e805b004c016401f8026023200ed42f098e1e1a00cc923076636d2009c0530026007c03889ab0032136c555401980e2014400981c1003a013c025804d00e63344168892313d60bbc0ad839b12a623349ce8913003101ce1d280508033007400c87570f3d01c6028804b009e014c261801d00321d5c039868f00da0b740384073803a00643ab8053098601d403682dd00e501d6028801f0d224fe4a668a1a80e70144027804b00e30e94168406d8d764f82028c01d003201449dd805100da1a3c02984c3003a1aec00c875726da243c45486e7002601c4c77897505c25cb449d407180da01444b9801c80db004c02984db0382012c0268a510aee16247ad4051803e00744c786c300321d5c1ce9319121601444f98851121e004c02984db1556135450d8691009e01343908a5913be1cdc1ab4051a66e004c02984d5003e63bc4cf401980260704029804b009a00642df85b51eb5006600981c100960134a588019003e28ec009801d00a6136c26a858910f228d417f8a26803f004c0e087bf0455004e00f80190026014451340138096013400c801f003a1e642cb806d073601d41b4807300ee01c4009885915f60ec402c804f263e059451d8ee7143241e47f5907f21060c3c7614051803a014400f8053339a130c526938300df24443e98caa80db007c02c801d00da1d5c4d589d1251227ca036c019009e23644e74051803228ac00e801f148613d4ce68a6b0d7e17643ab805914f20134b9489ff13b226a43a09468803f016400f8a790e7e006451584f1003a673453586bf0bb21d5cc1c89ff13b251a44d4401f803a114c03787570032014c261805100960134ce882ad003e349426087c300da15746da8fed0362553c3cf42ad80de014cce6801d0f32130c26b82ad17860de2156c01d0eae014c26186bf0a7201020f0c68d182501be00e801900b228ec02999cd145e130c9c1890b12221f443e9806f0e7e51c42d194e310f206c4c37893680df007400c8059147605cc4e7820f13fe267200dcc070b390066cd2801d0f32014c261804f003206c40e0806f00360df429b8591199a4ddc15685a3115649cc9c18a4d03c228421bec591009e00743cc801903820144026899112fa0df400d806f0362014c2619377055a168c45592732706201c4bf83a511a10ab65218a07299229aa00dc0190382006c53c81b100a6130caa782ac86fb639466642ad803a4e0cce68a9c82131694948880680df042400c81c100360df403a807300ee014c03884ed315e004c026804f00de25f41ab406f8096013400e8799134a3fb402984c30a6e01bc1568cf7074205945214109a6a200641be804b021205f40bd804f009a3a8490991892832299c1d88b9a86fb00641da90f48037014c038807707d100661d1801906fa62bc00d89ab02ed0df62c58053093234941d18019003616440bb877d078e4f5403980710096013403a807706fa29a4ce543a380a6012c026844f074636d2227c04b009a248c665851300a6164422787d508ee11fc6da88c10766272454b8ebf031a21c411c98d5109a0c8c1af444f80a6012c0268d25170a0f1e3de83c687d31d2499e94a709d90f1e02994330e924cf469243a38b8a16d42994041a54e1e6a00fc6c91a490076029804b009a007400f85b50b7e172c7ad401f803a1f0c02983a30c5229fc038807709da007c02c8aba803f0e8c55986b900a6130c34783e9003e2a441e38c12803f1a3c3b7845b0d7217641d1892100a6130c028804f0082007c0258c61216211dc5f7889f1202240c04b88a90fa61b9c370859d0e3e18c4319853d2af90fa61d18ab30d1e014c261862b0dc20f1e49c88dc874700743da87b30b2a1e9487a401d803a0f1c0e0805100360064025804d0b1e5fc44dd83a302ee2bea1e3c053003a113c2d583e9078d113e1f4804b009a52c21f4c01d00a6171c2db8533147a014402683e9336a49321f4c01d00a616dc2e39260878f012cce7435b8d2e30ba00ed5090039032e02c858480db01440268614803b29fc1e3801d019628f200ec3c700da298400e8abb009e01d403b83e906b652dc511934126ee195a1adca7f003a2aec1e383e90c9a2acc347835a87d30144027862729a62a8a1e3c44f08c2271c00e8abb00a6130c038807709da2acc23b868f2b9e24041e388a929d20fa431599351545118600e8abb00a6130c03880770e820f1c1f48aa3089e13b4559847731ae1a3c35c890111521b843158c60889f01b400e93bf00a50fa6028804f07d218fcc7c43e980a601c403b84ed08ee11f471c43c780da007455d805309862a4434a94a9120222a4cc88a2326ee)))) (q (q (ReplayFast.packedGroup 6 0x5ca4c21952b02560fcc63e85390a310c8602c8121112e30b2189cb330d1a048457a80950f122cd461189e484b708dc09080952e5a2d6435e80c30bce3144c2a94a9120222a411b8121012a5cb45ac86bd01861acc34685e70c5a077c12d86e705ba0a5c7b58ec884b7048404a972d0c5a077c31580c30d66179c2618ed5308508de02c81cb024202549bd8c2d1856533457a8d3d0c5618b42d741cb80b204845d381cb17ca2f9c5f788f926ae27f20e5cb4702422e9c5f2972d15c60b8444b8bd30396079e02c8be683971af434684f30bce31445f79325120223e4315862d13ca20cc9ab8be1131654ac05e8bbe824304840e58be500b22b8c128868d06d2179c6288e1b17ce4fc447c93572552660a0e5c1210bce314418481cb166632dc5588699070e094402c8cbb27e234f48058a03120223fc1ee823d10562104cb993ff0671072e09080590d1a1c446638b34824301641b480950396533409041cb99761a542f1412182ca0164279812117ce2e54184816faa1a522c42b41218d1a05944f2409582420254190825b00b2079c22084f3097618ac0e585e70632518c0ad816f2fa2228c11b97d30d4e284c67d8cba812b079c0e584f300b2025461692dd046f0f7c3a288a311422294418888b120654f42878335267d079e04a8bf52e5a04820b4c443088a1f2204ac4bb03961d1418985e902d223e404a80592bb2316a04ac16911f2222443b84bb062617ac0e581e70bd200d4184812104d61d14220833709e654e44ed82370a12118c0718335084e0dbc3eb93cb2cee02bc04a977686df016455c431382d2072c45b953d06250cde1c4933e86271554151c38926c905a60e5816926ae61620b4c05918b61a546634167847a4ffa090c4bb03961d142eb877306de13cc2ba8a21143a2c045fa869903d20c241c382510b620c4ca059973050208ec0b4853d016204843f3833911e6207c421883f02ce20c495487e10be657ac1ec87cb0fbe0a8c2f243139056240494c855482d309441c3830903d21a643a287db0fce05a41898281105221049ff83368bcb182c10c43138a7a02c20b4c251070e0c240f486990e8a23cc1898169016116c627984270842220a29ec3870126111429e457583962c8c1b783df0d2e110425d81cb0e8a25744b080591c3615d459a436f839616c41b78b23296e2cd22d8c1cb0bce2c040f4836f18b60e342d88c2306de316c94c81c1120220ac1c681e90d3201e4334940b26f60b745b289870f5a31622d8c36f0a9a16148a882092b7e056c92c4575a7e216c448088ff106221ec445953d08d25d2411b81e70126109407193d6897725c425d455580b2316a25dc0590396316c34a8d3d198e2c04b968bf484df0bf4b2b97552c2e1fe42da86550b6e56020e5cbb7039612ea11bc4f307be276c0a3850883971a5c1ef8441138227142eb92dd12e24f7c2ba88a3114222943158237084e21ec445890308c654e44ed84c301c6051c3eb8813039625243d186b717ca09bca548be684df1efc35187068397072c13781ea89772edc5e984bb0a6e25c43b6862b17ca52dc5f387490f6e1d8a25dcbb709e6179c628835b128a130c25d862b296e2f9454f8be68a7b13cc128830906ea215c452855489772f4c2638bb6887f308c737438384ce05bc1c1440fb1820e6ca6e43c19746077a174d88d102e063a16dc4d5216d0b0602c8b5705821f141748b550376122c0e18b4b05b62d2427884db0be21ed43cc8d2716a10ba63e2805916ae54245ac8bef120223e44629273319a2d2c2c585410ed60b642968a2d0c560fcc30842c1aa122d645a7805916ae1cfc1608b5514161d540ef86bb0d1e573c47c92730f4227845a589030fa64d5c48088a9106225b44b49279081e54ac3678b4d0c5619049ac927b264a649c5a8819b087e110c26184cb099a313c2d084bb046614f4b3f82e925de517c13a8e8085832d3c160805916ae54245ac977316a21cfc34a95cf11f253b4aaa92730eae077c0f2c1e50f410b063e184df00b22d5c1ca977316a21a54ae785e511f206c40cd9357078253d417e869f169a2afc59b82c1287a2d222f2c05916ae54245ac94a12b9e2d2c47c85e524e65cbccec40bd984e2fba046c0bd0119221e5c185ba91071d0ca1c850891030a44ac1817b0ae11b5636a8190821f043c40b818c90df4c0c13048598a7a1f6a03ec72d2ff601f2427c073089521363a6867e8c4f054431382288ff3585c21c97ae8fab06241e147bd83f660423dcc10f025103c607889e88f6b0b6c2ea43af8eaa0eba3d9c39b02791ebe3a5968c8f4b10142a5479b837203ca3ccc1c30f861c3c2ea8303060201423cbd8750e460e6ca68478f8716094457347018ca207fcaca45ad8f8e16b2363c74d0efa0e7c36389b70e011e1e48f93648eff162c52447519cf6433c0708e608e9f19f433a80f1014917362e697292a36054446c839f2e5a06f49bd83bb164e42b22e6d51b2e520e7c18c838119e217942da876a8b87054c2d245bf82a625922ddc6c3312516b62d685bf0b8616ec2e64013802630ea392c013186d088600982208e43004c5c5471f80262be2363c01315ad1a7e0098a748bcb004c2f2436180260d8223cc01308f10b6e00982da8cd7004c7d0464d8026395a324c0130c9118c60098e3c8c53004c4f140038026000a313c0131411) (q (ReplayFast.packedGroup 6 0x1cb42ca8764868b389c7d843218c9e1daa152c0c305222464c2b843100a503c625380f0829b10ec288413b83aa187208ac22f03920cbcb4388ca8127024c02490ef0b62485a024c093009240c408a8f3301ae068c26a8e8a822b485c0a680931d16038c238409381263ccc02490311f02068c08a908e8127485c152920d0a7a12c490082a5241a0124818851501263ee409d8033068a0c8472a4345854a024cc3842a5843e148487782a50b32012481880931f7204ec01980451f02065c0cf908f23ee5a84076834527a614840248575240e485c7c084170b8d14860e0821e895359fc0c64295902e05da10fc4a9240e0124818829521de3e040cb819f211e47dcb5080ed043e4abc1a292170a42480420b851321de039c024903101263ee409d80331ca9087e024903121de067c8fb8f81032e423cb5080ed242e039c0498fb9027600cca3384b1059648048bd8417045a0fdc3fb867b064617a414e80ed009240c40498fb9027600cc0228de5130a517c90c826b0cc2091c10f820a852b484c2549207009240c40498fb9027600cc022817d0312423c74581a501c6485c8fb97010762480407691c7082e08e43ee82951002144ccf444a98afe12a4847457f822a15d602485f11f0112a60249031034615d490b4093812612a229ec42308e113560bd908e8953484c8778049206206040cb908e854b039c1529206868b08e48e342a581ca037c06c91a31d163ccc26a860a8127061c909408788364bba024d217010e0544b5691c7068a423c04985b30a4636a4b5a8fb9028a5c0490080492da2481c15282951d160624b558236854b471c1178239047a08d4190917b234648648ab853d23fd0a5614a938123fd024e04982a50afe3a2a238c4a5240d024e0498e8b054b021c0a6c1892425024e9068093240214ac15296dd0062471c906814d30e2178c25883212de23ccc3eb83d388b65d62049c345211e024c01891c7241a053404381512d5a3794024841907a628a43ee87d90fce1fdc42f9677016209ac22d8b5b1f7261c4b5d982522ae0c8cab788bb2c5e48642f3917b0c1a18e21e9d1c707a60c84c384345810e04560be9212810f04549098599010e0d142ae891508030e9c2cb4345a1de04541a29415211e06642ba4345a1de16c46f281532da6423c1a28da909623ee4b5a96ad2402009c0108049238e066c7a091f722ae0d4456389c31032295490c841b27fd0d16b698471211d045608a9201096204549008401241a0a9487780870b6249dcb6e83448803045490096d3211e43bc0cc84b11e6504568778de5009210040a996d3211e36a47dc8033238e06640cd96b52d5a3ccc8fb80270042045438989c301da2b0465f841b27ca206490c4471b2b63cca200c0872dba483420c90ef009216c41a2cfb9006643bc906814b30e24f4c190d1c7046a0c82043d0ef0b62148c295920d2402012420c84a91f7200cc8e385ff1d16021c56091a324260d14200987086430c848ab43459bca116cc388477090611c490383451e6620f44a14087a41a106402490ef02961664a0a9213010e186423b9870810f505425280868c33471c7dc80330aca03f490c823d0fb2217cc38985d262a179c36c863c8bff12a4291921330e2121420044a98a4e37945ad43d3829e3794117823d046a45ec90c9157092217fa152c423093a481a043cf3321de471c0768de5015a06647c09217211e044cb5a920d0d0245ec583826b0cc20a9490097190a56021c0a793c907a6022425494c508225c3c83786190bee1a221e9c02b07a6112c10142a5854a08e40a4841912491a0687781a106a247da32ac2bb11c22a4c01398112f79184637285ce8c1742dc6f28285051a20422f8c4a5242d17a60c192128bcb012cc1d4321a38e37941178239047a45ec8d183212431178e02492770b8f12c4900457f81c6035c2bf45b181ce03642bfd2070aeb12947994551851617dc813453d8a7a12441228de5021604340889579057a0aec835453d8b2a0f5cc384509b2860d02271c43909b2007a25dd3cb11910f6636c92bc866f091c2fd9756866710dc2e38ed68643568c014895e862702644e14077849201da132c347302108deb54888c83970af4bae41218c821eba08ec901121e1a049b6406b808a08d41998fb70cf601ac3fb800b1bcd02567288e43033a398a03cc5e7012a01e4352811d09c615fc22497e12bce58d4c968baf2cfd047604a80790d4a1b2426b811d01860bf4c308ecb0e15047604a80790a9a179c08e99191c36048448088f9106220ac9ab84f30aa2153c334823707ae618c056816503962e9a11bc4f30a9e19742f38c510bda18ac3e1936e823b112435288d52fce165c11b877d10d2099c132807309ae1a94b1a84090a564dd4c31802d0316060c08e42378efa1a9422487c3154d072e6fc8af48243386c9fa8be7185a1c4459a407980b201e4090972d1856096c6164079862608dc02c80790396337c65d41cb8626072c1c68121046e01e419081e907b2454419b817d26a10f662f3834911b10cde16e839f07710c8674c8c2a80f3072c1898699046e0484190838d25322404415940b049a19a412780790582056c941432180b2072c1898699046e04842f38c2d19762e5435e832119520cdc65c8cfb2f9e4bea19bc3371142549a19bc05909e6219c44a95290c56) (ReplayFast.packedGroup 6 0x27435392b12dbe01645a28b47167e2d0439e93af31922ce2104c111072a027435392b12ee601641dd8b87041263245b143bb8b9a0bb617682c084df1734160869f04965dccb6f805904de0bb61c4809284df0b045c38989131a2e345ca8acd0d7e1d54ab199af2631092e2e682c12ee65b7c02c8b45157a2d1c59f838b0f0d082602c82090d3e2d12104c0592dbe2e545c6869709be0274104862b2766641453242098e8a4d0c48788310bde077413741c389be2b4a084c6c9014901ae3e185cd2ee61a7c26f809d2dbe01641e181b1038616d438793b30ed664141d88b7b098614dc0358a651c360424243406b8786543c76b870f00d605f43c182ec80d7543c1e18ed70e1e044414e98b100d61284c3e84a52cfe064c4d6853480d7543c2db83c31dae64149d9870f022201ac0bd818507760d241ab96d10a4a39f2035d4f1077a01ac4d681791e5a40ac0d1908a80d7064c808820904960d448cf8fb5238a3a1c8159151028a09d403543bd877a036c73b43bd9e1e038471d43bba2a23ed48e28f4121150ede27f83d4813b5b7c04e4101820217221d8c72d0ec90d8656d953c84cb0994a6243038eea4b2a180c39b158506ae25a81aa813f22f404f42e98e5e1c9212dc6850e9d044608883ba84230a4459441d587d219320d5c0ef095905463ae86d282771e3443c41179f3e063204ec7c309be0c0417b8303013a178c318872b0e5a1dac2c785d3280604cc09d8b430a5d02760d581170f860c041818361013a6704396835702a2266432a88752e3d054602482fd05ee1f0c08b830302a20d840d5809d33821cb41ab8301072a096cbb9805903aa0efc1d88c4305d24f5410843b18356012418182fd05ee0c0408b839504b65dcca0082e9881a5f9a0eac1ab05ee01240c6967f0f8636d204ec36100920c0c17e82f706021f0c08b83950356096cbb985cd09be01642c787030ebe055404e901305d21034b0a92932895027637b84df03aa0d5c18d809d15de2cac1d8409d84d202745af818c87630c6c18e804b0b0a158c1c241d58c8a137c1a5964b0e7200ac01381d50a06157c577436180920c0c17e82f706021f0c08b83950356096c001876b0ece1be4b97858f0dee4fb4b2596a7030207545958afa84b70544bb987c30b9a01640288b610aee136c3b586f92e5e1ed4315820d020650149fe9319121e231430981df165a2f7c5828cac83571f0c2e684df06020bdc17e830300922bdc0d5848b00a22d842bb876b0dde163c37b894d0c4d06ae08b835127de1f0c26f8af706060bf417b80490356000c3b58bb10dde1bdc32980a5097a165c206855d129a08a20d5c7c309be2bdc18182fd02a258c4bb9941f00925b2cbdb822900420314206851082a35dcc3e184df0e9a0d843fe41178f86044602483bc820732cc03c8c9680db58bc6b5834880930edca808111022e01b466080f90372007c1d88359076e040c0be8049057a5062024c3b7076201240368cc12c5a03e40dc801f022e0444081817d0b65040eb16835905d6012407c906b057a5a9c06986cf0c8e11540518ef9254a20d4081857f0a41044608b81b9076201b4660835905d65c8c1db81790252044426a9578822f0ec403692e2820716c40be944506620cd48a44075929649ba036c15101f20ec403a806d13666044b0482452b4a007c0818305080e2a4a081c15101f201b4c088245003e104c1d894c52b4a061c0c28323076e0af493b81031d4247ac71792671ebe00c411e8bdd01ae362492f4103876201b4a6295a5057e0af4c0881cf02a203e412281c11366061c1158a63122d01b603a85c7035603e40e08151076e012402c857507620b7470d8103128e0e6c17982f7067e096c013810b022e5db4288813500da165c3158a63295a49a483e85bd03bd01b608b8e1b026a567c2cb81df295a1d5483e806d098e46e4a1d8ae484b7054407c82dd28a65e8c09485112d6a5c6493481df2706243c46288a92a9a23b48ae820d0d164f3c3d384e8820758c484a91cf1f7e148408183312b7a58bc117917c80eb0bbc1d883b704b626ccc088311298a542c141828b06a6061c5498e2f00e9096e0a8805305fa0bbc2e381ab076e012402c857507620b7413585f10bea11c40e88595058230b435e868f005e240445499290dce2fd426186b3018652d4c308c0f07ce096c61045c7835607041db804900b215d41d885e9090e09ac17782fd0b8e17d629e85f1a39e48ac84a818703123efc74789cb066262443fb87e925cd17a607c83b70e9a26ccc089609048a178e318876683570edc0248575076205e40be94c503560bbc2d945c7970232a45e98ca7095630622d9d22b0afe16c67e8833123d516561cb8389172915fe29e8471913a2e9a0d5c3b7076206ac238835283570edc02480590aea03e40e0815102f2531470d817d02f617d4089815b02560ec40d882dd041a42b4b1784130afe0bdcbd18225057e06acbd5833f07361a4c2ca41ab9c3606ac1a2833f069e0e6c347859583be1d5430b806d07e6130c48b41ab95ba2b449c1839b035515fe7229277128e3efc8e7834522b65eac79e8145046a2af406492ec8aeb054407c83b1063e4d449bd978b063233c41a98241215a622420382268a7b0e6c1ce82c08a433efc8e7915b1e824252288d0a51faa47b47a0916689ab0af483544718a0e))) (q (ReplayFast.packedGroup 6 0x1440328241105a0aec6b682bf056a27d404d81a681c7005c85e805101aa35b404c828501a501960288219219e036c77e809900ca135c07b406580a2086486780db1dfa35b4061886c802f019477e80db219e005c155935321f502d614482452d7a20b405a87ed0dfa11eca8b401783de019477e80db219e014406a825b002e0a24cd14017802e449c85989bf103a204c07191070bd60454b5240e3a16626fc4128873103a204c0328efd01b6433c02880d508f610c40f6828d2ede179c07141ed81aa0144218847b2166019477e80db219e005c0338d6d03da127c88699c5078a0fea0f6c94d08be09acb6b85e703d9096e0328efd01b6086486741ef80ca3bf406d90cf05ee1b5c12d829d00ca3bf406d90cf00a207bc2158431220e097c14496bd098107be0328efd01b6433c6b6805104b60a7400b80d503de441c12f82451d4e007c39a87e50a02092c144990884bf005c89390b3022a33520f7c0651dfa036c8678d6d00a2096c14e80d508f651bc2f3825f129a17f40f7425f853a0a240f7425b802e671424f8609002e671424b842b053a019477e80db219e014406a8d6d1502096c012802304c602ec20887ed0fca092c12f80e3048a5db4c84801e81c7038c859425f8bce10a44da425b80ca3bf406d90cf002e671424b80511ada2a0414e912701ee5c4c4fa8481220e097c9b49557216617ac071c11510290196032801709426712032c0512cfe129c02880991ada019486782b913ea09ac14490b3022a2772032c29d21be018c03280e28493120423780c3107a0c12071cf0906c901461248e6101c64454028824b2241014602887511cc21f04071911504b642f413580631ada43ac16190b305060a2c40842c38392538486f425b8ea239843e082bd00a209040719115094209ac00b80631ada437c875849b094e24ac31090b3044e0cbc0e3836280a339843e0805101c6126c88a40519cc2038c88a87c10ea2005c06a805104b6135c182805b0942091485e90df216667140e4806300ca208410b425b80a2398407191150ea24924124c7511cc2038c88a82198e0a44a2028ce6101c644543e08751002e449c033806501aa35b414e82bd05860ae441e90bd0fda128488699c500a24c5402c9107125a5b342f3887110be18e2028ce6101c644546b6846d220e39843e080e3222a12848868017338a449c03296cd10e2208c10c40179ada037421c801700a2096c73087510f825d4438182490aca0af416182b90942126cc2395c084b7037412d84390e060144ad6912084b7037486780db1dfa005c12d428581320b3416389f484b742dc23f912080a3005c06e8051219e1d4406d82db1df9090e04c82cf059227d208ac1152165014606e80d50e060924125805083df42cc0f78115880e43aa00bc0dd01aa35b400b87c11dfa398406d90cf0e060454121824b12a1090e142828d05121c0c21c93992c924b242744115b2e2030c744401784b61d44b3f825b0ea2433c13580dd01aa35b412b90df002e2264253849b137a1e4485990eb022a01460288950822b018c12181152179005e12b847f0936005c125879084b703746b684df0d66204412d80dc89bf137c06e425b84ae096a26fc7030aca092c12483a112a1037626f80dd05de46da06ec0dd222a038c73090b701ba46dc26f82c3222a038c7308d6d057211d489044dfa22a038c730967f01b9121643490b6880f0cbc86f40dd9ea2445406e8efc878f0024ac74247853e01e458b41278dea213204fc6d7013d03e604580831e62007a03bc247003d0186093801e80bf0f1c3e3850880bb163c3874037806600c401b8eaf1c9201840198035006e3e6c75780770bf617f402e80311c92140402f870f0c861c2203bc05d006600d401b8f9b0062392475783491f3a01dc28084df00be1eac7eb98f926723f1a03bc031006600dc7248eaf00c312147e8405f806600d401b8f9b006239247578d1d14da592477584350bf6091c78296d70cae1b3c4de405d80ba00c401980371c921f5401980371fa101760188033006e392475780351f360a2419b9312806f00c402f80610e9a0c8c74180371d22101c093805d00ee03e4731406180c2268c01a803100be39c4203941f127a024c1c692b914e5018602c8a7301265cb4482405f80be268c0c580930f2629cc482838d06fa24f451f80c309ce280202fc74d0646101c07a8037030a049c03b91d52212017602e805f00c24dca03bc0770ec9140e0ce8f06880f2e5c0188407078513a667093f689bf2e64b6744d5863662aa169c58707e10b4616896c305a50a5e12b82970ce2249a25ed9df228a0cd48e244ad8302000a245c239045e45aa050c0a130fa658c016447184e60cd442d4455a0b24494ce5819f2d4248aa206d4cb071d101e0c38ea087d303a40708e9687cf18b4a3243d5b2e602c414043bd84a211aa1ddc2510716059495d8cef06ea229438b890313dd0bb695d88f926ae33ba137ce931216214413088a50f2d00563e18014849716e42e086e484130c2461941c3adba54cc0c6406b9862243447b88950346146a00ac06b03861b2ca2d83a52ee6027434f98b70b6a0054387876b0cb64a6c8c1406b80d65dcc04e96df0db2173402c820904de1914362972f2626652c29b824b05da2e1c5ca8b6316d61d5c4424209aee61a7c08883950412) (q (ReplayFast.packedGroup 6 0x1dc412786bd05c21a4c94c87412f0624042758ae7105620cc45487190eaa078c13f82b112f61b9c15a84ba8c0b162c05044bbae1a12eca3a45df84a60e64361879c8b5b0f7caba846503ba616a153c63b054e0d12041d635010a020c1e7951f044d0b6e3a582da8a671c4ca0d94850c09121631692b3264637a216fc2df002a2fc216fc4852a122fd416f896b10f10b7e242873f2a122fd4c6b88f924e6240445486bb0d1e49bc403839527060b7c160441f813a2fb216fc22103bd0a06c78853283af1b1c607981103ba5314270873f0bbe075c58b869d312a1e3c1c58251120220accb9828105be376427094c5023e1b2c1918a5b14be47148fc8239089613bca46841f1b110b7e270989511fe222c16e838b0d3a1cfc08f8a5b14be061c2d683b9190a032c1ca83a530f6116c9c88b772dd61c8c16f87e7291a143c20f885883af26cc4db981103ba1b2c188874d09c21ef4a2b950b19161a54aba8c3f00961acc06181d7091e321426195cf329e240c31587d30ed21b3629b859c8bbf26cc607981103ba0c4427080930bbe0e2c58b9457191655d461f80dd0d661bc2365c6c7181e138439f981103ba531408f8015192a1a3c1eb832314b6297c3c08d19120223fc645882b11164ea42fd850b0a1e2c5c277838b04a2112ccb98ddf221636ea2efc4e101261b2c2ef8b1707164d4460745df8d961b349a8809309c2303c1c48bc90bbe325439f83c305ba0bbc5bb86bd264a18ac98946cb8126060436546cd830e024c365d4c509c22f241c4838d181e5cb458b456d8052008409a8ac8892b06f40e0856d022206140c38981092a1d843e196dd030a05e40c380490ada3a24a9b823723ce498c929920f213e3a748dd86df11c915b61d3856c892b0ccc24a456d82f2061c0c283b500921b342b696dd241e1b2c07646cd876a1b34b55456d8ada1b366db8ed68d97165c8f690a520ba3a8c11c813f126a523c3f34661852244ec3308afc8d8b5edc33f80290d06659a35fc98109591ad60aa85a48d4f200c84641038092220202cc0590205045e02c81168c03016430046a580b230d2351c05918391a7e02c8ae88d33016436644bf80b212fa19fc059067d1a5e02c9562869f01641a7448780b2121a340c0591b2d196e02c94a28caf0164850465580b241f2329c0591c35193602c97e28c8f0164b9b464580b2501a321c059280918f602c94088c73016452b462780b2294a30cc0591549185e02c8cb28c27016455a460b80b22dd2303c059168917fe02c8a388bfb016465245f580b2320a2f8c05914ed17be02c8a728bd7016460045e980b22e922f1c05913e1174e02c89ec8ba3016460645cf80b2318a2e4c059191d171e02c8be28b8301645e845bd80b232822dcc059195116ce02c8c168b630164634459580b231122c7c05916fd161e02c8b948b0b016463b457580b231f22b2c0591859158e02c8cb88abf016463c452f80b232ba290c0591721146e02c8cba8a23016459a450980b22562280c05912a913a602c8c2889c3016464b44df80b2324a26ec0591969135e02c8aa889a301645de44c580b22f1a25ec05915c1127e02c8bde8937016462b449780b22d8a249c0591879122602c8bb4890b01645f9448180b2314a238c05915fd11be02c8acc88db016458a445f80b22c2a215c059163d10a602c8af288230164598440780b21ad21f3c05919110af602c8c4c848301645ec41a780b231c2085c059183d03aea8c855d1bdd018e0d3848d00c60634085814f2dba29241dc80ef01d66264ad282412d4d03ae15e95a50251018e6a581a7091a59fc075989d216e0f9c0c7814f2dba0ee403182f311a6092420196c487cf11fc2448a0507710f46972818c86370c6cc1543c58a4616fa1b8c4bd1f310d8e2e785a50ba109ce1b183711cf209cc734437184f209dc89a4363a296466c13a8e8485ef061c0bc857085e301e45ed401d8a72007216dcba325e10b3e58c8bf4859b0f4401642c7921e244445487d3324e167431598448587054c33f42bf88a61b5c262425f84be59c20b7c165181223e4c6b87150e2e05ba15dc75507cd0ae6cc59340856b093c415845d04fd0aaec66829392221d5c376428f83d220c441595290f5a18acacf82c0851b1d5497d8a8326d909a618d84dd04d2102c934428586120e6c1b8425f83d21a643a28251070e0c2442a8853106220ac420928f281665cc0e68339084208e49ff425b8c5a516444881e0834b0c241c38251034a57aa0d4c1710ace279c134406580ca3fc477681a921ad086626a8733127e098c01640a1a6f654bc9a89305063e1a1c133816b014200b420484c083fb1d1ca3441fb873607be0b28c40834b06941ba41ed89f600b208cc311074a5ff208ace1f29fd03de144882c81c71cdc18d811909a1037635980c30322064c0dc8049037a0a94ad98fab092610c400f81fb03fa5ac206dc02d00e637c205cc7850f161c5438b865f09c20dd2032cf1d033a181a00bc01701b9018eb3f82b905e21212028c15500a5005e02880d501c6005c05c8063219e036c0698efc80c7038c02880c300ca44841258293031659248aa911c802f014400b81832241005e83890eb00a2038c12b8017217a018c6b680f7219e036c77e82cb102243ec14790b308e23e240c5912081ef0bbc071c0e31dfa036c8678017217a) (ReplayFast.packedGroup 6 0x28e1d980b70766024cc0880490146017c1a89033225e011c0f88f0705335a84189989883e306648b390772da645840f596311f3507ae0a4813f80660cc4976853b32bd028e06c80a306263c1a05bd009033a065c78396a120ed028e85a80df1ce1001e0a48035065e0d74423881303d6556400392ed01b2037c044cf0b062639d202bc26b00be0ecc049804901465a8414c8089200642d409f8035065e08d41ae88470fe6204c0f895590bce42fc02b927d0535015eb5083b300923c0493b805701ae05fc731405785fa017c1d9804925da104c0298155223e02dc20c8057221d022614c80a32d420bf4135805f0766024c1d3804902920c84086981102fe04a4bde97ef007e41cc0c08089066606dc404880b279621241b1832f046a0d721b1cf0733e639c2199c59924ca676c00195af093a0ba429843218532028cb50826b00be0ecc049804902920c84197823506ba211c40981eb001a56f414d43218a06402214cc3b301465a8493b826b00be024c024981106a258c4819829902920c847838f9b01b200cc19892ed32be104c29d805302a64582190c32f06ba211c3f9881306410a6685a90bf1f1a2a8433b95588147604417e82fb05de09ac02f83b3012601241998db52cfe034c01280210146589414c86ad07de2c4425481292f7a064404481390dca56bc1b19003216a44647278045046a3c44977436392360d8c197823506ba657c423892f0fe224ca1b1d009032e41da199d63106a208c40a486fb20660d7442387f310260c847cd89cb20ed0c860f59559001a5a247ce42319f1a41d47a090b480bf0ecc02f8e830092438c1898f27033242141d9805f1d06060c8f5405f876601248718031015a037c02f832123da0d8c02483b3074e438c190833306a208c48bb4363ada60d8c0c64231808e1664871887d23ca47ac8f684a5093a3c9c8ec8199083242142ae85970a2604cc11591ef046218341ff4363869a37340a791ed129e1fea02fc3b30092017c190d02521c6661c0cb96a12109017e1d980930092438c06f8333036e20249e5832104f2452413580ad1b9a0e7c1c8833f00be537c243405f876637340a7834d0126012487180df064209e48a48245015a0d8c0c883d104521b9402f87fb28e50d8eb6e8dcd029e06041b1852716b50cfea6284872eda0cfc0c6439182a626b4a6284872eda0f4419fc1950aee4042199cdcd02963ebc7f389ad23c90c86b3b80af210a0244b508f2681ef091407b429b9df63e3211bc59b1e01087e3168c9a842311e480040f188fa03c20c9c19300c5082e81691f5033e43aa0c9d75d0771055e30b851103d2079a0a6c8f912064aa43e9949506e9038657a8ba718425e3416040598e96016205bd0e3223e442c895403d8382055c01e854a811703849ee405d910e125a01ec0b7092a07040248433085a00f40bd817d19e20174446856902e20edc564405d9d3a46ec8f38fcf2db2483a01ec157038210dc216843b016e04443ae803d03120174a43808b107654dc11b40ed8d061de4ce3408b858619e43bc86c480bb02dc04584051d76238a01ec1bd016e10dc0e080ed029a12540c981b10a6e012421d843302ae017401e85590ab64eb4088877b080a16fc04588e301562b220a6c0b7022207040d8853700921254076843b086e10cc0ab81bd00ba00f43bd85bf085a022c202866f11c500f60c9808b111a032c6ba85cb007a4d6c0e2820b18960844123833f090d03b61bf80b7874e05341da81c1016e0624576829b16f65aa41c840b783820ed410f804901da053424a83331dae104c21d84331d5e0c848ee91ef210a3a0c11d86df016d0c8607683e904720c84198814506ce211c42587f30fba0014b44432181da3de477580b71c91074e47a800b144905360e083b5029a33c41d88356829b06f40ab814d02fa07041da83a707221254678817d0382055c0bd83b500921d9400a874b06422bb476b81d30866405c75e866087630ec476b448ba32a3e9480a91a10916040202ec7c300b911fe0ab83b50e424c4a19fc69f0b422fac456839b067e0d3c3e8802f15a107b606881ec88c3118494644758e9a027438f889288e705e42564415837206f400f4401839e190432785f725e20fde00f8071037a0ee2190c43724e2152a03bc76b17560c8403b43b18a0e10ec1d843d39dde11cc76d43bf8196310a07cc0f930790d1e5f78bb2824f1dec4db812685931d341a38768845b063423f818e834305cc0654143832a27540c64099877e676c3bb855d01323a6c88f92510b3249dc7ac8a8b0342489c43e8143248a14ac2004143a23e050c0738599082e08b41a89186845b047c019822f0fae0f4c08b4099b3b6060c88f8143023e00cc92887771266066c0cc92271eb20264b3f82c9138612c416587f701da49148c3822d07ed0b26712911f1266676c2cc8fcd031a1054b3f96c322c20b2423a8601137a42da2cdcf590b363d5237bc5c1167a2e745e991c115b11bc601294108ddf1a5439e86c730220774a62811f002a573cca788ff11f218ac4459273307a14dc28684ef0e3613cc225877b26da1a5439e8c0b073653b2365c4f10eae07f231dc6bb2bde131c3158dff0081176e29b8ba28b1b0c44cde8356811b1acca52808d005912ee2ed8854856b15040e0858d0c2109fe6809436849f1cfc0ee878e83c7))))) (q (q (q (ReplayFast.packedGroup 6 0x144852818124c901460038037829e5ab45ad40319ae636840a480d9033208bc6a88e332da6389409f8d1d030238ba007c3a500920ecc0008f0119fe003c02d805f000e0d44785822f029249dc1228093006226b42e180471d6a3d547a680330662559a018c0491e0233fc02d822f029249dc1228f5903d63ad40a780371c8600c402b80fd2ea20c1400f80511eca1b642098f4d0c1a145a02bcf591e0249dc7aa823708464f4a01bc0491e0233fc02d9277048a03d402b818b003e01ec2ea8413006e4f4a02dcea900ae3b72023c5252b3266f4013976c801f017c1d980491e0205240038001012609ac1448ea91c860d44785822f001e3d34023805199fe5b742948b5a801f017c1d98001000e0d44785822f0512390c0248ea904d63c040a48093001e011eb298eb4801f0ecc00082891c8600c40248ea904d6017c780814919fe49dc00389ad029e0d447ac8f0b083208bc03393d31eca08ac11b40078002091402f83b30126012478a800704d60bbc17d828905160a0c023804505ca003c0ce805b035601447548db5012a4244018823d0112073c54981010536043404880871e99024696f80a90599022611e8031008a3c54a4c81010536019c7a6806901123d62034c15510e9019e018875b2d661f9ccf1405b99fe5a84a5d4051808e003c0ce83b30092001c17d82ef05ca0004141828b051209ac02f8f15012606ac7548db5012a016ca4c822f02020a6c02880671eb23d341178031008a106428a82a90fb60f1a02dc1cf0922186c1cf8996801f0ecc024800705f60bbc172804700020a2c144826b00be3c5412280931ae6398c0d580311d523c0404880af0fce218c3fa87ff24fa3e3402d912b00a2447c0348131001e019c887841914520ff41178609152642fa034cd7328da019e2578b5c80a310ec028405b808a08f471b814122321ad488f4047876601248018001000e0a2472880df1a720a2c17d82ef04d6017c78a82e503563b4c04880af0fce212402381cf201a08bc1b240478766024c02f80490002001c1458d3905f60bbc17281ab1b6a0a24728826b2006037c7698091015e1f9c3fa806700b6011c01684511255019e07f810d2d123dd2023c0490766017c78a90030002001c1448e5101be09ac1458d3905f60bbc17281ab1da6024405787e71092011a02dc0490766017c78a90030002001c1448e5101be09ac1458d3905f60bbc17281ab1da6024405787e7109236d401188bd008f0d9411e822f20be186c8064007800209141d983a5000e34e404d805f0766001c02d900d045e011c024900300ce394406f80311e2a3b4c03487d727a64f2cb86845b0b3236d4a5883eb20b101a600383a500020ecc02480a3209e5d4482f8069084e414a034c0a3209e091435a8069298a41ba051cd39084a107482f904304ca1eea034c0fd296234e4122830500d2413c24c87ec813703bc18280d30212008c789405b80024adc1d983a50cca2a4a003c3a50002017c1d98049000e028c11e809b15264adc1cf8197016a5a8402d863f214d02d6b17874d039e4244a588db52272154430d82c5132d026e02f80a3045e0ecc02494990766017c051822f074a08f48c78001048a012407783052ed6026a051c007074a01241d9805f00020914049809d1d3e2c9c4698101033a36d41a1829a813736840849498800f0e9403380490766017c78a8001048a35cc04d80ef060a001c05186a10211028e0778049283e4adcb4a8323217e008c0e391e906b9001e1178007256e42fa04dc049076635cc000805f0136028c11e822f225642fc0e7962f0c3a186ca62833d0cd5028e02483b31cc63aa404d91191e020244022800100be028c89580b5082e107488791090796568a05ac0310fae4bb49e583232dda1eec88440a380920ecc88c8e631d5200c402f842525dd026e000824501fa02741824089884e4bba034c4130846109420e801f20a6424482181550bf623ba033c3a50002027407b4057aea202d2003c23d045e44ac85f863f1525000602f83b30092001c044805700ce01a40008e630462060c89240898092001c1d9805f00ae019c03480011cc660440bf83132c6236d2000d0b5046a024c19780012d09015ec08805f00920ecc00390b5046a024c197803500ae0e9c1d2839f0ca6022413c8e63062649dc780809b25da03243038b710581026e0a28f152c623e32044c39f01260e9485a832f157a2b4412980890d86083456a8833121e201a044d0b5046a024c19790bf2ab2204c423835e800f017c05182350766024c197814900ae0e9c02483a5073e60441ae8653108e1fcc04d80d500ce039c06f80d9000e0b940448db5012a3b4c0bf867b05350226b5084a51eed001e0a48235065e0d74422880f072a0b741a8800704da02240e489bf042e0ac497993828137017c0a482350766024c197835d108e204c422880f109600d41ca804932be000405b835103e249dc3ee84130452026c83d81c92d4a085c2f386090c5e507404e93f6813703d41cf81130136060ca008177089a0c84b6996cb0a3e15aa190c599074e012493880028453390c7518e7503320724b528e53042e5b4c317955d08323a6a0f8c34d2d420c4c114818d1d46338c0a787fa816f0ecc05b96a1062639440cb8e52816f01246da809503061152000c81327960cbc13c8001015d) (ReplayFast.packedGroup 6 0x1d5c1bc83ab16d249e45b940b580825cb439f95cf29c61964cae935102e62c4a057c0912a12010461580af0a722ffc05a81d105821b0ca90995d016e242a05acc2b008202d457895c306f24e0c3aa890b251202de3e88c0b28e262bc16f40afaa12024461580410e7e02bc1ca8e0b016a2bc417795c306f21d54a4985a103620ee205acc2b00821cfc13594e3120223e4418927327060de4b9a811909fa567a057cc2b00821cfc0578af10d3a538ca76934711f21d5c1bc9273100e47f2057cc2b00821cfc05794ed2b9e4d1c3ab88f906f249ccae181e4815f010404886590d3665743d082df181624443e998a10b39024604880a983821f1404d40a382ca331c1c483090cbe19741ba93a10aa5026e1e1809980020442048d509194e02445e7809b16fa60440208099182a470458e8201193252a447c92730b75026e0488bcf00820c4408c83a506aa327c3aa812725123202048c099182a01041c494cf11f24aa404898c1163902460208099182a0e24a6788f90bbe2df4ae194cd193e15e4048409980824c2c363972d26f6329c5e78b1d2f0e2df204ac0010b6d0246020873f00821e0447c92732705021e3a586412b2a5efc336862080f71d5c27b406785ce0e241c58ade8083019c26f804109d20594a7a8087072a01ec2fe806709be229413083a70a35021e02084e900ce137c1bf98b30a35010602083ad0a3601ec2fe806709be021c21f407b8f8a01ea044c39f0c09021e1ce937b0a4101ee03384df0082150415a94df0a36171c03d84dd0bb21d540439343121a173451884e8810f010415a851b0b9a0e6c274407b8efe0102035c3a505de01ec14b406780821644033851b008213e41bd9271145a056c26e806b0a42021c274839b2686242c42886f50b8e0a1435283a505de060c14b4087b0f20102035c0670a36010427c8a2d09ba1d541bd815b27e6242c428806b02e613a2035c0670a360e7402086ff0dea171a033d881008301ac2fe804100021f14c7e404180d617f42af95090a36019c2908757008208340449351010e13a2044c0670a42542428d855f0eae0e7403585fd008208340ad808709d260e446b84de810f4a1416e886080d7157ca84851b0eae010410680670a42021c26f983909d21a043ca825311ee2434485889510a201ac2e3943f0a36157c3ab81a3269d01aea84851b00ce14842af8757010e137cc1c84e90f2a242c428890d111601041068681298a047c278853900d60f8c38b878c810f157c29c80870b8e1534a84851b0abe02240fd84e88113542428d859900ce14841cf93512e52165cb659224810f157c27a95090a361d5c020820d00ce1484363839d09d201ac46b40418082542428d40418b1a171c02080670a42157c04388d909d1021e3ab87710f2a0c24619890c808316342e380410002019c290839d0abe137446c84e903de137c3ab861f0d4a0c24cdb816102ba4fcc486889511161b0c3b8861909ae13c43a381fd19fa11642ee852f002215f4439849b010e04842fe4087a55a58641ed83fa80832364274855f0eae019c2908309336e05840ae839d27e6243436187710c32135c278874703fa11642ee8d910f9a208cab580411b4e01246ae40678abe0e943a985c70752146c3ab806709d20e6c043808909ba570c2089497318102261cd85c72686242c42898c10822095c17782d1052d021e1d4851b00ce13a42af87530b8e089426e86990bb21b2a03dc17b0771019e9c3855f0752146c3a985c709be07ec9bd84e880bf1dd427a811480b763f400088b280af0f8c1bb825108dd014678f901d033a436a023c2f1179101069f9890f10661b0c1849941336d00de2dc8c310b61003e00790c08063150437293aa8043310c2bd8116801f5f5c1988324801b15042c58610800f0df40b9859f09d9000602483b300020914003800d2d420c4c4e1800f29be012400382990019003e01080ef0b86054c7f096b52f6e4d245d683d0801b00040038351048a017c1d98093009249dc0078031001a170c1a689ad288e00dc08996d32b3212e201bc007000209142e180372eda011c01396b5097100de000804905120632006c05f00920ecc006800706a2024c93b800f006244a4003805f00920d441d990bf045e024c0209075006e0cc4c484041800e0d341cf805f009200041a883b3217e08bc88f9277074e0144892855d03060104754818122563e3421393fe80a301241d98051224900de01b8f8c80a316641cf80010766024c02481830b52060417e833e801b01241d9809300be001c000835124ee003c01883a7029203640cc80510066047c198800d027e442c117907b231a463c089839f069a015c0bb988d00822d7c2d440578aba159c0ca8ac70bf21f3a020d0110b2e20642938712801b0ecc06c909d00be000400383510766461c117926101260cc408f8033029209141d38049298a56f4976995f06ba00342098099108a127426180fd101e491400f8217042604cc36083f50c1e01045df405180a201241d9809300be001c1a89277001e00c41178f9d006e4632028c00f0332036402f80490766024c003835124ee00c40288f791faa0e7c003811300be052400082450766531402b81b712623f442ae901102ee5db4103825d0152128c9524057a91e202a028c00f0332017c02483b30126001c1a892770062)) (q (ReplayFast.packedGroup 6 0x2edc61f81218e7e2fbc47f888b298a1bd408f813a82330594519409d8212027207fc0ff02e5017602d82df0736017403a8014813b027407f814502ba04840ac405d802a02a402e407b8cba05a43f183d480d762c401e405d8b2a0464244817f00ba21e43ab98cd0a7205ac4868481112a4c049a783f300f501760bf849330720b7c08c84890d76103c238837b09120c240ad806b00b905fe2ca817f26a2011c4fd417f82fe165203dd8cd121a124c3ab983924d20b7c24b830900f6221c15e81a30c825ffc47b417f816e0b7a057c77b069a0f1405783b882d71d1c2ca82ab09e2124c474830930720b7a08cc74d015205ac315876902fe04640dd821b337905fe3a6816b0c561da44db80a902fe60440548a930376163410dc127175a148c0658e2882ff1014a95854a82d705fc9d482bd0c9a1b1cc0882df03ba05ac6278497116e0e645fd417f88e2195436382df02d6125c170839928ca20bc3ab8755041a21e49a0848082d71b1c16f831102320e942408353041a0e6ccd0412986f621e2089d1cd033e408206fce9b04ea4582050c4391a150226815836b1fd1020e342825d04b2213a027c44d0d66013a033c07301f9016e9a897292e5a1b1c46c962f002a17341cf8319008e4c2c3be949d063e54bc98282672c620d1402d804902f609cc57180750979011e3be839526f6011cb968319063e4d44a97930504ce1734b9488d900b7044c02d8089026601cc033951e80b704a40bb4047808e06e49a8839501425ca2023c395063e54bc133935102d600b40de98390d8e05e433a972d02f64decb0f804900b64c2c2cb840909f6118448e97230f4e10c4b5a89af047e020c16d839d048e3c0c15380468113679c1dc405b81120e549a8805b01be5cb40e0937b02520e54b164129aa6604a41dc40e388925fac4d840318382162411b80e300621f140bf4031846e277c1d0856f08a6070401896cb043616aa11bc1c10f8a43c20bed6dd0302061c57d40af815e05f41c2421f843e16f211ac6b90bb205943488441098e5f44451887b11522524c8b846732521b8412982550c6620da118cf53209a445a117c1530e9a2eb433f40a1814254ca115c6eb1f0508a6177975c842f1d7438942018b2e01561008054840f3bc436f8f0c840325e49a541bba5c60e940dd41fd8a664c44b7941fb893e18b412041f19e52505cb058ff283df16e45e98b212016327200dc4f30a76132c00d41eb8a220b842c340078212001a0f2c4c130fa12da0e8d00f0d5a35ac17783b90f36541a0a1c0c3028507261dc85c52ed9071e106981f11d906ee1888a98836f0dec2c881710c5106ae12b946105a2541a07bc6d901ed001e23a8006813b027400341a18db20b3a0cbc6d9049105fe36c861082ef29740034015802a001a0bac6d9151905ce20f800682bb585c0034159a76e001a0a7c6d924750516bd6800682831b6477a413f8db23a22098c6d9273104a636c8e9e824316d400341158db25b1a048c6d90121043636c95ae82131f0c00340ff8d92001a07ac6d90609038e26d800681bf1f1c00340db8db2101a041d839010603d4003930b26a2056c0be817901fe0dc418c978b11fa2362041c0f507060ee4041830f02e64e140ba872701bd020e1dc85cd0f8a03d4003930b07060c7c3be8319295e0e04945976d1d3e2c9c0ad816b0cfa1a1c09480ff06e2038c46c97292c8642b409b808301b504060658dbc81ff181c5a39359167503f6204853081eb1f0c08840f39f863e8c36f8fc081df458c76f40e382d606840c1802d2e5a0e8c35583e51d3e5db4247822b0c05037e02492870a8d03660bc86be81ab1a3415d40c9863209a205bc39b04dd00360dd800c806306ec01840b58e860d6a057c0e30709024612595ac80ff139c44d40678ae604da020c6ab03f20a02003c04101225424003806700fe02d463d84f10a725314057811f16661a741c5948c816b019ca848007016a0594c3b8c94816b01fc0339509000e010418880af16660eecc3d8c95072a049c1aa40af80825424003807f3022077403393a9196252a468c957511f20f5c62c935725525334c4b8b9324d6325203fc0672a1201040038be529fa2e4c0518c950ef60c241c4873f00fe0e540368b3304a227bc47f88f925520dd40ad80af18b252b4ae8940f18f60894c1f8378815f001c128804107120c2439f89ef11f24aa41ba815b11fe019ca8494fd1726028c64a943d19625cd41bc983f016901b617782570772249c0dc818503120b441b8821d00da03ca03fc0672a12010400394fd1726028c64a830907121cfc03f8b33299a316499f86b111fe056c05780b586f631ea057c0672a12010400394fd17260c24c1f95c306f1019e0038041263e083c1cd83692a1202d447f88f9111649cc48f880727060e2c1bc80670dde02ba033c04100ce570ca7d40b580820da439f95cf28e255c44f794a90cb21e84486888b015e019c5e2834717ae15f4a5a857b02b200042519228815f0104048873f298a047c3c680af27522c4c37a8b08815f31bc37a8c86800f542402080af2e5a1b1c05a8be516664a6447c9357000e4d44a8e8c94816b5cb4a8480410e7e02d41ce80b706f24e0c48587d129c64dec56540b7816a0e74020972d07562b2c34e800726a266b45b940b58122542405a88f924e6201c3cf93831d26) (q (ReplayFast.packedGroup 6 0x454b82390f8a1de43d885970eba01049ff86d31cb9032e01e80c500021f143d880570b2e04243b0855d2fba1b7c7ae40c58f8a1ec402b8597007a032a034c7c50f62015c2cb92af15da00f403480c50197248c2ae81d8818b042401e87610002031402882071d490316000803d0ec2031411c823d1e31031601e800107e61f143d8859702121d8429b8009152e1574bee400980023aac75b8009018a2fa47be8ead033a1b7c75940c5950a3cac0ce8e4080133b4406280091c9903167b986df1edd00261ca833106ce211442387ef0fe6206cb4489cb0012041408380cd05c20a84a62838f110e0ddc5df8853112a146202bc7c5255e2bb4084803d0ec2015c02a84b92fae3d840008069047a3c5c8608eb7064a1b7c5f4904a80af1f149578109007a1d8402b80011aee02ee1d2946680af00f424680210063072c1ac4021807a0ee200ec031007a016c010844902221d74a84801d0b2e015c36b99c70a96054c100848d01a20a546b680639be6067c69a4057807a2bb495780d8806300f402d80212a120074a6685970326018cb65820080434abc09f801d019600f408887610eba542401083cd30a25bc44c08b25155e0ee4adb80f70329008601392af027e0074065805d007a04443b0875d15da015c0188737017600849fd938d0a660cec55740bb87be474c91f9105247208f431a8149098e17bc2f8971480af19c47008c8d07be0082018c031004e0074065805d007a04443b092af15da542431e8537042e13bc37880570176056c0628021271a036607a83b8818b260c6f087570b9d02ee0c880c507720a240c7834102a1015e2778031004e4abc09f801d00ba04443b0875d2a1218f429b8057164a521c3398643191a260c0104057a55e2bb401e8fe12a76046c446848c8063009c957813f003a032c02e803d02221d843ae8aed2a1214dc39183070062077407d802100ae4e3464686710ce6085c0fe89b3077254ec59280f480af10cc2a582d302a60baa018c307006256549fd867108660b4a018d03f0e464abc09f805d0a6e614401083df01f62a548e9923901ce0c9c263995e8043069caaf8c9a803b00f400e83b9006200f4088877b0b7e4b8c0a8875d0e661fac1ac876102ee4abc576804f02e2072c509806501de015411581f12c86008419882ef0dae07ec14380c4809f114c3bd80631246063c0c684b50af62a0485b401d80b600f400e8109013500760188041003a0e941ca877b007a026c3b085bf02a249bc487890d121620cc454889510a2013c02e857b0262063c05d80c302b605b4509864300ae16cc2f581df058210a4956897b0c1a22e202bc057060e0c241ab84bd2c36181a027c031072a49bc48788a9121a1d843ae803d01b2063c0b681711426013a06cc031072a49bc48788a9121a1dec2df87610eba0e9401e804f0d9e188c310840b04460d2c1568217031a15640fb404f8ee2190c31d85b30b62170410485bc808300c43bd822f136e1e940dd401d80622bb41d2950900020e543bd801d0aea15942c3857b0276013c06c851110aa57ac0f39811045e26cca6289b72a8201044c084e31f1d04ee278867d0d9e158c2ec8759028a15940f388eb26b6194a06cc833105654242b2858704a61af43ba8575003a013c0f5851102760abc429820d0b1a079c3298309007230cc30b97c50ac5013e2bd95090062030c0278c3902620364a62413b8b0e094c35e81eb0a220abcaf5820d0b1a079a009c56102e2004a098d0171dae310a094d54329890486359814281c7031c071410da72a17aa05cc4f310dd02d60f083e680d7059417680b8804f5424090801d004e15d405a805d098e01ac14e859d116222bc454888b2892185c323874b303e4aca05ac5390ae901ae2ba85870d7a131c348859d141a22c4457862b1152222cc94944903d6185c9d481e70e8e58641eb938c80b31d3402c402780ba54242b28121004e138411a85632a5618ac32086a2804f007402e8121098e54243bd84f906f649e42c881710ac614b412d84090c2e1d2c2c0401d80ba048426395090aca14dc00e81b1004e13842d3991f1159009e035801d8242542400e80270ef613e437a809b0eba054410b831d004e13e43bd89e70dea079c2a185450b32017426380b51f2e072456381b6816b1bd40f385430a8a01740a0810d06f649e42c897f50ac6003c12d8617199202bc04d40278b32150c2a2853700ba131c27080cb016a185c01383113022515c0ff85110276169409886250ec2086c094413ba4ae385c3b08bad025354ac0dd40278a6e017427080b50c2e1d2c06581e7077e04c470b87b912ad0076a848121013616643ae87610aea017426392af003a04fc270859915da15d429b80270a9626dc0aa815303ce3e5c18d87472de60f5cb0c888b115e1672013c77b0b322bb4219812903ce1b4c7cb96f3004e5edc18d4129885a10cc29b805d298a604408f81dd06c2185ca2e8144812b1d2c3b387650222194432780948243542405485b880bb017409095090aa90486054805b2a120b7c00a815d00ba311c09d8b01025204845db412984a20e2c0ae868f00ba311cb90846b11f2056c95495eb033652ac094413b85be00540ae81590275057602e8119187d05661d295c300ba1dec0a2806d176d051609381ba8277005402e8c4705be2d941cb90e502de) (ReplayFast.packedGroup 6 0x13e42c181110136537c0de82f708fd003ec57805c80131dec00e85e700b616cc0048b9d302226cc37a89b703ba163422592b709fe55d438e805d00020232004d509003a016c2d986950e7a306400a803715d60024007805d312e52d41eb84c30bda2244386400fb2ea0072004c05b003a0054315862d03be00240b8816d14250026a84801d00b616cc60c8015006e2bac020853d05821b0c007800900ba15ec06e4009aa1200742d9873d0ede30642eb957507be0cd41948271001101061d2832300b616cc00e85e7002a00dc57582ef052e06ac1dc8349031206141b84037871a4a644808831051e4bec0ef401d803a016c00a868f006e0104191874100aa121c9f888f924e6015c0318aeb00ca5cd4cec4065802a016c160853d03c5018e00e80150d1e01043a080370646016c02a848727e223e4954890700c66304562406380ae007400a8041006e015435d973500c60ebc58d40638082007400a868f0e8200dc191805b00aa121c9f888f92552630202bc01d002a1a3c0208741006e0c8c02d8055090e4fc447c92a91822630414f40558082007400a80370d1e016c02a8057007a018c602890716dd018e02d8057007a00dc29e801d17aa005202bc0550082007401b805b1822155c63f405580820c8c00e8015006e1a3c02d877b00aa30444838b79074a01b202ac03d0e96007402087410646005401b86bb009e1da45d1862b00aa15f400e8037002a0174a3888f924e6016c29e814e80ab0b74992404f9ad61d2c3bd86d3009e014c2a28004809f1d2c04a8761283635ac807877b0afa0b4ca4f96f1000a02bc29a8631037a02fc08b4041803a005401b86bb00b601040278bcb173a2f043a580950f662b648078d6b00aa23c418e80570ec25ef42a286312836014c0de80bf0afa02bc08b948080af013c00e8bcb0e7e00dc00a805b173a0e6c3478ba3268e2f3202ac04f006e007400a805b173a0e6c5e5868f000a2e8c5e6873f268d013e020801d002a00dc347805b0e7e013c9d48c1118fe0e6c37a8c670eae53b2027c04f00a31bd409380312a81013e020801d002a00dc35d805b161e1ecc6024041803a005401b868f00b61cfcae784f311fe23e44459273008230445ce94c5023e14349c1853707810106c598037aa12007400a868f00b6327460c874b006e32140208bd327525314c0889b71642047c0ee81ff0e7e13cc1c5948d0f1e14dca3c983d074a1004ad24041aa1200dc642805b1832028c00e4037aa12016c60c803717a6007400a804109562e0201bd509002a00dc02094791642016c60c801d049e6042020d509193a5cd4020814517a50106a848015193a5cd4651801d00b6306401b8b2104a21a3c3b783092e4211ac47f815b186631aa01bd509193a00dc5c0803d874a074201bd50900b6306400e8c9d275253f45e9403383f20c541a0401d9936542400e85b900b616cc01886f5316617d2018d4c5024a26dc0028137174606ea00ed509003a0e942e0805b0b6616e407f86bb03a2103c215401daa12163c2e0805b0b660c242dc801d0bea0594443401daa12163c00e85b900b616cc1cc85c106121dc401080050b6200dc5d18031121900863bd874b09f233244f38ac7063a06da00ed5090b7200743ab87550b6216f4320952a803b542402d85b30b721704184801d004217d200ed50900b616cc2dc83990b820c2407f931b121a242c42883e302b6542407f85c10b721dc41bd801d0b622e8c018cc330b7900860b299b6802f4aa4151400f8e7a1a542758757001349e45fc4005800a00f404d40058eba1f1400281530586152c33c80ec800b1f1495781090f6200f43b08009022a10dc2a5813902aa0014010800f0062010489880170b2e12940b8822b01de08f40198eb91ff2106c9ff80d71c9611ec4844033847a08ac5f481f0802f0104898853f002e4434893841b02cd003e010803d0ec2000402892e1001e0c948608be91ffd003e116800130fa533400781951ada03c2010c03d0042014486f402180ca129486f40058f8a002421b854b02aa4abc0848115007a00140108065094a044a010c03d00a208b4791987d299a00840ca8dc7048500866e380f0800b1f1400484370a96055409c92af0212045401e8761004200041168051009e0014c3e829d05965334007819501e233746d98d9d1a6a376c13b81d2801f0b2c1218db31b3a345c69a91af1bb5001611e845b064a3c5c797800f006603941b3884727961fcc0458123014e001423d914f08422ea2028c03d045a1ec43e2875d0b2e1de4251855d061e05c4090819513ea0e940d4404f845a00047b0987d0596122c82d8fd3242a46bc8c54021807a0024018805b0f8a10dc2a58155255e042408a8aed0f621d74010804f0b2e12942ae8ecc809f00c402a84a7009e02446988196809f065423e806313a90106250849d00a900c6920848c8013010401e934d008200f402783b900120104018404f8082015c3e287790f62165c01e8ed9009e4b8c0a8404180ae00243e287b10b2e1de401e805100d201040a84069831a0e94b3f405180121f1495780ba80131f143d880570b2e1de4084803d0ec21d7429b80691ed203140008eab019608c4028823d00821b4c75693ff083600248d840cb807a03140008eab00ae01a47b481090ec2032c54b86df1dfe33ac20b803d1d7e)))) (q (q (ReplayFast.packedGroup 6 0x30c04180172782400203dc05b024662cc279810d085204c40ef875527065244487888911b6231403d85e90e9a5314c088311023e04e409388ed12f6083416083a506a504e61eb83371bfe142a03dc05b024662cc279810d0262077c9c1890b266e153c221866929ea058c3aa94911112209c00d845b0ba6178c3a3828d11d20c34185816910ca0f84287832d065601ea098c05b024662cc9aa869705720b02086c05b024662cc35d810c824f18aca9594e90cb5049602d85ea82470bfc02e868f0d7613cc944995d19a61d54c3a8395008e0e7408a88dd03be5334064c225271e0d4c13180c88237030c108410d8bd60a4c086411780c60b840624115808e0e6c1604113b11602fa051c0a324ea0312014c0290026622c01f40d781ae20e40344043808a010c0d74109898a103c2e840b7816e182c37f84c4820f02a4003410587ca17ec23c88b480b3542402c4103aa12068207fd50903d50386a8480e081f754240ab40f7aa12075a07ad50908e503cea84857e80f3542403c40efaa123a62001d509000503b6a84865281d3542457a40e7aa120dba072d5090c2d0366a84861281af54245c740d5aa12300a069d50916d90336a848bbe819754242cb40c5aa122d1a05fd509181d02eea848bc8815b54245bb40a7aa12319204ed50919210256a848586812354242ba408daa121592045d5090ac50216a84851080ff5424270406daa12079a034d50917c10196a848ba680c754245714057aa122b3a02ad509162d0106a848b0c807f54246104035aa1231ca014d50917110076a848c8a802754245ed4007802a54240038013003a1a3402d85b31832275c4e986bb00524eeca548bf900fe240402e88a92a5618ac8ae994f141e1c3411983dd098603a42678fe502721924cae839d019e0b02014d5090026016c0ef8c190eaa16cc9448006804b542401240078026001c02d8c04804b00140014013802654240148025003a00542f3816517424d6402e82f100122e0460488f9295100a6a848025003a005400385e7190a2f0435d981103ba55d402e800916de0e643d0890b0fa252a2012d509000e028c1078c848027542400a80070b7217d41cd80130b820c2418092a0802754242dc839b000e17d40b2801d0bce5314c0889b703ba273402e80090b1e004ca8587bd0d66030c00b8227080a007c02984d926b66184342808313020b2200bc58d2b4a020c000935a80275424c0885b9002a00742f3842b2a8a4adc170934101aa16f2004d811074a5334c0c4007802a004c0028007003a179c00995452a12004c00b8003003a15ec02e83df000e179c0f786bb000e00241b48487003a1d0c00980550736199c3d987571605005e003801729be04441d28040802f542400e868d000e004c0048369076a04a4243874300aa665c48088ff11f220c4415884124e64aa401a8309002e0944a05928f03d263040e6997305c60f7419c8a7d27fd005ea8480070012083c59040078ef6007400b80070d1a1d0c014844b3022531427781dd023e17cc45f888f0a1d001e0038017813a542400e80130bce005c2bd86b3312e030c09880dd000633c40dc8049054a3b2c65e4017803a00a401286690bce017400b96352a12015400e868d00260024cba94710c5a23e493980350956287c1cd9732806b54245e998cd1775005e02a86630cd20074014800928e2240443d88a9099200d400082ef00ae005c8f84035aa12004c02a9471120221ec00e80291a3200d40ee99750c6e18d43158005007e000c346800907720a442d683950316130c36f8a1f01e6465c8d589a7028e4f4a01fc01300aa001400e8029009265d468c862b03ba5c741488189020500a61eb83df312e0172012d509002600742f380250af6625ca5a80c309a604c41e7800300aa35f40814025aa12017400e868d002600243ba85d7004a05c40b6800500aa11cccba94711a3224040ee887b08c611a426186db0dbe02b422e97ef052200fc126804904521ca408b9766804b017400e868d00120154cba94711a32005c48088f903ba20c443d8469015a0a441778463003a175c3468303255249cc02e87750bce130c36d86df119e09349f380630cda0fbc1f89635004a00a4015808501a619aa031d509210e46741b682ef2aca2e0202ad5090026002400e85d70b7216c42e086bb0d95005ea849471071223e43d48bd280275424004801d0bce1bd400a8013008201542bd805d07be07bc1cd86bb002e170409e8ad8802f00241b48487003a1d0c00b95eb149610aa020d50900120da424386f700ae005caf598c71589005e004939d00c6010400b4063803a17c412f842a80ab1bd400483690026121c00e80150d1a1d0c27c83a50ada135422b857102b601541cd8a4b0d520c242e04055aa1216e459083bd17a5004e93886f50012015403180570025018e1d2829703120ee2009c0550af6017400a801d0bce114c93c837b0b22060c73982911ed6004c0ee81e52aea0fcc10f955d0b7901562bd805d0dea0024177805500af54241b4853d03b50156a84801500aa22dc433927311fe51c493785b880ab0bec17c8631000200742f3913307be00543a195df28b218ac3b49723129e04cc1a28053080a2f32009d5090b7200243bd837b24e213ec0ad80130d622f4a020c91324dd005ea84801d17a62c8400b95ea806f) (q (ReplayFast.packedGroup 6 0x3c937401980325334010c00b00b61a3c35d873f00ea0474505801b873622a43aa80c903bd0066005810700b6017408e88a92bde18aca95873f00ea282c1cd94c6801f0e7408a400b8036002c00880190b9e041c007806f24dd006e0058011003611b43498019020e166406585cf0c72189c002800f24de243444a890f1152041c26584cd0eae1aec29c934f23c204b452792ee80370064008800b0b9e1d5c083859901960014007926f12221f4c4868895111609ac00d805d299a030c359860b0042130cc3083d709e214e49a7953f2c322504905850b025a04bc38b8747336e1032010cbc3020d006e00c80110016173caaf8106801700640028107001e49bc48887d30d76002c001805d098e006c2ce40038b3215eca5a8003098606c4aa8401b820e003c93789110fa6131c00d81b10b45006e0058019000a041c007926f121e22a4af7862b306661fcb8e86bb325208ec16e8427098e1a4400d826b0ef6242c428887b0b32000c1dc84e52aa206cc0da8593151e508c14e87e7058e1da491a84bf0e7600841a896d50c86196c32286ff28d25a0c2828464804332f4148967f03063afa00dc5390bfd002e00c8005001618ac010805d307a041c00c955f0035008600c8005001618acb8e876b3066041c2cc84530ef6003c9378911100a0c3c2bd9615295a05b407a81710042511c251849d2a3e0114acb8043165d011635d865b03f6103c32b40438e960752005c019020e166400284530ef6003c9378911100a243c45495ef00ba15ec00598332e3a5854a56816d01ea05c4a2380210986128c0df868b279e1a243a581d520de565a010c15b00ee06c40bd80e30359002e083800f24de243c45495ef00ba15ec1878019000a231400886bb004206fc371804312f60b8c03b81b9037a19240228585001617aa022c107001e0064002926f121e22a4af7805d0af600840df807708a65c9c35d86e30086132c2668539008a40d41da9052808b011403040778b32000a030c1b9037a0184a6f82d900ee52b40bd80de80c30b8c1da91f3239209dc9ff8e8d030a3eea021c1070996133400c8005001e49bc486889508be142428087570a724d3c096942323bd008600c8005020e16649e78d750ca21054001401980b6041c007926f12162144487883300221aec0108043089262bc030865f0d1a1a4c03d83e708da13143a58d75201e5334061943f082a182c0ad818d2c62006416e86dd26b63dac67b868504ba0ba429b80fd0b010066aad80c700322a5a030c043315e003c937890f1152004435d80af0986025c37182dd0162018423680c30d664d6cc3080831d95018605886bb001e49bc48788a9012e1b8c05784c3008662bc22d80210a262314008826b021225ec171860b001617243208fe5080a192c0e280cf00c1002e128955d11da49fc1e496e710d621c422388230016084a058c6bb020e003c937890f1152025c37182dd015e130c02198af089200844858851118a0044a9585c92aba23b41f9820d016211b4084897b0e9a182c3b486d7096e148c2f040b1aaba176422d8513299a030c9ad860b1ed61a14c8d82e90792112cb7380b710d605842234097820e02bc26584cd008662bc010800f24de24443e9890b10a2243c41980110d7618ac36f952b0b921764316863307ce231cacb8537012e11b4a6693a90c1602dcca085a0812f077431c862708b620ac3b8825104fa025c05885a10fce06cc3ed40af8022010cc578107001e49bc48887d3121e22a40df862b2a5617240f083e70d9a231a03dc6930d1a197c3a6807b08da4ea41f3407baba2574c47840438042010c083800f24de243c454805d2bde18ac26386bb2a5601ec2078cf70a6e1da4463874d03f501ee083800f24de243c454805d2bde18ac263865719ee14dc4634043820e003c937890f11520174af7862b098e00440218cf70a6e54ac46380b50b91010e02e802104d6041c007926f121e22a4af786bb325208ec16e84c70d222444402890b10a221ec2cc98b106f649c42c8815b0302060c02184e519ee55447b587510a6e109c0a58a8f02ea164c42e8c490dfe0e4a010c107001e49bc48788a900221aec2e898af00ba57bcc9482dd316249e41dc80210cb5003e1ca804707361a5c03d85eb001e1aec46f890d2706077cae1959f0c824f3c110400f872a044402380110736174434b807b0bd6219c98780b3015e02e40ef8755001d02e6023839b0022174403d85eb0dea17a434b8ba32b86567c0859965069d003e1ca8047073600442e8807b0bd6041c35d936d121e22a405c83b905ba64a400740b9802262c42e840af826613e43bd8543042e01c405740b3a9f20dcc1ac972303be071c2a1854507ed01ee1ca85130252041cc66890d112a1d5c023839b0d2e0e543b885e9269e13c43a3812b06aa0dcc18397f303bd006e35d84d108be103c0924011820e016c09198b30d76004402e844110fe306c2f588a92bde18aca9581df0cb61d543a5863a8023016c09198b30ba6178c35d845b021a144c279807b04d653340618697058249bc05c8e6f121e19a4221844502b6057c41980170bd21d1c093934103be1d54474801b060e0c2c1a9835702d200440009631026a1f8c439818d023602cc1fc83b508123a52093c0b90cd239bc10682af05660b740cc829117d60d242ed8a92802f) (ReplayFast.packedGroup 6 0x9c355800f0e96589c00689b300660d040168731013d003e005800300b6009c00680e50d5635d4007806d0e0210544ca400f8016000c02d8027001a5334191800f0406002c001805b011a009ca668085070e0c2412880e50d561474556807e801f0034001800b01ca016c01386510e9607cca668323300a0234042838706120944355851d00fe15ec15682be801b002c00180e500b6009c3558d75011a1d2c04a800d082a403c3288701072e0214076970b00da12ec473400d8016000c072805b004e1aac3a5809b0f8a00349d4935b018615f4342867d04b20974090810f0daa58c4bde87b90236020403380a5019605f2006c00b0006021434980ff01361f1400383b9072a025435e805b011a039c06c800d00da03b4af590c3232221540da88a90dce293cabd400d80b6002c001809501ca009c3558d75011a1d2c4d980330e0253140289811136e007c08f807f0182302444484d902721792005c1070022002c001800d00b6004a006c00317de23e49548011001e0034005836901da028a009c01b01d10046a62811f00b6003c006800b00061cfc2798a3319a62fbc0b288dd11fe03a4160897b111618acc22850c801f002c001800f0f8a001c02d801300a2006400880628033003400580030e7e03b4ccb890111f2240c41992a90fa6006c128801901e6045c06288cd2e76056c0cc837b2a7e033200dc00b000603b439f9997120222a4415800d01de0b040708cc50f5a25ec3a58d4302050066005800301da1cfcccb88f925520034b1f94b3318e056c05e837b01a5004e02d800d000602b407b80bf095602ea008c00d0016000c02b84ab01d1003e005800f000a024c001805b01da00dc07b400f8016000c02d94df01da024a006c05b0016000c00780ed00220034002801301261f1400380250af6032c6f7801908ee5b746244019a182376c078820a80270034008805b0016000c00780ed0d1e01740098007098e1e2c47c890325521f4c00c83d9003600740ad8cab01da010406a94b30199007635384a507a5006e09b81c3011e265200cc013000e016c0058003001e03b4347805d0f16240c3e988f92552131c00680050022439c6f780cb01d64224655819b00820354af580cc8027016c0058003001e03b43e28092801b0044009800d000d004e00880190026003c39f805b00161664008801b05ba000417986310ada135400e802926aa0082014c56d09aa013436b876930661abc03e87a7056e04ccb1890ad0d120404c4684d30806120c21e4021809a342c050842f086a07b4bb2401d8c62016c0058003001e03b4ccb890111521d2c463862b0c9e4b6c992801f00ba1adc09986ab300a0bac10c401b8022265200cc2f51329004e001800f09f2016c00580ed0ef61cfcccb890110f6166434786d7315e0dec2c8805d02da05c4263817509f600b455682d501b500460d881c1037206f400380113162016c0058003001e03b439f999711f24d5c00c80bf00f213cca169393007e017429b80128033016c0058003001e03b439f999711f24aa448088310d1e01ac05d8055061257ac12888fb029a4d542638537013a017497d801d0027231c6ba8651003d004602d800b0006003c07681c1000e06c4347873f332e23e495480bd0082035406681a5077657aca5980a702b6114c47d84c700ba15ecb938088801f003c00081290e9a003c17a82f30c621da4315800105ba02a40038bef120222a496d805d2b4a1d3417a82f30c621da40008009302226dc200400f874a5694a6283b9037206f4094874d030a05e400786f30ed20874318400f815613ec4d98317005a073c1a0400b8152001c00594cd05de095c1d2899503560b5c02e84d5037206f410e80d1098e007c00789b3298a04a4971802d009a061c0398b5b259a385a007c00b007a0e9417781ab132a570c0018297069206140c48371001d002e054800700b61a3c00180110016004c3158019315e49e402e80d70e7e1ae413f4019802618ac00880a9000e016c34780190e8200bc48088a900360b0435e827f264a1b8402e82dd0986030c3598ecb30c1006e00184ab071201ac05640138022016c34780030026006400d81130159006e347800300221cfc3c088ff1116016c03c84f30052231c9de938c802702a400380110d1e000c02d800b2a56035cc57805d090a00a402788c68017004402d800b0006035406984ab0199004600180110dea03dc08c981103ba4ea402d8003007e653c315862d32ad00469d4800b000600140698129006a60f435e80010c560042007c069001e004a00cc05b00060194062816f0175004639e80a9000e1a3cca7827f03ba64cc02e400f8152001c242862d00ba6604ca7400d8f8a0032005c73f0d1e02a4003878112061f4c47f888b1956586426184c707ae0174061803a8007002c4b5801b0016003c001801900222ee49d486ef18b9006e0058003003200443a0802f13c223e4939801b008e4f8c5fb401b80161d0400789e10006006434780110966317c02d95c317ee241c5b3400f801601d41ca8021001d000e00c800b0d1e041c35d8043061e001400195cf0e7e01d44808a0b072a006c0074003a99a003c001404380ba041c35d800b0d1e573c47c92730e7e09fc315805b24de0e6c9c185af001d006600c839500ea002a00cc01900161a3cae788f924e6))) (q (ReplayFast.packedGroup 4 0x17b4045862b0c410026001807900010016005800300b60234006800500fe00040b2807929ea228c4198009010a533404a86bd04a60e5c00b40098006002c002807f00b602340b2800100f253d445188311142222c453939d001e00342f38011072e002404a40118006002c002807f00021d0c279805b011a05942f3826b18aa0c1c4db94c53022047c102850d0a6e03e2007c0030016001403f80010e8613cc02c868d0056008c18a86150682047c0ee850d1b62313a006c00b0006016c01340058016000cc579879004d0006005800300b6009c00298af000a003c00680010016000c072805b004e35d4046874b00221d842a2970b00a601c41229453012a4b8c1cb85231be62eb2008c00b0006016c046807f02ca003400080050ada0b7407280270d561d2c5d18769011618ac35c94f5114622a437186e90d26130c04280c3020a6182002c00f0f8a001c00680490016000c02d808d0eea009c072809100620014012806d174615ec184808b09e201fc2ec87590e8e1bb4406400f81320036001800b00b6009c072800f002201b43a3808d06120034a6680ed010e022c2ec86ab010a09443ba801301221d64619805f10a601fca5986d702b6113a009c05b0016000c013800d299a00440368085011a1c44c57807e8023002c00180e500b6) (q (ReplayFast.packedGroup 3 0x16c01394c53022551408f81dd03ea030c359888300961e341eb888b091e22bc261859c8013016c0058003011a0034042825101da00042f380fb004e002403f806d000a024434684f1042a022c007882910a600e413d95eb2966025416e839502b61b442a4844e801f000c005806d001a021400280910002023427882150116094407685e701f60c243a2868d01ce219c42095290672073431586350c6e4ffcacf9973012a209c95498c6801b002c001806d011a0c243ba800900fe009c2bd80010e8a0014048868d0bce625ca5a94cd018603741eb9635086202540ad83ed072e4e9c015885510a655cc4188c330cfa) (ReplayFast.packedGroup 0 0xa8003001600042f3868d000a024400480a91366001c27887430a72)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38066 : (runProg 6 (evenMask 217) (s38066,get4 s38066 0) p38066).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h42 h46 h47 h64 h78 h91 h94 h96 h103 h106 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u124 (R u96 (R u91 Z1427 91) 96) 124)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s38066 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3427,Z7200,(R u1 Z4 1)⟩,⟨Z908,Z4485,(R (R Z7753 u64 64) u94 94),Z908⟩,⟨(R u103 Z1792 103),Z5557,(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2608,(R Z6616 u46 46),Z2608,Z2608⟩⟩,⟨⟨(R u68 Z168 68),Z3690,(R Z7342 u64 64),(R u68 Z168 68)⟩,⟨Z1101,Z4673,Z1101,Z1101⟩,⟨Z1966,Z5819,Z1966,Z1966⟩,⟨(R u117 Z2748 117),(R Z6832 u92 92),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3877,Z7462,(R u1 Z389 1)⟩,⟨(R u96 Z1226 96),Z5137,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u121 Z2128 121),Z6110,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2903,(R Z6945 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u78 Z685 78),Z4237,(R Z7611 u64 64),(R u78 Z685 78)⟩,⟨(R Z1496 u94 94),Z5297,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u78 Z2390 78),Z6378,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7072 u94 94),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3503,(R (R Z7245 u47 47) u92 92),(R u65 Z28 65)⟩,⟨Z956,Z4511,(R Z7786 u64 64),Z956⟩,⟨(R u4 Z1834 4),Z5576,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2660 u123 123),(R Z6674 u46 46),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u65 Z212 65),Z3737,(R (R Z7394 u46 46) u64 64),(R u65 Z212 65)⟩,⟨Z1132,Z4706,Z1132,Z1132⟩,⟨(R u103 Z2010 103),Z5845,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2780 117),(R (R Z6880 u46 46) u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u42 Z456 42),Z3970,(R (R Z7483 u46 46) u47 47),(R u42 Z456 42)⟩,⟨(R u121 Z1280 121),Z5177,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2220,Z6174,Z2220,Z2220⟩,⟨(R u57 Z2927 57),(R (R Z6988 u46 46) u92 92),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z713 15),Z4284,(R (R Z7649 u47 47) u94 94),(R u15 Z713 15)⟩,⟨(R u96 Z1581 96),Z5335,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6448 u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7108 u94 94),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3566,(R Z7269 u47 47),Z88⟩,⟨(R u68 Z1002 68),Z4622,(R (R Z7814 u46 46) u64 64),(R u68 Z1002 68)⟩,⟨(R u53 Z1879 53),Z5687,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u124 Z2694 124),(R Z6728 u47 47),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u78 Z269 78),Z3784,(R Z7423 u92 92),(R u78 Z269 78)⟩,⟨Z1163,Z5061,Z1163,Z1163⟩,⟨(R u103 Z2029 103),Z5962,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u53 Z2819 53),(R Z6907 u94 94),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z555 4),Z4164,(R Z7516 u92 92),(R u4 Z555 4)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5203,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u124 Z2274 124),Z6262,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u57 Z2953 57),(R Z7012 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4309,(R (R Z7688 u92 92) u94 94),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u96 (R Z1657 u92 92) 96),Z5390,(R u96 (R Z1657 u92 92) 96),(R u96 (R Z1657 u92 92) 96)⟩,⟨Z2495,(R Z6514 u92 92),Z2495,Z2495⟩,⟨(R u124 Z3307 124),Z7146,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3613,Z7295,(R u4 Z150 4)⟩,⟨(R u117 Z1064 117),Z4648,(R (R Z7847 u47 47) u64 64),(R u117 Z1064 117)⟩,⟨Z1937,Z5792,Z1937,Z1937⟩,⟨(R u53 Z2726 53),(R Z6790 u47 47),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3829,(R Z7442 u92 92),(R u4 Z346 4)⟩,⟨Z1186,Z5086,Z1186,Z1186⟩,⟨Z2067,(R Z6026 u64 64),Z2067,Z2067⟩,⟨(R Z2880 u64 64),Z6925,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u15 Z613 15),Z4187,(R Z7560 u64 64),(R u15 Z613 15)⟩,⟨(R (R (R Z1417 u27 27) u32 32) u60 60),Z5254,(R (R (R Z1417 u27 27) u32 32) u60 60),(R (R (R Z1417 u27 27) u32 32) u60 60)⟩,⟨Z2328,Z6318,Z2328,Z2328⟩,⟨(R u124 Z3095 124),(R Z7034 u47 47),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z871,Z4402,(R (R Z7724 u47 47) u92 92),Z871⟩,⟨Z1735,Z5411,Z1735,Z1735⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6565 u64 64) u94 94),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3359,Z7179,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3470,(R Z7214 u64 64),(R u1 Z12 1)⟩,⟨Z915,Z4490,(R (R Z7759 u46 46) u94 94),Z915⟩,⟨(R u103 Z1802 103),Z5561,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2613,(R Z6628 u64 64),Z2613,Z2613⟩⟩,⟨⟨(R u68 Z172 68),Z3707,(R Z7356 u94 94),(R u68 Z172 68)⟩,⟨Z1114,Z4686,Z1114,Z1114⟩,⟨Z1970,Z5826,Z1970,Z1970⟩,⟨(R u117 Z2752 117),(R (R Z6845 u47 47) u94 94),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3881,(R Z7467 u64 64),(R u1 Z398 1)⟩,⟨(R u57 Z1242 57),Z5161,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R u42 Z2157 42) u46 46),(R Z6130 u94 94),(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨Z2907,Z6964,Z2907,Z2907⟩⟩,⟨⟨(R u78 Z693 78),Z4245,(R (R Z7629 u46 46) u64 64),(R u78 Z693 78)⟩,⟨Z1507,Z5302,Z1507,Z1507⟩,⟨(R u103 Z2429 103),Z6394,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨(R Z3183 u46 46),(R Z7079 u47 47),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3530,(R Z7251 u94 94),(R u65 Z32 65)⟩,⟨Z970,Z4594,(R (R Z7791 u46 46) u47 47),Z970⟩,⟨(R u68 Z1848 68),Z5582,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2665 u123 123),(R (R Z6692 u46 46) u47 47),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u65 Z219 65),Z3756,Z7399,(R u65 Z219 65)⟩,⟨Z1141,Z4715,Z1141,Z1141⟩,⟨(R u103 Z2014 103),Z5852,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2784 117),Z6886,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z490 u106 106),Z4126,(R (R Z7487 u47 47) u64 64),(R Z490 u106 106)⟩,⟨Z1293,Z5182,Z1293,Z1293⟩,⟨Z2230,Z6206,Z2230,Z2230⟩,⟨(R u121 Z2932 121),(R Z6992 u94 94),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 Z722 15),Z4288,Z7660,(R u15 Z722 15)⟩,⟨(R u96 Z1588 96),Z5354,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2481,Z6462,Z2481,Z2481⟩,⟨(R Z3259 u123 123),(R Z7119 u92 92),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3583,(R Z7279 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1015 68),Z4629,(R Z7828 u46 46),(R u68 Z1015 68)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5693,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u124 Z2700 124),(R Z6747 u64 64),(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u15 Z289 15),Z3794,Z7428,(R u15 Z289 15)⟩,⟨Z1169,Z5068,Z1169,Z1169⟩,⟨Z2046,Z5982,Z2046,Z2046⟩,⟨(R u117 (R u103 Z2835 103) 117),Z6911,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u4 Z563 4),Z4169,(R (R Z7521 u64 64) u92 92),(R u4 Z563 4)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5223,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u124 Z2287 124),(R Z6282 u47 47),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7018 u46 46),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u1 Z814 1),Z4374,(R Z7700 u92 92),(R u1 Z814 1)⟩,⟨(R u1 Z1672 1),Z5396,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2499,(R Z6526 u92 92),Z2499,Z2499⟩,⟨Z3317,(R Z7159 u46 46),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3642,Z7299,(R u4 Z156 4)⟩,⟨Z1070,Z4654,Z1070,Z1070⟩,⟨(R Z1949 u46 46),Z5800,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2735 53),Z6797,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3835,(R (R Z7449 u46 46) u94 94),(R u4 Z353 4)⟩,⟨Z1205,Z5107,Z1205,Z1205⟩,⟨Z2073,Z6038,Z2073,Z2073⟩,⟨(R Z2884 u64 64),(R Z6931 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z619,Z4197,(R Z7567 u92 92),Z619⟩,⟨Z1447,Z5281,Z1447,Z1447⟩,⟨Z2336,(R Z6334 u46 46),Z2336,Z2336⟩,⟨(R u124 (R (R Z3102 u92 92) u123 123) 124),Z7038,(R u124 (R (R Z3102 u92 92) u123 123) 124),(R u124 (R (R Z3102 u92 92) u123 123) 124)⟩⟩,⟨⟨Z882,Z4407,(R (R Z7728 u46 46) u92 92),Z882⟩,⟨(R Z1760 u106 106),Z5523,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2573,Z6578,Z2573,Z2573⟩,⟨Z3376,(R Z7184 u46 46),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3488,Z7229,(R u1 Z18 1)⟩,⟨Z930,Z4496,(R (R Z7764 u46 46) u94 94),Z930⟩,⟨Z1815,Z5566,Z1815,Z1815⟩,⟨Z2634,(R Z6652 u64 64),Z2634,Z2634⟩⟩,⟨⟨(R u1 Z176 1),Z3716,Z7364,(R u1 Z176 1)⟩,⟨(R Z1123 u94 94),Z4692,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1974,Z5831,Z1974,Z1974⟩,⟨(R u53 Z2756 53),(R Z6862 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3885,Z7474,(R u65 Z422 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5166,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R (R u42 Z2162 42) u46 46),Z6150,(R (R u42 Z2162 42) u46 46),(R (R u42 Z2162 42) u46 46)⟩,⟨Z2911,Z6976,Z2911,Z2911⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4250,(R (R Z7633 u92 92) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R (R Z1524 u14 14) u32 32),Z5308,(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨(R u103 Z2438 103),Z6413,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨(R Z3206 u94 94),(R Z7085 u94 94),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3538,(R (R Z7256 u64 64) u94 94),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z980 4),Z4606,Z7797,(R u4 Z980 4)⟩,⟨(R u68 Z1857 68),Z5674,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2672,(R Z6702 u47 47),Z2672,Z2672⟩⟩,⟨⟨(R Z250 u14 14),Z3761,(R Z7407 u46 46),(R Z250 u14 14)⟩,⟨Z1153,Z4719,Z1153,Z1153⟩,⟨(R u103 Z2021 103),Z5859,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2788 117),(R Z6898 u47 47),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z517 u27 27),Z4143,(R Z7501 u92 92),(R Z517 u27 27)⟩,⟨Z1300,Z5188,Z1300,Z1300⟩,⟨(R Z2239 u123 123),(R Z6220 u46 46),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u121 Z2941 121),(R Z6999 u94 94),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z758,Z4293,Z7667,Z758⟩,⟨(R u96 Z1640 96),Z5358,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2485,(R Z6482 u47 47),Z2485,Z2485⟩,⟨(R u124 (R u96 Z3297 96) 124),(R Z7128 u94 94),(R u124 (R u96 Z3297 96) 124),(R u124 (R u96 Z3297 96) 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3591,(R Z7283 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1032 53),Z4636,(R Z7836 u64 64),(R u53 Z1032 53)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5698,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u124 Z2707 124),(R Z6763 u64 64),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u103 Z323 103),Z3803,Z7432,(R u103 Z323 103)⟩,⟨Z1176,Z5074,Z1176,Z1176⟩,⟨(R Z2053 u39 39),Z5998,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u117 Z2845 117),Z6915,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z577 68),Z4175,(R (R Z7527 u46 46) u94 94),(R u68 Z577 68)⟩,⟨(R u91 Z1384 91),Z5229,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z6292 u64 64),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u121 Z2979 121),(R Z7024 u47 47),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4392,(R Z7707 u92 92),(R u65 Z843 65)⟩,⟨(R u65 Z1698 65),Z5401,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2504,(R Z6538 u94 94),Z2504,Z2504⟩,⟨Z3331,(R (R Z7169 u46 46) u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3649,(R Z7304 u47 47),(R u68 Z160 68)⟩,⟨Z1084,Z4660,Z1084,Z1084⟩,⟨Z1955,Z5805,Z1955,Z1955⟩,⟨(R u117 Z2739 117),(R Z6805 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3854,Z7453,(R u68 Z367 68)⟩,⟨Z1212,Z5111,Z1212,Z1212⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6070,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨Z2893,Z6937,Z2893,Z2893⟩⟩,⟨⟨(R u78 Z634 78),Z4206,(R Z7583 u92 92),(R u78 Z634 78)⟩,⟨Z1470,Z5286,Z1470,Z1470⟩,⟨Z2346,(R Z6346 u64 64),Z2346,Z2346⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7050 u47 47),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z890,Z4415,(R Z7733 u94 94),Z890⟩,⟨(R Z1764 u106 106),Z5528,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2583,(R Z6590 u47 47),Z2583,Z2583⟩,⟨Z3412,(R Z7191 u92 92),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3495,(R Z7237 u64 64),(R u65 Z24 65)⟩,⟨(R Z942 u27 27),Z4506,(R (R Z7768 u64 64) u94 94),(R Z942 u27 27)⟩,⟨(R u4 Z1827 4),Z5571,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2645,(R Z6662 u47 47),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z202 65),Z3727,(R Z7385 u47 47),(R u65 Z202 65)⟩,⟨(R Z1127 u94 94),Z4701,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u103 Z2005 103),Z5839,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u53 Z2760 53),(R Z6874 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3954,(R Z7478 u64 64),(R u65 Z430 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5172,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2211 u47 47),Z6162,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u57 Z2920 57),Z6980,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u15 Z707 15),Z4268,(R (R Z7642 u64 64) u92 92),(R u15 Z707 15)⟩,⟨Z1568,Z5331,Z1568,Z1568⟩,⟨Z2454,(R Z6434 u46 46),Z2454,Z2454⟩,⟨Z3211,(R Z7091 u46 46),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3547,(R Z7262 u47 47),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z987 4),Z4615,(R Z7804 u46 46),(R u4 Z987 4)⟩,⟨(R u68 Z1863 68),Z5679,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2690 u60 60),Z6719,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u78 Z262 78),Z3776,Z7417,(R u78 Z262 78)⟩,⟨Z1158,Z4731,Z1158,Z1158⟩,⟨(R u103 Z2025 103),Z5868,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u53 Z2807 53),Z6902,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z546,Z4158,Z7510,Z546⟩,⟨Z1313,Z5196,Z1313,Z1313⟩,⟨(R u42 Z2243 42),(R Z6232 u64 64),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R (R u121 Z2945 121) u123 123),(R Z7006 u47 47),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4300,(R Z7678 u46 46),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z5382,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨Z2491,(R (R Z6494 u92 92) u94 94),Z2491,Z2491⟩,⟨(R u124 Z3302 124),(R (R Z7136 u64 64) u94 94),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3596,(R (R Z7289 u46 46) u64 64),(R u4 Z146 4)⟩,⟨(R u117 Z1056 117),Z4644,(R (R Z7841 u47 47) u64 64),(R u117 Z1056 117)⟩,⟨(R u117 Z1917 117),Z5704,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2721 53),(R Z6782 u92 92),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3823,(R Z7436 u92 92),(R u4 Z339 4)⟩,⟨Z1180,Z5081,Z1180,Z1180⟩,⟨(R u103 Z2060 103),(R Z6014 u46 46),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2859,(R Z6921 u92 92),Z2859,Z2859⟩⟩,⟨⟨(R Z595 u92 92),Z4183,(R Z7535 u46 46),(R Z595 u92 92)⟩,⟨(R (R (R u91 Z1392 91) u92 92) u123 123),Z5234,(R (R (R u91 Z1392 91) u92 92) u123 123),(R (R (R u91 Z1392 91) u92 92) u123 123)⟩,⟨Z2322,(R Z6306 u92 92),Z2322,Z2322⟩,⟨(R u57 Z3013 57),(R Z7030 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z854 65),Z4396,(R (R Z7717 u64 64) u92 92),(R u65 Z854 65)⟩,⟨(R u42 Z1720 42),Z5406,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6556 u46 46) u94 94),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3352,Z7173,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3674,(R Z7329 u47 47),(R u68 Z164 68)⟩,⟨Z1093,Z4668,Z1093,Z1093⟩,⟨Z1962,Z5812,Z1962,Z1962⟩,⟨(R u117 Z2743 117),Z6820,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3873,(R Z7457 u46 46),(R u68 Z377 68)⟩,⟨(R u96 Z1219 96),Z5130,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u121 Z2121 121),(R Z6086 u46 46),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2899,Z6941,Z2899,Z2899⟩⟩,⟨⟨(R u78 Z679 78),Z4230,(R (R Z7593 u46 46) u94 94),(R u78 Z679 78)⟩,⟨Z1484,Z5292,Z1484,Z1484⟩,⟨Z2382,(R Z6358 u92 92),Z2382,Z2382⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7067 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z899,Z4478,(R (R Z7744 u46 46) u94 94),Z899⟩,⟨(R Z1787 u39 39),Z5552,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2601,Z6602,Z2601,Z2601⟩,⟨Z3418,Z7195,Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3428,(R Z7201 u64 64),(R u1 Z8 1)⟩,⟨Z911,Z4486,(R (R Z7755 u46 46) u94 94),Z911⟩,⟨(R u103 Z1796 103),Z5558,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2609,(R Z6618 u47 47),Z2609,Z2609⟩⟩,⟨⟨(R u68 Z169 68),Z3691,(R (R Z7350 u47 47) u92 92),(R u68 Z169 68)⟩,⟨Z1103,Z4674,Z1103,Z1103⟩,⟨Z1967,Z5821,Z1967,Z1967⟩,⟨(R u117 Z2749 117),(R (R Z6838 u64 64) u92 92),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3878,Z7463,(R u1 Z392 1)⟩,⟨(R u96 Z1228 96),Z5158,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2131 u106 106),Z6114,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2904,Z6947,Z2904,Z2904⟩⟩,⟨⟨(R u78 Z687 78),Z4238,(R Z7619 u46 46),(R u78 Z687 78)⟩,⟨(R Z1497 u94 94),Z5298,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u78 Z2394 78),Z6382,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R Z3180 u64 64),Z7073,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3505,(R Z7246 u92 92),(R u65 Z29 65)⟩,⟨(R u91 Z958 91),Z4512,(R Z7787 u46 46),(R u91 Z958 91)⟩,⟨(R u4 Z1836 4),Z5577,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2661 u123 123),(R Z6678 u47 47),(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u65 Z213 65),Z3738,(R Z7395 u47 47),(R u65 Z213 65)⟩,⟨Z1134,Z4708,Z1134,Z1134⟩,⟨(R u103 Z2011 103),Z5846,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2781 117),(R (R Z6882 u47 47) u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z461 u14 14),Z3971,(R Z7484 u46 46),(R Z461 u14 14)⟩,⟨Z1288,Z5178,Z1288,Z1288⟩,⟨Z2222,Z6182,Z2222,Z2222⟩,⟨(R u57 Z2928 57),(R (R Z6989 u47 47) u92 92),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u15 Z716 15),Z4285,(R (R Z7651 u64 64) u94 94),(R u15 Z716 15)⟩,⟨(R u96 Z1583 96),Z5336,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6450 u92 92),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨(R Z3237 u47 47),Z7110,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3568,(R Z7271 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1006 68),Z4624,(R Z7819 u46 46),(R u68 Z1006 68)⟩,⟨(R u53 Z1888 53),Z5689,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2695,(R Z6730 u64 64),Z2695,Z2695⟩⟩,⟨⟨(R u78 Z274 78),Z3787,(R Z7424 u94 94),(R u78 Z274 78)⟩,⟨Z1165,Z5065,Z1165,Z1165⟩,⟨Z2030,Z5966,Z2030,Z2030⟩,⟨(R u53 Z2821 53),Z6908,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z557 4),Z4166,(R Z7517 u92 92),(R u4 Z557 4)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5204,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u124 Z2276 124),Z6270,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u57 (R u42 Z2954 42) 57),(R Z7013 u47 47),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u96 Z803 96),Z4310,(R (R Z7691 u92 92) u94 94),(R u96 Z803 96)⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),Z5391,(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,⟨Z2496,(R (R Z6518 u46 46) u92 92),Z2496,Z2496⟩,⟨(R u124 (R u96 Z3308 96) 124),Z7150,(R u124 (R u96 Z3308 96) 124),(R u124 (R u96 Z3308 96) 124)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3620,(R Z7296 u92 92),(R u4 Z152 4)⟩,⟨(R u117 Z1065 117),Z4650,(R (R Z7849 u46 46) u47 47),(R u117 Z1065 117)⟩,⟨(R Z1945 u46 46),Z5794,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2728 53),(R Z6792 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3830,(R (R Z7443 u64 64) u92 92),(R u4 Z347 4)⟩,⟨Z1195,Z5087,Z1195,Z1195⟩,⟨Z2070,(R Z6028 u64 64),Z2070,Z2070⟩,⟨(R Z2881 u64 64),Z6926,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u15 Z614 15),Z4188,(R Z7562 u46 46),(R u15 Z614 15)⟩,⟨(R (R Z1418 u27 27) u60 60),Z5256,(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨Z2330,Z6322,Z2330,Z2330⟩,⟨(R u124 (R Z3099 u123 123) 124),(R (R Z7035 u47 47) u64 64),(R u124 (R Z3099 u123 123) 124),(R u124 (R Z3099 u123 123) 124)⟩⟩,⟨⟨Z875,Z4403,(R Z7725 u92 92),Z875⟩,⟨Z1741,Z5413,Z1741,Z1741⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6566 u64 64) u94 94),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3372,Z7180,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3471,(R Z7224 u47 47),(R u1 Z13 1)⟩,⟨Z916,Z4491,(R (R Z7760 u47 47) u94 94),Z916⟩,⟨(R u103 Z1803 103),Z5562,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2622,Z6630,Z2622,Z2622⟩⟩,⟨⟨(R u68 Z173 68),Z3710,(R (R Z7358 u46 46) u94 94),(R u68 Z173 68)⟩,⟨Z1115,Z4688,Z1115,Z1115⟩,⟨Z1971,Z5827,Z1971,Z1971⟩,⟨Z2753,(R (R Z6847 u64 64) u94 94),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z415 65),Z3882,Z7468,(R u65 Z415 65)⟩,⟨(R u57 Z1244 57),Z5163,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R u42 Z2158 42) u46 46),Z6138,(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,⟨Z2908,(R Z6970 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R u78 Z696 78),Z4246,(R Z7630 u47 47),(R u78 Z696 78)⟩,⟨Z1509,Z5303,Z1509,Z1509⟩,⟨(R u103 Z2432 103),(R Z6398 u64 64),(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨(R (R Z3184 u46 46) u64 64),Z7080,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3531,(R (R Z7253 u46 46) u94 94),(R u65 Z33 65)⟩,⟨(R u4 Z973 4),Z4596,(R (R Z7793 u46 46) u64 64),(R u4 Z973 4)⟩,⟨(R u68 Z1851 68),Z5583,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2666,(R Z6694 u46 46),Z2666,Z2666⟩⟩,⟨⟨Z225,Z3758,(R Z7400 u92 92),Z225⟩,⟨Z1146,Z4716,Z1146,Z1146⟩,⟨(R u103 Z2016 103),Z5853,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 Z2785 117),Z6892,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z493,Z4127,(R Z7488 u64 64),Z493⟩,⟨Z1294,Z5183,Z1294,Z1294⟩,⟨Z2233,Z6210,Z2233,Z2233⟩,⟨(R u121 Z2933 121),(R Z6995 u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),Z4290,Z7662,(R (R u15 Z728 15) u47 47)⟩,⟨(R u91 Z1590 91),Z5355,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2482,Z6470,Z2482,Z2482⟩,⟨(R Z3263 u123 123),(R Z7122 u92 92),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3585,(R Z7280 u47 47),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1018 u92 92),Z4630,(R (R Z7829 u46 46) u64 64),(R Z1018 u92 92)⟩,⟨(R u117 Z1903 117),Z5694,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u124 Z2701 124),Z6749,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u15 Z295 15),Z3799,Z7429,(R u15 Z295 15)⟩,⟨Z1172,Z5069,Z1172,Z1172⟩,⟨Z2047,(R Z5986 u92 92),Z2047,Z2047⟩,⟨(R u117 Z2836 117),Z6912,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z564 4),Z4170,(R Z7522 u94 94),(R u4 Z564 4)⟩,⟨(R u91 Z1378 91),Z5226,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2290 u106 106),(R Z6284 u47 47),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7020,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u1 Z817 1),Z4376,(R (R Z7701 u46 46) u92 92),(R u1 Z817 1)⟩,⟨(R u65 Z1689 65),Z5397,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2500,(R (R Z6530 u64 64) u92 92),Z2500,Z2500⟩,⟨Z3321,(R Z7162 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3644,Z7300,(R u4 Z157 4)⟩,⟨Z1076,Z4656,Z1076,Z1076⟩,⟨(R Z1950 u46 46),Z5801,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2736 53),Z6798,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3837,(R (R Z7450 u47 47) u94 94),(R u68 Z361 68)⟩,⟨(R Z1207 u32 32),Z5108,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2076,Z6042,Z2076,Z2076⟩,⟨(R Z2885 u64 64),Z6934,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u78 Z631 78),Z4198,(R Z7575 u47 47),(R u78 Z631 78)⟩,⟨Z1450,Z5283,Z1450,Z1450⟩,⟨Z2342,(R Z6338 u47 47),Z2342,Z2342⟩,⟨(R u124 (R (R Z3103 u92 92) u123 123) 124),(R Z7042 u92 92),(R u124 (R (R Z3103 u92 92) u123 123) 124),(R u124 (R (R Z3103 u92 92) u123 123) 124)⟩⟩,⟨⟨Z885,Z4408,(R (R (R Z7729 u46 46) u64 64) u92 92),Z885⟩,⟨Z1761,Z5524,Z1761,Z1761⟩,⟨Z2576,Z6582,Z2576,Z2576⟩,⟨Z3378,(R Z7185 u47 47),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3489,(R Z7234 u46 46),(R u65 Z20 65)⟩,⟨(R Z938 u27 27),Z4498,(R (R (R Z7765 u46 46) u64 64) u94 94),(R Z938 u27 27)⟩,⟨Z1818,Z5567,Z1818,Z1818⟩,⟨Z2635,Z6654,Z2635,Z2635⟩⟩,⟨⟨(R u1 Z180 1),Z3718,(R Z7367 u47 47),(R u1 Z180 1)⟩,⟨(R Z1124 u94 94),Z4693,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1975,Z5833,Z1975,Z1975⟩,⟨(R u53 Z2757 53),(R Z6865 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3886,(R Z7475 u46 46),(R u65 Z424 65)⟩,⟨(R u121 Z1268 121),Z5168,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2189,(R Z6154 u46 46),Z2189,Z2189⟩,⟨(R u57 Z2914 57),Z6977,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4252,(R (R Z7639 u46 46) u92 92),(R (R u78 Z703 78) u94 94)⟩,⟨(R (R Z1526 u14 14) u32 32),Z5309,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R u103 Z2441 103),Z6418,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨(R Z3207 u94 94),Z7086,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3540,Z7259,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z982 4),Z4607,(R Z7799 u46 46),(R u4 Z982 4)⟩,⟨(R u68 Z1859 68),Z5675,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2673,(R (R Z6708 u47 47) u64 64),Z2673,Z2673⟩⟩,⟨⟨(R Z253 u14 14),Z3762,(R Z7408 u47 47),(R Z253 u14 14)⟩,⟨Z1155,Z4720,Z1155,Z1155⟩,⟨(R u103 Z2022 103),Z5862,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2789 117),Z6899,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u91 Z529 91),Z4144,(R Z7502 u94 94),(R u91 Z529 91)⟩,⟨Z1302,Z5189,Z1302,Z1302⟩,⟨(R Z2240 u123 123),(R Z6222 u47 47),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u121 Z2942 121),(R (R Z7000 u64 64) u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z765 15),Z4294,Z7671,(R u15 Z765 15)⟩,⟨(R u96 Z1641 96),Z5359,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2487,(R Z6484 u47 47),Z2487,Z2487⟩,⟨(R u96 Z3299 96),(R Z7131 u94 94),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3593,(R Z7286 u64 64),(R u4 Z143 4)⟩,⟨(R u53 Z1038 53),Z4641,(R (R Z7837 u46 46) u47 47),(R u53 Z1038 53)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5700,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u124 Z2709 124),(R Z6778 u64 64),(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R Z328 u79 79),Z3805,(R Z7433 u64 64),(R Z328 u79 79)⟩,⟨Z1177,Z5076,Z1177,Z1177⟩,⟨(R u103 Z2057 103),Z6000,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z6916 u64 64),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u68 Z581 68),Z4176,(R (R Z7528 u47 47) u94 94),(R u68 Z581 68)⟩,⟨(R (R (R u91 Z1389 91) u92 92) u123 123),Z5230,(R (R (R u91 Z1389 91) u92 92) u123 123),(R (R (R u91 Z1389 91) u92 92) u123 123)⟩,⟨(R (R Z2319 u46 46) u47 47),Z6294,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R u121 Z2981 121),Z7025,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4393,(R (R Z7708 u46 46) u92 92),(R u65 Z845 65)⟩,⟨(R u65 Z1700 65),Z5402,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2505,(R Z6546 u94 94),Z2505,Z2505⟩,⟨Z3337,(R Z7170 u47 47),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3651,Z7305,(R u68 Z161 68)⟩,⟨Z1087,Z4665,Z1087,Z1087⟩,⟨Z1957,Z5806,Z1957,Z1957⟩,⟨(R u117 Z2740 117),(R Z6814 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3861,Z7454,(R u68 Z371 68)⟩,⟨(R u96 Z1213 96),Z5113,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6074,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨Z2895,Z6938,Z2895,Z2895⟩⟩,⟨⟨(R u78 Z635 78),Z4218,(R (R Z7584 u46 46) u92 92),(R u78 Z635 78)⟩,⟨Z1471,Z5288,Z1471,Z1471⟩,⟨Z2347,(R Z6348 u64 64),Z2347,Z2347⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7051,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z894,Z4416,(R Z7736 u94 94),Z894⟩,⟨Z1765,Z5530,Z1765,Z1765⟩,⟨Z2585,(R Z6592 u47 47),Z2585,Z2585⟩,⟨Z3413,(R Z7192 u94 94),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3498,(R Z7239 u92 92),(R u65 Z25 65)⟩,⟨(R u91 Z945 91),Z4508,(R Z7775 u64 64),(R u91 Z945 91)⟩,⟨(R u4 Z1828 4),Z5572,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2646,Z6666,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z206 65),Z3729,(R Z7387 u64 64),(R u65 Z206 65)⟩,⟨(R Z1128 u94 94),Z4702,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u103 Z2007 103),Z5841,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2761 53),(R Z6877 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3959,(R Z7479 u46 46),(R u65 Z431 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5173,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2212 u47 47),(R Z6166 u64 64),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2921 57),(R Z6981 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u15 Z708 15),Z4278,(R Z7643 u94 94),(R u15 Z708 15)⟩,⟨(R u15 Z1569 15),Z5332,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2472,(R Z6438 u47 47),Z2472,Z2472⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7094 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3550,Z7263,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z989 4),Z4616,(R Z7808 u46 46),(R u4 Z989 4)⟩,⟨(R u68 Z1864 68),Z5683,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2691 u60 60),(R Z6721 u94 94),(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u78 Z263 78),Z3778,(R Z7419 u46 46),(R u78 Z263 78)⟩,⟨Z1160,Z4732,Z1160,Z1160⟩,⟨(R u103 Z2026 103),Z5871,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u53 Z2808 53),Z6904,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z548 4),Z4160,(R Z7511 u64 64),(R u4 Z548 4)⟩,⟨Z1322,Z5200,Z1322,Z1322⟩,⟨(R u42 Z2253 42),Z6234,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z2946,Z7007,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z797 78),Z4306,(R (R Z7682 u46 46) u47 47),(R u78 Z797 78)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z5383,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨Z2492,(R (R Z6496 u92 92) u94 94),Z2492,Z2492⟩,⟨(R u124 (R u96 Z3303 96) 124),Z7140,(R u124 (R u96 Z3303 96) 124),(R u124 (R u96 Z3303 96) 124)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3599,(R Z7290 u47 47),(R u4 Z147 4)⟩,⟨(R u117 Z1058 117),Z4645,(R (R Z7843 u46 46) u47 47),(R u117 Z1058 117)⟩,⟨Z1924,Z5707,Z1924,Z1924⟩,⟨(R u53 Z2722 53),Z6784,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3826,(R Z7438 u92 92),(R u4 Z340 4)⟩,⟨Z1181,Z5082,Z1181,Z1181⟩,⟨(R u103 Z2064 103),(R Z6018 u47 47),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2865,(R Z6922 u94 94),Z2865,Z2865⟩⟩,⟨⟨Z599,Z4184,(R Z7538 u64 64),Z599⟩,⟨(R (R u91 Z1393 91) u123 123),Z5249,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2323,(R Z6310 u94 94),Z2323,Z2323⟩,⟨(R u124 Z3089 124),(R (R Z7031 u46 46) u47 47),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z859,Z4398,(R (R Z7719 u46 46) u92 92),Z859⟩,⟨(R u42 Z1723 42),Z5407,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6560 u47 47) u94 94),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3353,Z7176,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3675,(R Z7331 u64 64),(R u68 Z165 68)⟩,⟨Z1098,Z4670,Z1098,Z1098⟩,⟨Z1963,Z5813,Z1963,Z1963⟩,⟨(R u117 Z2744 117),(R Z6825 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3874,(R Z7458 u47 47),(R u68 Z378 68)⟩,⟨(R u96 Z1222 96),Z5132,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2123 121),Z6094,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2900,(R Z6942 u46 46),Z2900,Z2900⟩⟩,⟨⟨(R u78 Z680 78),Z4233,(R (R Z7596 u64 64) u94 94),(R u78 Z680 78)⟩,⟨Z1485,Z5293,Z1485,Z1485⟩,⟨(R u78 Z2383 78),(R Z6362 u94 94),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7068,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z901,Z4480,(R (R Z7745 u47 47) u94 94),Z901⟩,⟨(R Z1788 u39 39),Z5553,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2602,Z6606,Z2602,Z2602⟩,⟨Z3422,Z7196,Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3465,(R Z7211 u46 46),(R u1 Z9 1)⟩,⟨Z913,Z4487,(R (R Z7756 u47 47) u94 94),Z913⟩,⟨(R u103 Z1797 103),Z5559,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2610,Z6622,Z2610,Z2610⟩⟩,⟨⟨(R u68 Z170 68),Z3692,(R (R Z7352 u64 64) u92 92),(R u68 Z170 68)⟩,⟨Z1105,Z4678,Z1105,Z1105⟩,⟨Z1968,Z5822,Z1968,Z1968⟩,⟨(R u117 Z2750 117),(R Z6839 u94 94),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z395 1),Z3879,(R Z7464 u46 46),(R u1 Z395 1)⟩,⟨Z1231,Z5159,Z1231,Z1231⟩,⟨(R u42 Z2138 42),Z6122,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z2905,(R Z6949 u94 94),Z2905,Z2905⟩⟩,⟨⟨(R u78 Z689 78),Z4239,Z7625,(R u78 Z689 78)⟩,⟨(R Z1498 u94 94),Z5299,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2395 u106 106),(R Z6386 u46 46),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7076,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3506,(R (R Z7247 u64 64) u92 92),(R u65 Z30 65)⟩,⟨(R u91 Z961 91),Z4590,(R Z7788 u47 47),(R u91 Z961 91)⟩,⟨(R u4 Z1837 4),Z5579,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2662,(R Z6688 u64 64),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z214 65),Z3739,(R (R Z7396 u47 47) u64 64),(R u65 Z214 65)⟩,⟨Z1135,Z4713,Z1135,Z1135⟩,⟨(R u103 Z2012 103),Z5848,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2782 117),Z6884,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u78 Z472 78),Z4122,(R (R Z7485 u46 46) u64 64),(R u78 Z472 78)⟩,⟨Z1289,Z5179,Z1289,Z1289⟩,⟨Z2224,(R Z6190 u92 92),Z2224,Z2224⟩,⟨(R u57 Z2929 57),(R Z6990 u92 92),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u15 Z717 15),Z4286,(R Z7656 u46 46),(R u15 Z717 15)⟩,⟨(R u96 (R u91 Z1584 91) 96),Z5338,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z6454 u94 94),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3247,(R Z7115 u47 47),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3581,(R Z7274 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1008 68),Z4626,(R Z7826 u64 64),(R u68 Z1008 68)⟩,⟨(R u53 Z1891 53),Z5691,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u124 Z2697 124),Z6734,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨Z277,Z3789,Z7425,Z277⟩,⟨Z1166,Z5066,Z1166,Z1166⟩,⟨Z2042,Z5970,Z2042,Z2042⟩,⟨(R u117 Z2833 117),Z6909,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z560 4),Z4167,(R (R Z7518 u46 46) u92 92),(R u4 Z560 4)⟩,⟨(R Z1338 u92 92),Z5206,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u124 Z2278 124),Z6274,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u57 Z2955 57),Z7014,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u96 Z804 96),Z4311,(R (R (R Z7693 u46 46) u92 92) u94 94),(R u96 Z804 96)⟩,⟨Z1659,Z5393,Z1659,Z1659⟩,⟨Z2497,(R (R Z6522 u47 47) u92 92),Z2497,Z2497⟩,⟨(R u124 (R u96 Z3309 96) 124),(R Z7151 u64 64),(R u124 (R u96 Z3309 96) 124),(R u124 (R u96 Z3309 96) 124)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3632,(R Z7297 u94 94),(R u4 Z153 4)⟩,⟨(R u117 Z1067 117),Z4652,(R (R (R Z7850 u46 46) u47 47) u64 64),(R u117 Z1067 117)⟩,⟨(R Z1946 u46 46),Z5795,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2729 53),Z6794,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3831,(R Z7444 u94 94),(R u4 Z351 4)⟩,⟨Z1198,Z5103,Z1198,Z1198⟩,⟨Z2071,Z6030,Z2071,Z2071⟩,⟨Z2882,(R Z6928 u46 46),Z2882,Z2882⟩⟩,⟨⟨(R u15 Z615 15),Z4190,(R (R Z7563 u46 46) u64 64),(R u15 Z615 15)⟩,⟨(R (R (R Z1419 u27 27) u32 32) u60 60),Z5257,(R (R (R Z1419 u27 27) u32 32) u60 60),(R (R (R Z1419 u27 27) u32 32) u60 60)⟩,⟨Z2332,Z6326,Z2332,Z2332⟩,⟨(R u124 (R (R Z3100 u92 92) u123 123) 124),(R Z7036 u64 64),(R u124 (R (R Z3100 u92 92) u123 123) 124),(R u124 (R (R Z3100 u92 92) u123 123) 124)⟩⟩,⟨⟨Z877,Z4404,(R (R Z7726 u64 64) u92 92),Z877⟩,⟨Z1744,Z5414,Z1744,Z1744⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6568 u64 64) u94 94),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3373,Z7181,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3477,(R Z7226 u64 64),(R u1 Z15 1)⟩,⟨Z917,Z4493,(R (R Z7762 u64 64) u94 94),Z917⟩,⟨Z1805,Z5564,Z1805,Z1805⟩,⟨Z2623,Z6634,Z2623,Z2623⟩⟩,⟨⟨(R u68 Z174 68),Z3712,(R (R Z7359 u47 47) u94 94),(R u68 Z174 68)⟩,⟨Z1118,Z4689,Z1118,Z1118⟩,⟨Z1972,Z5828,Z1972,Z1972⟩,⟨(R u53 Z2754 53),Z6851,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3883,(R Z7471 u47 47),(R u65 Z418 65)⟩,⟨(R u57 Z1245 57),Z5164,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R u42 Z2159 42) u46 46),Z6140,(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨Z2909,(R Z6971 u92 92),Z2909,Z2909⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4247,(R (R Z7631 u47 47) u64 64),(R (R u78 Z699 78) u94 94)⟩,⟨Z1518,Z5305,Z1518,Z1518⟩,⟨Z2433,(R Z6400 u64 64),Z2433,Z2433⟩,⟨Z3196,(R Z7081 u64 64),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3534,(R (R Z7254 u47 47) u94 94),(R u65 Z34 65)⟩,⟨(R u4 Z976 4),Z4601,(R (R Z7795 u47 47) u64 64),(R u4 Z976 4)⟩,⟨(R u68 Z1853 68),Z5586,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2667,(R (R Z6698 u46 46) u64 64),Z2667,Z2667⟩⟩,⟨⟨Z228,Z3759,(R Z7401 u94 94),Z228⟩,⟨Z1148,Z4717,Z1148,Z1148⟩,⟨(R u103 Z2018 103),Z5855,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 Z2786 117),Z6895,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u15 Z500 15),Z4134,(R Z7491 u94 94),(R u15 Z500 15)⟩,⟨Z1296,Z5185,Z1296,Z1296⟩,⟨(R Z2236 u123 123),Z6214,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u121 Z2934 121),(R (R Z6997 u46 46) u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),Z4291,Z7665,(R (R u15 Z729 15) u47 47)⟩,⟨(R u91 Z1592 91),Z5356,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2483,Z6474,Z2483,Z2483⟩,⟨(R u96 Z3294 96),(R (R Z7124 u46 46) u92 92),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3586,Z7281,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1023,Z4632,(R (R Z7831 u47 47) u64 64),Z1023⟩,⟨(R u117 Z1905 117),Z5696,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u124 Z2703 124),(R Z6753 u92 92),(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R Z304 u39 39),Z3800,(R Z7430 u46 46),(R Z304 u39 39)⟩,⟨Z1174,Z5071,Z1174,Z1174⟩,⟨Z2050,(R Z5990 u94 94),Z2050,Z2050⟩,⟨(R u117 Z2843 117),(R Z6913 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z566 4),Z4171,(R Z7523 u94 94),(R u4 Z566 4)⟩,⟨(R u91 Z1379 91),Z5227,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2295,Z6286,Z2295,Z2295⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7021 u64 64),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z833,Z4386,(R (R Z7702 u47 47) u92 92),Z833⟩,⟨(R u65 Z1692 65),Z5398,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2502,(R (R Z6532 u64 64) u92 92),Z2502,Z2502⟩,⟨Z3325,(R Z7166 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3645,Z7301,(R u4 Z158 4)⟩,⟨Z1081,Z4657,Z1081,Z1081⟩,⟨Z1951,Z5802,Z1951,Z1951⟩,⟨(R u117 Z2737 117),Z6800,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3840,(R Z7451 u94 94),(R u68 Z365 68)⟩,⟨(R Z1208 u32 32),Z5109,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2082,Z6050,Z2082,Z2082⟩,⟨Z2891,(R Z6935 u92 92),Z2891,Z2891⟩⟩,⟨⟨(R u78 Z632 78),Z4199,Z7576,(R u78 Z632 78)⟩,⟨Z1461,Z5284,Z1461,Z1461⟩,⟨Z2344,(R Z6340 u47 47),Z2344,Z2344⟩,⟨Z3105,Z7044,Z3105,Z3105⟩⟩,⟨⟨Z887,Z4413,(R (R (R Z7731 u47 47) u64 64) u92 92),Z887⟩,⟨(R Z1762 u106 106),Z5526,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2581,(R Z6586 u46 46),Z2581,Z2581⟩,⟨Z3380,(R Z7187 u64 64),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,(R Z7235 u47 47),(R u65 Z21 65)⟩,⟨Z940,Z4499,(R (R Z7766 u47 47) u94 94),Z940⟩,⟨(R u4 Z1822 4),Z5568,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2636,(R Z6658 u46 46),Z2636,Z2636⟩⟩,⟨⟨(R u1 Z181 1),Z3719,(R Z7369 u64 64),(R u1 Z181 1)⟩,⟨Z1125,Z4694,Z1125,Z1125⟩,⟨Z1976,Z5834,Z1976,Z1976⟩,⟨(R u53 Z2758 53),(R Z6868 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3907,(R Z7476 u47 47),(R u65 Z427 65)⟩,⟨(R u121 Z1270 121),Z5170,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2198,(R Z6158 u47 47),Z2198,Z2198⟩,⟨(R u57 Z2917 57),(R Z6978 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4258,(R (R Z7640 u47 47) u92 92),(R (R u78 Z704 78) u94 94)⟩,⟨Z1553,Z5312,Z1553,Z1553⟩,⟨(R u103 Z2444 103),Z6422,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨(R Z3208 u94 94),Z7087,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3545,Z7260,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z984 4),Z4608,Z7801,(R u4 Z984 4)⟩,⟨(R u68 Z1860 68),Z5676,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2678,Z6716,Z2678,Z2678⟩⟩,⟨⟨(R Z254 u14 14),Z3763,(R Z7410 u64 64),(R Z254 u14 14)⟩,⟨Z1156,Z4729,Z1156,Z1156⟩,⟨(R u103 Z2023 103),Z5864,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2805,(R Z6900 u64 64),Z2805,Z2805⟩⟩,⟨⟨(R u91 Z535 91),Z4154,Z7503,(R u91 Z535 91)⟩,⟨Z1305,Z5192,Z1305,Z1305⟩,⟨(R Z2241 u123 123),(R Z6224 u47 47),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u121 Z2943 121),Z7003,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z767 15),Z4295,(R Z7674 u46 46),(R u15 Z767 15)⟩,⟨(R u96 Z1642 96),Z5361,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2488,Z6486,Z2488,Z2488⟩,⟨(R u96 Z3300 96),(R (R Z7133 u46 46) u94 94),(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3594,(R (R Z7287 u46 46) u47 47),(R u4 Z144 4)⟩,⟨(R u53 Z1043 53),Z4642,(R Z7838 u46 46),(R u53 Z1043 53)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5701,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u124 Z2710 124),Z6779,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨Z334,Z3806,(R (R Z7434 u92 92) u94 94),Z334⟩,⟨Z1178,Z5079,Z1178,Z1178⟩,⟨(R u103 Z2058 103),Z6006,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u117 Z2847 117),Z6917,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z587 68),Z4181,(R Z7529 u94 94),(R u68 Z587 68)⟩,⟨(R (R (R u91 Z1390 91) u92 92) u123 123),Z5231,(R (R (R u91 Z1390 91) u92 92) u123 123),(R (R (R u91 Z1390 91) u92 92) u123 123)⟩,⟨(R Z2320 u46 46),Z6298,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u57 Z3010 57),(R Z7026 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4394,(R (R Z7711 u64 64) u92 92),(R u65 Z849 65)⟩,⟨Z1706,Z5403,Z1706,Z1706⟩,⟨Z2506,(R Z6550 u94 94),Z2506,Z2506⟩,⟨Z3341,(R (R Z7171 u47 47) u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3663,(R Z7306 u64 64),(R u68 Z162 68)⟩,⟨Z1088,Z4666,Z1088,Z1088⟩,⟨Z1959,Z5807,Z1959,Z1959⟩,⟨(R u117 Z2741 117),(R Z6817 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3866,Z7455,(R u68 Z372 68)⟩,⟨(R u96 Z1216 96),Z5114,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u57 Z2095 57),Z6078,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2897,Z6939,Z2897,Z2897⟩⟩,⟨⟨Z644,Z4224,(R Z7586 u92 92),Z644⟩,⟨Z1472,Z5290,Z1472,Z1472⟩,⟨Z2376,Z6350,Z2376,Z2376⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7052 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z895,Z4418,(R (R Z7738 u47 47) u94 94),Z895⟩,⟨Z1773,Z5531,Z1773,Z1773⟩,⟨Z2598,Z6594,Z2598,Z2598⟩,⟨Z3415,Z7193,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3500,(R Z7242 u92 92),(R u65 Z26 65)⟩,⟨(R u91 Z948 91),Z4509,(R Z7781 u64 64),(R u91 Z948 91)⟩,⟨(R u4 Z1831 4),Z5573,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2649,(R Z6670 u64 64),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z207 65),Z3733,(R Z7391 u64 64),(R u65 Z207 65)⟩,⟨Z1129,Z4704,Z1129,Z1129⟩,⟨(R u103 Z2008 103),Z5842,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2762 53),(R (R Z6878 u46 46) u47 47),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z436,Z3966,(R Z7480 u47 47),Z436⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5174,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2217,(R Z6168 u64 64),Z2217,Z2217⟩,⟨(R u57 Z2922 57),(R Z6983 u92 92),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u15 Z710 15),Z4280,(R Z7644 u94 94),(R u15 Z710 15)⟩,⟨(R u15 Z1573 15),Z5333,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6440 u47 47),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R Z3233 u64 64),(R Z7106 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3551,(R Z7264 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z990 4),Z4620,(R (R Z7812 u46 46) u47 47),(R u4 Z990 4)⟩,⟨Z1865,Z5685,Z1865,Z1865⟩,⟨(R Z2692 u60 60),Z6725,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨Z264,Z3780,(R Z7420 u47 47),Z264⟩,⟨Z1161,Z5057,Z1161,Z1161⟩,⟨(R u103 Z2027 103),Z5954,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u53 Z2810 53),Z6905,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z551 4),Z4161,(R (R Z7512 u92 92) u94 94),(R u4 Z551 4)⟩,⟨Z1334,Z5201,Z1334,Z1334⟩,⟨(R u42 Z2255 42),Z6246,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u57 Z2951 57),(R Z7008 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4307,(R (R Z7684 u46 46) u64 64),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),Z5388,(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,⟨Z2493,(R Z6502 u92 92),Z2493,Z2493⟩,⟨(R u96 Z3305 96),(R Z7142 u47 47),(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3601,(R (R Z7291 u47 47) u64 64),(R u4 Z148 4)⟩,⟨(R u117 Z1059 117),Z4646,(R Z7844 u46 46),(R u117 Z1059 117)⟩,⟨Z1928,Z5790,Z1928,Z1928⟩,⟨(R u53 Z2724 53),Z6787,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3827,(R (R Z7440 u46 46) u92 92),(R u4 Z341 4)⟩,⟨Z1182,Z5083,Z1182,Z1182⟩,⟨(R u103 Z2065 103),(R Z6020 u47 47),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2875,Z6923,Z2875,Z2875⟩⟩,⟨⟨(R u15 Z611 15),Z4185,Z7540,(R u15 Z611 15)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5250,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2325,Z6313,Z2325,Z2325⟩,⟨(R u124 Z3090 124),(R Z7032 u46 46),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z864,Z4400,(R (R Z7722 u64 64) u92 92),Z864⟩,⟨(R u42 Z1726 42),Z5408,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6562 u94 94),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3355,(R Z7177 u92 92),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3677,Z7334,(R u68 Z166 68)⟩,⟨Z1099,Z4671,Z1099,Z1099⟩,⟨Z1964,Z5816,Z1964,Z1964⟩,⟨(R u117 Z2745 117),(R Z6826 u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3875,Z7459,(R u68 Z379 68)⟩,⟨(R u96 Z1223 96),Z5134,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u121 Z2125 121),(R Z6098 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2901,(R Z6943 u47 47),Z2901,Z2901⟩⟩,⟨⟨(R u78 Z682 78),Z4234,(R Z7604 u64 64),(R u78 Z682 78)⟩,⟨Z1487,Z5294,Z1487,Z1487⟩,⟨(R u78 Z2384 78),Z6370,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7070,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z903,Z4482,(R Z7746 u94 94),Z903⟩,⟨Z1789,Z5554,Z1789,Z1789⟩,⟨Z2605,Z6610,Z2605,Z2605⟩,⟨Z3424,(R Z7198 u46 46),Z3424,Z3424⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3467,(R Z7212 u47 47),(R u1 Z10 1)⟩,⟨Z914,Z4488,(R (R Z7758 u64 64) u94 94),Z914⟩,⟨Z1799,Z5560,Z1799,Z1799⟩,⟨Z2611,(R Z6626 u64 64),Z2611,Z2611⟩⟩,⟨⟨(R u68 Z171 68),Z3696,(R Z7354 u94 94),(R u68 Z171 68)⟩,⟨Z1108,Z4679,Z1108,Z1108⟩,⟨Z1969,Z5824,Z1969,Z1969⟩,⟨(R u117 Z2751 117),(R (R Z6844 u46 46) u94 94),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z396 1),Z3880,(R Z7465 u47 47),(R u1 Z396 1)⟩,⟨Z1235,Z5160,Z1235,Z1235⟩,⟨(R u42 Z2151 42),(R Z6126 u92 92),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z2906,(R Z6958 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u78 Z691 78),Z4240,(R Z7626 u64 64),(R u78 Z691 78)⟩,⟨Z1505,Z5301,Z1505,Z1505⟩,⟨Z2428,(R Z6390 u47 47),Z2428,Z2428⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7078 u46 46),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3527,(R Z7248 u94 94),(R u65 Z31 65)⟩,⟨Z966,Z4592,(R Z7790 u64 64),Z966⟩,⟨(R u4 Z1838 4),Z5580,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2663 u123 123),(R (R Z6690 u46 46) u47 47),(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u65 Z218 65),Z3741,(R Z7397 u64 64),(R u65 Z218 65)⟩,⟨Z1137,Z4714,Z1137,Z1137⟩,⟨(R u103 Z2013 103),Z5849,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2783 117),Z6885,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u78 Z478 78),Z4124,(R Z7486 u47 47),(R u78 Z478 78)⟩,⟨Z1290,Z5181,Z1290,Z1290⟩,⟨Z2228,Z6202,Z2228,Z2228⟩,⟨(R u121 Z2931 121),(R (R Z6991 u64 64) u92 92),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u15 Z719 15),Z4287,(R Z7659 u64 64),(R u15 Z719 15)⟩,⟨(R u96 (R u91 Z1586 91) 96),Z5339,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6457,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨(R Z3258 u123 123),(R Z7117 u64 64),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3582,(R Z7275 u47 47),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1012 68),Z4628,(R (R Z7827 u46 46) u47 47),(R u68 Z1012 68)⟩,⟨(R Z1893 u39 39),Z5692,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨Z2698,Z6736,Z2698,Z2698⟩⟩,⟨⟨Z281,Z3793,Z7426,Z281⟩,⟨Z1167,Z5067,Z1167,Z1167⟩,⟨Z2044,Z5974,Z2044,Z2044⟩,⟨(R u117 Z2834 117),Z6910,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z561 4),Z4168,(R Z7520 u92 92),(R u4 Z561 4)⟩,⟨(R Z1339 u94 94),Z5207,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u124 Z2285 124),(R Z6278 u46 46),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u57 (R u42 Z2956 42) 57),(R Z7015 u64 64),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨Z811,Z4312,(R (R (R Z7696 u64 64) u92 92) u94 94),Z811⟩,⟨(R u1 Z1663 1),Z5395,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2498,(R (R Z6524 u47 47) u92 92),Z2498,Z2498⟩,⟨(R u96 Z3310 96),(R Z7157 u64 64),(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3641,Z7298,(R u4 Z154 4)⟩,⟨(R u117 Z1069 117),Z4653,(R (R Z7851 u46 46) u64 64),(R u117 Z1069 117)⟩,⟨(R Z1948 u46 46),Z5796,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2732 53),(R Z6796 u94 94),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3833,(R Z7447 u94 94),(R u4 Z352 4)⟩,⟨(R Z1203 u32 32),Z5106,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2072,Z6034,Z2072,Z2072⟩,⟨(R Z2883 u64 64),(R Z6929 u47 47),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z618,Z4192,(R (R Z7565 u47 47) u64 64),Z618⟩,⟨(R (R Z1420 u32 32) u60 60),Z5277,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2334,Z6330,Z2334,Z2334⟩,⟨(R u124 (R (R Z3101 u92 92) u123 123) 124),Z7037,(R u124 (R (R Z3101 u92 92) u123 123) 124),(R u124 (R (R Z3101 u92 92) u123 123) 124)⟩⟩,⟨⟨Z879,Z4406,(R (R (R Z7727 u46 46) u47 47) u92 92),Z879⟩,⟨Z1750,Z5417,Z1750,Z1750⟩,⟨Z2560,Z6570,Z2560,Z2560⟩,⟨Z3375,Z7182,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3483,(R Z7227 u92 92),(R u1 Z16 1)⟩,⟨Z924,Z4494,(R (R (R Z7763 u46 46) u47 47) u94 94),Z924⟩,⟨(R u103 Z1808 103),Z5565,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2633,Z6646,Z2633,Z2633⟩⟩,⟨⟨Z175,Z3713,(R (R Z7361 u64 64) u94 94),Z175⟩,⟨Z1121,Z4690,Z1121,Z1121⟩,⟨Z1973,Z5830,Z1973,Z1973⟩,⟨(R u53 Z2755 53),(R Z6855 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3884,(R Z7473 u64 64),(R u65 Z421 65)⟩,⟨(R u57 Z1253 57),Z5165,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R u42 Z2161 42) u46 46),Z6146,(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,⟨Z2910,(R Z6972 u94 94),Z2910,Z2910⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4248,(R Z7632 u64 64),(R (R u78 Z701 78) u94 94)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5306,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u103 Z2435 103),Z6402,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3205,Z7083,Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z35,Z3536,(R Z7255 u94 94),Z35⟩,⟨(R u4 Z978 4),Z4604,(R Z7796 u64 64),(R u4 Z978 4)⟩,⟨(R u68 Z1854 68),Z5672,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2669,(R (R Z6700 u46 46) u64 64),Z2669,Z2669⟩⟩,⟨⟨(R Z249 u14 14),Z3760,Z7402,(R Z249 u14 14)⟩,⟨Z1151,Z4718,Z1151,Z1151⟩,⟨(R u103 Z2020 103),Z5858,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u117 Z2787 117),(R Z6897 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u15 Z506 15),Z4142,(R Z7500 u64 64),(R u15 Z506 15)⟩,⟨Z1299,Z5186,Z1299,Z1299⟩,⟨(R Z2238 u123 123),(R Z6218 u46 46),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u121 Z2940 121),(R (R Z6998 u47 47) u94 94),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),Z4292,(R Z7666 u64 64),(R (R u15 Z731 15) u47 47)⟩,⟨(R u91 Z1597 91),Z5357,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2484,(R Z6478 u46 46),Z2484,Z2484⟩,⟨(R u124 Z3295 124),(R (R Z7127 u64 64) u92 92),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3589,(R Z7282 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1027 53),Z4634,(R Z7833 u46 46),(R u53 Z1027 53)⟩,⟨(R u117 Z1907 117),Z5697,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u124 Z2706 124),(R Z6761 u47 47),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u103 Z317 103),Z3801,(R Z7431 u47 47),(R u103 Z317 103)⟩,⟨Z1175,Z5072,Z1175,Z1175⟩,⟨(R Z2052 u39 39),Z5994,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z6914 u47 47),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u68 Z574 68),Z4174,(R Z7525 u94 94),(R u68 Z574 68)⟩,⟨(R u91 Z1381 91),Z5228,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6290 u64 64),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u121 Z2977 121),(R Z7023 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4388,(R (R Z7704 u64 64) u92 92),(R u65 Z840 65)⟩,⟨(R u65 Z1694 65),Z5399,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2503,(R Z6534 u94 94),Z2503,Z2503⟩,⟨Z3327,(R (R Z7167 u46 46) u47 47),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3647,(R Z7303 u46 46),(R u68 Z159 68)⟩,⟨Z1082,Z4658,Z1082,Z1082⟩,⟨Z1954,Z5803,Z1954,Z1954⟩,⟨(R u117 Z2738 117),(R Z6803 u47 47),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3841,(R (R Z7452 u64 64) u94 94),(R u68 Z366 68)⟩,⟨(R u96 Z1210 96),Z5110,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2083,Z6054,Z2083,Z2083⟩,⟨Z2892,(R Z6936 u94 94),Z2892,Z2892⟩⟩,⟨⟨(R u78 Z633 78),Z4200,(R Z7577 u64 64),(R u78 Z633 78)⟩,⟨Z1469,Z5285,Z1469,Z1469⟩,⟨Z2345,Z6342,Z2345,Z2345⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7047,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z888,Z4414,(R (R Z7732 u64 64) u92 92),Z888⟩,⟨(R Z1763 u106 106),Z5527,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2582,(R Z6588 u46 46),Z2582,Z2582⟩,⟨Z3382,Z7190,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3493,Z7236,(R u65 Z22 65)⟩,⟨(R Z941 u27 27),Z4500,(R (R (R Z7767 u47 47) u64 64) u94 94),(R Z941 u27 27)⟩,⟨(R u4 Z1825 4),Z5570,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2639,(R Z6660 u46 46),Z2639,Z2639⟩⟩,⟨⟨(R u1 Z182 1),Z3722,(R Z7373 u46 46),(R u1 Z182 1)⟩,⟨(R Z1126 u94 94),Z4696,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u103 Z2004 103),Z5837,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u53 Z2759 53),(R Z6873 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3910,Z7477,(R u65 Z428 65)⟩,⟨(R u121 Z1271 121),Z5171,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2210 u47 47),(R Z6160 u47 47),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2918 57),(R Z6979 u47 47),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u15 Z706 15),Z4266,(R Z7641 u92 92),(R u15 Z706 15)⟩,⟨(R u15 Z1567 15),Z5328,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R Z2450 u79 79),Z6426,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R Z3209 u94 94),Z7089,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3546,(R Z7261 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z986 4),Z4614,(R Z7802 u64 64),(R u4 Z986 4)⟩,⟨(R u68 Z1862 68),Z5678,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2679,Z6717,Z2679,Z2679⟩⟩,⟨⟨Z257,Z3775,Z7414,Z257⟩,⟨Z1157,Z4730,Z1157,Z1157⟩,⟨(R u103 Z2024 103),Z5865,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2806,Z6901,Z2806,Z2806⟩⟩,⟨⟨(R Z541 u79 79),Z4156,(R Z7509 u47 47),(R Z541 u79 79)⟩,⟨Z1310,Z5194,Z1310,Z1310⟩,⟨Z2242,Z6226,Z2242,Z2242⟩,⟨(R u121 Z2944 121),(R Z7005 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4298,(R Z7675 u47 47),(R (R Z784 u14 14) u32 32)⟩,⟨(R u96 Z1652 96),Z5362,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2489,(R Z6489 u64 64),Z2489,Z2489⟩,⟨(R u124 Z3301 124),(R (R Z7134 u47 47) u94 94),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3595,(R Z7288 u46 46),(R u4 Z145 4)⟩,⟨(R u117 Z1053 117),Z4643,(R (R Z7839 u46 46) u64 64),(R u117 Z1053 117)⟩,⟨(R u117 Z1914 117),Z5703,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2715,Z6781,Z2715,Z2715⟩⟩,⟨⟨(R u4 Z335 4),Z3808,(R Z7435 u92 92),(R u4 Z335 4)⟩,⟨Z1179,Z5080,Z1179,Z1179⟩,⟨(R u103 Z2059 103),Z6010,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6920,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u68 Z590 68),Z4182,(R (R Z7530 u64 64) u94 94),(R u68 Z590 68)⟩,⟨(R (R (R u91 Z1391 91) u92 92) u123 123),Z5233,(R (R (R u91 Z1391 91) u92 92) u123 123),(R (R (R u91 Z1391 91) u92 92) u123 123)⟩,⟨(R Z2321 u47 47),Z6302,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u57 Z3011 57),(R Z7027 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z851 65),Z4395,(R Z7713 u92 92),(R u65 Z851 65)⟩,⟨Z1712,Z5404,Z1712,Z1712⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6554 u46 46) u94 94),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3351,(R Z7172 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3671,(R Z7319 u64 64),(R u68 Z163 68)⟩,⟨Z1090,Z4667,Z1090,Z1090⟩,⟨Z1961,Z5809,Z1961,Z1961⟩,⟨(R u117 Z2742 117),(R Z6819 u94 94),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3868,Z7456,(R u68 Z373 68)⟩,⟨(R u96 Z1217 96),Z5129,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u57 Z2097 57),Z6082,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2898,Z6940,Z2898,Z2898⟩⟩,⟨⟨(R Z651 u79 79),Z4228,(R (R Z7587 u64 64) u92 92),(R Z651 u79 79)⟩,⟨Z1473,Z5291,Z1473,Z1473⟩,⟨(R u78 Z2378 78),Z6354,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7053,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z897,Z4420,(R (R Z7740 u64 64) u94 94),Z897⟩,⟨Z1779,Z5551,Z1779,Z1779⟩,⟨Z2599,(R Z6597 u64 64),Z2599,Z2599⟩,⟨Z3417,Z7194,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3501,(R (R Z7244 u46 46) u92 92),(R u65 Z27 65)⟩,⟨(R u91 Z954 91),Z4510,(R Z7783 u46 46),(R u91 Z954 91)⟩,⟨(R u4 Z1833 4),Z5575,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2658,(R Z6672 u64 64),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z208 65),Z3735,(R (R Z7392 u46 46) u47 47),(R u65 Z208 65)⟩,⟨Z1131,Z4705,Z1131,Z1131⟩,⟨(R u103 Z2009 103),Z5843,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u53 Z2763 53),(R Z6879 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z440,Z3967,(R Z7482 u64 64),Z440⟩,⟨(R u121 Z1279 121),Z5176,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2219,Z6170,Z2219,Z2219⟩,⟨(R u57 Z2926 57),(R Z6986 u92 92),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u15 Z711 15),Z4282,(R (R Z7648 u46 46) u94 94),(R u15 Z711 15)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z5334,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R (R Z2476 u46 46) u47 47),Z6442,(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7107 u92 92),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3563,(R Z7268 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z999 68),Z4621,(R Z7813 u46 46),(R u68 Z999 68)⟩,⟨Z1871,Z5686,Z1871,Z1871⟩,⟨Z2693,(R Z6727 u46 46),Z2693,Z2693⟩⟩,⟨⟨(R u78 Z268 78),Z3782,(R Z7422 u64 64),(R u78 Z268 78)⟩,⟨Z1162,Z5059,Z1162,Z1162⟩,⟨(R u103 Z2028 103),Z5958,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u53 Z2817 53),(R Z6906 u92 92),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z554 4),Z4163,(R Z7513 u92 92),(R u4 Z554 4)⟩,⟨(R (R Z1335 u92 92) u94 94),Z5202,(R (R Z1335 u92 92) u94 94),(R (R Z1335 u92 92) u94 94)⟩,⟨(R Z2267 u60 60),(R Z6254 u94 94),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u57 (R u42 Z2952 42) 57),Z7009,(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u78 Z799 78),Z4308,(R Z7687 u64 64),(R u78 Z799 78)⟩,⟨(R u96 (R Z1656 u94 94) 96),Z5389,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨Z2494,(R Z6510 u92 92),Z2494,Z2494⟩,⟨(R u96 Z3306 96),(R Z7144 u64 64),(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3603,(R Z7292 u64 64),(R u4 Z149 4)⟩,⟨(R u117 Z1062 117),Z4647,(R (R Z7845 u46 46) u64 64),(R u117 Z1062 117)⟩,⟨Z1931,Z5791,Z1931,Z1931⟩,⟨(R u53 Z2725 53),(R Z6789 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3828,(R (R Z7441 u47 47) u92 92),(R u4 Z345 4)⟩,⟨Z1183,Z5084,Z1183,Z1183⟩,⟨(R u103 Z2066 103),Z6022,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2878,Z6924,Z2878,Z2878⟩⟩,⟨⟨(R u15 Z612 15),Z4186,(R Z7545 u64 64),(R u15 Z612 15)⟩,⟨(R (R (R Z1416 u27 27) u32 32) u60 60),Z5253,(R (R (R Z1416 u27 27) u32 32) u60 60),(R (R (R Z1416 u27 27) u32 32) u60 60)⟩,⟨Z2326,Z6314,Z2326,Z2326⟩,⟨(R u124 Z3092 124),(R (R Z7033 u46 46) u64 64),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z869,Z4401,(R (R Z7723 u46 46) u92 92),Z869⟩,⟨(R u42 Z1729 42),Z5410,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6564 u94 94),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3357,(R Z7178 u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3679,(R Z7340 u47 47),(R u68 Z167 68)⟩,⟨Z1100,Z4672,Z1100,Z1100⟩,⟨Z1965,Z5817,Z1965,Z1965⟩,⟨(R u117 Z2747 117),(R Z6828 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z387,Z3876,(R Z7460 u64 64),Z387⟩,⟨Z1224,Z5136,Z1224,Z1224⟩,⟨(R u121 Z2126 121),(R Z6100 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2902,Z6944,Z2902,Z2902⟩⟩,⟨⟨(R u78 Z683 78),Z4236,Z7607,(R u78 Z683 78)⟩,⟨(R Z1495 u94 94),Z5296,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u78 Z2389 78),Z6372,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3158,(R Z7071 u92 92),Z3158,Z3158⟩⟩,⟨⟨Z905,Z4484,(R (R Z7747 u64 64) u94 94),Z905⟩,⟨(R Z1790 u39 39),Z5555,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2607,(R Z6614 u46 46),Z2607,Z2607⟩,⟨Z3425,(R Z7199 u47 47),Z3425,Z3425⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38066 ok38066)
