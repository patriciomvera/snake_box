import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s15277 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 8855473103149164445786) (lf 90119) (lf 90119)) (lf 26941189316623) (lf 1827023) (lf 3178809)) (node (node (lf 25840603766799) (lf 1022405086678351898) (lf 25840603766799) (lf 25840603766799)) (lf 104465551376534) (lf 893003) (lf 3408255)) (node (node (lf 5972893719) (lf 15234465880) (lf 5972893719) (lf 5972893719)) (lf 15369609413) (lf 132507057660081) (lf 1116991671687872556)) (node (node (lf 11476983971) (lf 936849883737489464) (lf 11476983971) (lf 11476983971)) (lf 131405666967751) (lf 14093884496544902529086) (lf 8412634130898297126964))) (node (node (node (lf 1613957) (lf 9372063014101892137072) (lf 1613957) (lf 1613957)) (lf 105015105904783) (lf 14899871904) (lf 3178833)) (node (node (lf 1187857) (lf 124805307924512) (lf 1187857) (lf 1187857)) (lf 1126004372998013082) (lf 2056363) (lf 1116991672695062580)) (node (node (lf 12550660251) (lf 828739303424589836) (lf 12550660251) (lf 12550660251)) (lf 5973286981) (lf 679987) (lf 1026933971449659436)) (node (lf 10846892702916925472774) (lf 12396716465226405969936) (lf 3187075) (lf 9150611980239078457396))) (node (node (node (lf 1646727) (lf 1044959917515800588) (lf 1646727) (lf 1646727)) (lf 1080961229026295952) (lf 9003074085041039229092) (lf 3318163)) (node (node (lf 11879456909) (lf 124805710544934) (lf 11879456909) (lf 11879456909)) (lf 8523341883) (lf 16980484325) (lf 6641611579735509680158)) (node (node (lf 10335977612) (lf 1153035863346249742) (lf 10335977612) (lf 10335977612)) (lf 13758980291) (lf 2007269) (lf 1144052852273938476)) (node (lf 3288670245) (lf 1818822) (lf 3195149) (lf 8412643141396086767674))) (node (node (node (lf 10403029131) (lf 1022407285298987028) (lf 10403029131) (lf 10403029131)) (lf 1098979476296319140) (lf 66528037642343) (lf 3441009)) (node (node (lf 10268876947) (lf 124806918504504) (lf 10268876947) (lf 10268876947)) (lf 516145) (lf 16175194287) (lf 9298086841542593069086)) (node (node (lf 105014166282391) (lf 1153022671488221232) (lf 105014166282391) (lf 105014166282391)) (lf 130305886822541) (lf 1040507) (lf 9150611976940543574062)) (node (lf 3959791659) (lf 1126021967331803290) (lf 3408159) (lf 8412697194487219961932)))) (node (node (node (node (lf 286739) (lf 9150621013826612281444) (lf 286739) (lf 286739)) (lf 91277957943850287122169894) (lf 17114587295) (lf 3350935)) (node (node (lf 81605370723237347941498886) (lf 1022421579353014298) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 11511308765289616048152) (lf 109412288176133264657432618) (lf 3539327)) (node (node (lf 5972959257) (lf 127558583386204) (lf 5972959257) (lf 5972959257)) (lf 12027736546106405347334) (lf 9445818464107210014928) (lf 927843783054671916)) (node (node (lf 55528357404707) (lf 8191246185913173721150) (lf 55528357404707) (lf 55528357404707)) (lf 122609439662223) (lf 141304358887615) (lf 8043708256622689763380))) (node (node (node (lf 319495) (lf 1022399588180606988) (lf 319495) (lf 319495)) (lf 8781505959783715651726) (lf 827491) (lf 3342673)) (node (node (lf 5435957263) (lf 140754333990944) (lf 5435957263) (lf 5435957263)) (lf 483373) (lf 7584194661) (lf 1080966174210916410)) (node (node (lf 12550627467) (lf 1153043559793541132) (lf 12550627467) (lf 12550627467)) (lf 13490512069) (lf 1859763) (lf 1135026961187029036)) (node (lf 11745435815) (lf 16174948557) (lf 3449251) (lf 9150620987438333214772))) (node (node (node (lf 1384593) (lf 1022405085873045518) (lf 1384593) (lf 1384593)) (lf 12148170915) (lf 108203214782563847118798918) (lf 3424613)) (node (node (lf 14027202705) (lf 1022425978875985968) (lf 14027202705) (lf 14027202705)) (lf 34638576082975) (lf 7584211047) (lf 6862999530218191224862)) (node (node (lf 18144022454287) (lf 1153035863748902932) (lf 18144022454287) (lf 18144022454287)) (lf 14698537163) (lf 8523800679) (lf 9297969756748374245422)) (node (lf 11342766245) (lf 189121973256216) (lf 3162383) (lf 9150566947541339553850))) (node (node (node (lf 11476787339) (lf 1022425976996937748) (lf 11476787339) (lf 11476787339)) (lf 1098979476296204436) (lf 136904835916005) (lf 3375481)) (node (node (lf 12147957909) (lf 1022431477373730878) (lf 12147957909) (lf 12147957909)) (lf 466977) (lf 17114718415) (lf 9372080983420424912926)) (node (node (lf 122608365592719) (lf 1153029268558086192) (lf 122608365592719) (lf 122608365592719)) (lf 1062962225558880396) (lf 2089211) (lf 9150666020136072118318)) (node (lf 12550791339) (lf 1567320846287716428) (lf 3211553) (lf 9150621000632472748108)))) (node (node (node (node (lf 7158066364012550996100) (lf 9372063007504822370404) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 91277957943849737030778894) (lf 140202699612367) (lf 3227973)) (node (node (lf 113810124972175) (lf 1022407286104293408) (lf 113810124972175) (lf 113810124972175)) (lf 16711622825) (lf 1941707) (lf 139647037456428)) (node (node (lf 12416393367) (lf 720652912367501324) (lf 12416393367) (lf 12416393367)) (lf 15503843527) (lf 9445818464106941382832) (lf 1080966172666970156)) (node (node (lf 88255274414891845003001860) (lf 1153035867104346182) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 8781650092566125297806) (lf 1148555359906676926) (lf 9298086853637220974644))) (node (node (node (lf 1368199) (lf 1022408384273760268) (lf 1368199) (lf 1368199)) (lf 62125695688749) (lf 1859779) (lf 3277145)) (node (node (lf 3288604689) (lf 1022425978070679588) (lf 3288604689) (lf 3288604689)) (lf 8389091373) (lf 7315693645) (lf 1144039658604183652)) (node (node (lf 102815008776331) (lf 7010591488410552565774) (lf 102815008776331) (lf 102815008776331)) (lf 15638012101) (lf 8121131061) (lf 1117019159478976556)) (node (lf 127005338427555) (lf 6107586627) (lf 3383707) (lf 9298239976024551850036))) (node (node (node (lf 1646761) (lf 1022425976594284558) (lf 1646761) (lf 1646761)) (lf 12550824099) (lf 131407277777063) (lf 3424615)) (node (node (lf 1812127763) (lf 1044959919931719728) (lf 1812127763) (lf 1812127763)) (lf 12819325087) (lf 8523735143) (lf 9297969747952281223198)) (node (node (lf 34636831121423) (lf 1153022670414479392) (lf 34636831121423) (lf 34636831121423)) (lf 1679437) (lf 13872496543863466164280) (lf 8412553062806469427246)) (node (lf 11879653541) (lf 52233044189211) (lf 3326223) (lf 8855473085556978401338))) (node (node (node (lf 9887652990688889487364) (lf 1022401787874983958) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 12819308695) (lf 136905372803273) (lf 3473785)) (node (node (lf 1252017190694215686) (lf 140754334285892) (lf 1252017190694215686) (lf 1252017190694215686)) (lf 4765294659) (lf 62129454063665) (lf 1135002771930857516)) (node (node (lf 2214846481) (lf 140749300236336) (lf 2214846481) (lf 2214846481)) (lf 44535523139599) (lf 8389566557) (lf 9372080992216517935150)) (node (lf 3288703019) (lf 52232909873183) (lf 3162407) (lf 8486484171881704013902)))) (node (node (node (node (lf 565253) (lf 9298276032309361573990) (lf 565253) (lf 565253)) (lf 97318524477583) (lf 14966988961) (lf 3342663)) (node (node (lf 7600770206283894702214) (lf 1022421579755667488) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 94905178124557991190806554) (lf 1958091) (lf 1080962874132037639)) (node (node (lf 1269787) (lf 792710506405560332) (lf 1269787) (lf 1269787)) (lf 5436416071) (lf 1007735) (lf 1026932871938015276)) (node (node (lf 1026919682161262724) (lf 140752387293272) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 62127843434513) (lf 17249050873) (lf 9298140896832749518900))) (node (node (node (lf 335897) (lf 1022425976460066828) (lf 335897) (lf 335897)) (lf 132503030849681) (lf 107598678076773038304280644) (lf 3391835)) (node (node (lf 10805715087) (lf 1044959919126413348) (lf 10805715087) (lf 10805715087)) (lf 8389042221) (lf 7315497005) (lf 810734797835304990)) (node (node (lf 10403094669) (lf 7674701296663068655630) (lf 10403094669) (lf 10403094669)) (lf 6107537483) (lf 2040053) (lf 1135039055815114796)) (node (lf 1384489) (lf 1605780) (lf 3260681) (lf 9372080995515052818484))) (node (node (node (lf 1812045835) (lf 140752723230734) (lf 1812045835) (lf 1812045835)) (lf 31339638464533) (lf 1071983720075411622) (lf 3457387)) (node (node (lf 801725406134829203) (lf 140749300523056) (lf 801725406134829203) (lf 801725406134829203)) (lf 12819226783) (lf 7449731119) (lf 9371783745845017919518)) (node (node (lf 86441664369572614550798358) (lf 1153018272636338212) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 51132727140365) (lf 1153058410180968632) (lf 9371783754641110941742)) (node (lf 15637815465) (lf 104576584825607806998102042) (lf 3326229) (lf 9150666026733141884986))) (node (node (node (lf 13758472331) (lf 1022431474689376278) (lf 13758472331) (lf 13758472331)) (lf 12819161239) (lf 8855486620552901755048) (lf 3391869)) (node (node (lf 1253401) (lf 124808529117264) (lf 1253401) (lf 1253401)) (lf 1613893) (lf 13577312605488510795824) (lf 927840484519739436)) (node (node (lf 1319065) (lf 1153025970560024632) (lf 1319065) (lf 1319065)) (lf 100949364644899552838074382) (lf 140754468946164) (lf 8855274923874838855732)) (node (lf 3288702989) (lf 1827035) (lf 3359023) (lf 9150666037728258162766))))) (node (node (node (node (node (lf 548871) (lf 9150666044325327929434) (lf 548871) (lf 548871)) (lf 34637904994319) (lf 2089183) (lf 3277113)) (node (node (lf 43433863667727) (lf 1022407285701640218) (lf 43433863667727) (lf 43433863667727)) (lf 1515577) (lf 892971) (lf 3441023)) (node (node (lf 3825410069) (lf 127558583386200) (lf 3825410069) (lf 3825410069)) (lf 8412634141899923931268) (lf 141303419314385) (lf 1135006070465789996)) (node (node (lf 12013854883) (lf 1153035866164822072) (lf 12013854883) (lf 12013854883)) (lf 114912858267791) (lf 14093884496544902398014) (lf 9150503893848021368884))) (node (node (node (lf 1105927) (lf 9372081032898448162936) (lf 1105927) (lf 1105927)) (lf 105015105872015) (lf 17181687968) (lf 3211601)) (node (node (lf 1140973581) (lf 1022439171941974048) (lf 1140973581) (lf 1140973581)) (lf 1126002723126591642) (lf 1663147) (lf 1144013270325116980)) (node (node (lf 14698143899) (lf 1153022669072302092) (lf 14698143899) (lf 14698143899)) (lf 5973352521) (lf 2056437) (lf 1117005965339246636)) (node (lf 88859811084653856798556166) (lf 14027448525) (lf 3195139) (lf 9298185932829023305780))) (node (node (node (lf 1187973) (lf 140754333827084) (lf 1187973) (lf 1187973)) (lf 131953274978448) (lf 9003074083391570215076) (lf 3514795)) (node (node (lf 14026940557) (lf 1044959919260631078) (lf 14026940557) (lf 14026940557)) (lf 4228243487) (lf 15906676941) (lf 6862972508620426952734)) (node (node (lf 10738630796) (lf 140747018534926) (lf 10738630796) (lf 10738630796)) (lf 14698520779) (lf 2007221) (lf 8412526041208705155118)) (node (lf 7046766629) (lf 1818774) (lf 3244301) (lf 8855364999165921312826))) (node (node (node (lf 11476770955) (lf 1022408384810631188) (lf 11476770955) (lf 11476770955)) (lf 1098979476296319124) (lf 66528037642341) (lf 3457393)) (node (node (lf 1220755) (lf 124806918537272) (lf 1220755) (lf 1220755)) (lf 516129) (lf 17114718439) (lf 9298140884738121613342)) (node (node (lf 122606352326799) (lf 1153025970023153712) (lf 122606352326799) (lf 122606352326799)) (lf 1062963875027697860) (lf 1007707) (lf 9371972905825460846638)) (node (lf 3154468899) (lf 68725718605901) (lf 3490079) (lf 8486529206778466173004)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9371981942711529554020) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 91277957880799342247591950) (lf 14967070927) (lf 3522881)) (node (node (lf 81605370723245044590043142) (lf 1022425977399590938) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (lf 12416622761) (lf 1958125) (lf 98959536521221)) (node (node (lf 5973155865) (lf 140753059471464) (lf 5973155865) (lf 5973155865)) (lf 15503794375) (lf 9445818464107210014896) (lf 981886979388424236)) (node (node (lf 55528357437477) (lf 140750239760446) (lf 55528357437477) (lf 55528357437477)) (lf 131406606491791) (lf 1153061709118554334) (lf 8412643138097551884340))) (node (node (node (lf 581639) (lf 1022401787203895308) (lf 581639) (lf 581639)) (lf 8781505959233624260750) (lf 843875) (lf 3178841)) (node (node (lf 2214731789) (lf 1022408385884373028) (lf 2214731789) (lf 2214731789)) (lf 1024059) (lf 8389533805) (lf 1144026464464650316)) (node (node (lf 14698111115) (lf 1153049057351761932) (lf 14698111115) (lf 14698111115)) (lf 14027399367) (lf 137455329886386) (lf 1135032458745249836)) (node (lf 127005338443943) (lf 16174948553) (lf 3482023) (lf 9298194940028278063156))) (node (node (node (lf 1646737) (lf 1022407284896333838) (lf 1646737) (lf 1646737)) (lf 12148170899) (lf 108203214782563847118798886) (lf 3457381)) (node (node (lf 1204243) (lf 1022431476434206768) (lf 1204243) (lf 1204243)) (lf 69823216705583) (lf 8523751535) (lf 8412526032412612132894)) (node (node (lf 18144022421519) (lf 1153018271696814102) (lf 18144022421519) (lf 18144022421519)) (lf 13893197963) (lf 2039929) (lf 9371756733043346669614)) (node (lf 11879653543) (lf 1549304248486395928) (lf 3211535) (lf 9298140900131284402234))) (node (node (node (lf 13624270987) (lf 1022431474555158548) (lf 13624270987) (lf 13624270987)) (lf 12819308723) (lf 136905372803303) (lf 3408249)) (node (node (lf 1482901) (lf 124807321157694) (lf 1482901) (lf 1482901)) (lf 401441) (lf 17114718383) (lf 810743593928343596)) (node (node (lf 8191210140627843072142) (lf 1153030368069730352) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1062963875027648652) (lf 2056411) (lf 9298239972726016966702)) (node (lf 11745452171) (lf 191323345494092) (lf 3244321) (lf 9371981929517390020684)))) (node (node (node (node (lf 106501) (lf 9372081021903331885156) (lf 106501) (lf 106501)) (lf 105015240155307) (lf 17114587343) (lf 3260741)) (node (node (lf 113811198697611) (lf 1022408385615937568) (lf 113811198697611) (lf 113811198697611)) (lf 16711622809) (lf 1941675) (lf 1144009971790233646)) (node (node (lf 10805780629) (lf 1153011673955860492) (lf 10805780629) (lf 10805780629)) (lf 8486430125394151096454) (lf 9445818463007429755056) (lf 1116994970222805036)) (node (node (lf 810740302977712260) (lf 140750776631366) (lf 810740302977712260) (lf 810740302977712260)) (lf 8781650092016033906830) (lf 17249067261) (lf 8412697181293080428596))) (node (node (node (lf 1630343) (lf 1022413881831981068) (lf 1630343) (lf 1630343)) (lf 7583703087) (lf 1859747) (lf 3293529)) (node (node (lf 5436088337) (lf 1022431475628900388) (lf 5436088337) (lf 5436088337)) (lf 434221) (lf 7315693613) (lf 1144052852743716988)) (node (node (lf 120409073901723) (lf 1153022669206519822) (lf 120409073901723) (lf 120409073901723)) (lf 15638077641) (lf 8389566565) (lf 1135033558256893996)) (node (lf 15503515811) (lf 6107586579) (lf 3178761) (lf 9372026952319524274228))) (node (node (node (lf 7379454317793767374980) (lf 1022431474152505358) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 12550824083) (lf 131407143297191) (lf 3457383)) (node (node (lf 10134659219) (lf 1044931878828441648) (lf 10134659219) (lf 10134659219)) (lf 17114325179) (lf 7449927727) (lf 8486340030305348829214)) (node (node (lf 17044242358287) (lf 7674728328156437577760) (lf 17044242358287) (lf 17044242358287)) (lf 51132458688525) (lf 13872496543863466033208) (lf 8855274920576303972398)) (node (lf 12416524453) (lf 104576584825608357357961290) (lf 3195157) (lf 9150620990736868098106))) (node (node (node (lf 9887797105876965343236) (lf 1022405086409916438) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 12416508055) (lf 136905372803241) (lf 3187075)) (node (node (lf 1253527) (lf 124807858028614) (lf 1253527) (lf 1253527)) (lf 13356277955) (lf 13577312605488510992464) (lf 1144009971319816236)) (node (node (lf 1297054836638023696) (lf 140749300269104) (lf 1297054836638023696) (lf 1297054836638023696)) (lf 44535523106831) (lf 8389501021) (lf 7600896326860307644468)) (node (lf 3020251149) (lf 69825364451359) (lf 3227943) (lf 9298140911126400680014)))) (node (node (node (node (lf 1155205) (lf 9372063008604333998182) (lf 1155205) (lf 1155205)) (lf 105015240155279) (lf 17248805025) (lf 3408207)) (node (node (lf 7600842263877932630150) (lf 1022425977802244128) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 105015911211163) (lf 1958059) (lf 1116991671687872517)) (node (node (lf 50031738740763) (lf 1153018271025725452) (lf 50031738740763) (lf 50031738740763)) (lf 5973286983) (lf 974947) (lf 1117004865827602476)) (node (node (lf 1026919682362613892) (lf 140752387293276) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 12396576851988690042896) (lf 17249050865) (lf 9371927873127721943092))) (node (node (node (lf 79791760605869320014184452) (lf 1022431474018287628) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 97318457376912) (lf 107598678076773038304280612) (lf 3195229)) (node (node (lf 11879456911) (lf 1022413883576811558) (lf 11879456911) (lf 11879456911)) (lf 1564735) (lf 16175177957) (lf 837756396002181150)) (node (node (lf 10805747853) (lf 855762000432054286) (lf 10805747853) (lf 10805747853)) (lf 6107553867) (lf 16980549861) (lf 1144046255204073516)) (node (lf 2751782949) (lf 1998996) (lf 3293449) (lf 8412634134196832010298))) (node (node (node (lf 5033271307) (lf 140754333843470) (lf 5033271307) (lf 5033271307)) (lf 3557072917) (lf 1908841) (lf 3285391)) (node (node (lf 1220629) (lf 140754334122032) (lf 1220629) (lf 1220629)) (lf 17114325167) (lf 16175194343) (lf 8412634118803669221406)) (node (node (lf 86441664369572614550798350) (lf 1153043561404153892) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 51132458639373) (lf 140754200461496) (lf 8855419035764380090414)) (node (lf 15637881001) (lf 137453853434058) (lf 3162391) (lf 9298239979323086733370))) (node (node (node (lf 13758505101) (lf 124804636803094) (lf 13758505101) (lf 13758505101)) (lf 104465954128038) (lf 9150634525732254580904) (lf 3416479)) (node (node (lf 1677910037) (lf 1044959922079203408) (lf 1677910037) (lf 1677910037)) (lf 11953832472922519257092) (lf 141303419363561) (lf 981883680853491756)) (node (node (lf 1319057) (lf 7674728341350577111096) (lf 1319057) (lf 1319057)) (lf 114912858300615) (lf 139105000128748) (lf 9150422829054728552500)) (node (lf 7315267629) (lf 14967070927) (lf 3408175) (lf 9298276019115222040654))))) (node (node (node (node (node (lf 155659) (lf 9372081016405773746266) (lf 155659) (lf 155659)) (lf 34637770711055) (lf 1826975) (lf 3309881)) (node (node (lf 81604190059559036492267526) (lf 1022413882771505178) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 8120639541) (lf 909355) (lf 3473791)) (node (node (lf 5972893717) (lf 17181728856) (lf 5972893717) (lf 5972893717)) (lf 1630279) (lf 141303419314353) (lf 1144013269854748716)) (node (node (lf 8338730055520019054755) (lf 140749837140024) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 122609573945487) (lf 14093884496544365527102) (lf 9298077846437966217268))) (node (node (node (lf 122887) (lf 1022395190134030348) (lf 122887) (lf 122887)) (lf 8781505959783715651750) (lf 17181573280) (lf 3244369)) (node (node (lf 2214731791) (lf 1044959918857977888) (lf 2214731791) (lf 2214731791)) (lf 9224227823600260169882) (lf 9224444023323630321834) (lf 1144013270459334708)) (node (node (lf 12550627475) (lf 1153035863212032012) (lf 12550627475) (lf 12550627475)) (lf 7047094345) (lf 2007267) (lf 1135020364117164076)) (node (lf 10847144904496058220550) (lf 132505178595533) (lf 3285391) (lf 9371972909123995729972))) (node (node (node (lf 1384581) (lf 1022399588314824718) (lf 1384581) (lf 1384581)) (lf 1482931) (lf 1892455) (lf 3375461)) (node (node (lf 11879587985) (lf 1022418282294476848) (lf 11879587985) (lf 11879587985)) (lf 8523341871) (lf 16980484301) (lf 8855220868584682405918)) (node (node (lf 1302559) (lf 1153043559927758862) (lf 1302559) (lf 1302559)) (lf 13758980235) (lf 8523817079) (lf 8855247898978539700270)) (node (lf 7046832169) (lf 1622166) (lf 3260685) (lf 9150512904345811009594))) (node (node (node (lf 13624254603) (lf 1022418280415428628) (lf 13624254603) (lf 13624254603)) (lf 9002839869819446395028) (lf 66528037642281) (lf 3482023)) (node (node (lf 12147925139) (lf 1044959920468590648) (lf 12147925139) (lf 12147925139)) (lf 4228325425) (lf 16040911055) (lf 8855464062964560855070)) (node (node (lf 122606218076303) (lf 7674728336952530599984) (lf 122606218076303) (lf 122606218076303)) (lf 936861435992506508) (lf 1007675) (lf 8855473078959908634670)) (node (lf 3959808043) (lf 191321265094732) (lf 3522847) (lf 8855464088253328293964)))) (node (node (node (node (lf 1335435) (lf 9150666049822886068324) (lf 1335435) (lf 1335435)) (lf 91277957943850287122169870) (lf 17114587355) (lf 3547567)) (node (node (lf 81605370723245044522893318) (lf 1022431474957811738) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 12416622745) (lf 1941731) (lf 98959536521223)) (node (node (lf 10268893333) (lf 7231844329804901122060) (lf 10268893333) (lf 10268893333)) (lf 13893165251) (lf 8892402629997261095088) (lf 1026922976333217836)) (node (node (lf 55528894341157) (lf 1153049060707205182) (lf 55528894341157) (lf 55528894341157)) (lf 8191291231262545068174) (lf 1153061709118554302) (lf 8855364995867386429492))) (node (node (node (lf 1171591) (lf 1022405085738827788) (lf 1171591) (lf 1171591)) (lf 1450033) (lf 1876195) (lf 3211609)) (node (node (lf 3288473613) (lf 1022413883442593828) (lf 3288473613) (lf 3288473613)) (lf 3959857197) (lf 7584194605) (lf 1035941173053407310)) (node (node (lf 14698373275) (lf 1153002877996924942) (lf 14698373275) (lf 14698373275)) (lf 15638012103) (lf 8389599349) (lf 1144039658134208556)) (node (lf 15503532199) (lf 16174948497) (lf 3514795) (lf 9371981916323250487348))) (node (node (node (lf 1384601) (lf 1022418280012775438) (lf 1384601) (lf 1384601)) (lf 1532083) (lf 108202919607636519910162470) (lf 3359079)) (node (node (lf 1543675923) (lf 124806381633584) (lf 1543675923) (lf 1543675923)) (lf 69823216607263) (lf 7584211023) (lf 8855247890182446678046)) (node (node (lf 34636831121431) (lf 1153018271965249562) (lf 34636831121431) (lf 34636831121431)) (lf 14698504387) (lf 66527500640313) (lf 7600896323561772761134)) (node (lf 12416524455) (lf 1549304248486395928) (lf 3244303) (lf 8486529196882861523002))) (node (node (node (lf 7453250302387237781643) (lf 124804502618132) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12416606359) (lf 132506789404841) (lf 3424633)) (node (node (lf 1237015) (lf 124807321190462) (lf 1237015) (lf 1237015)) (lf 3825606689) (lf 16040714415) (lf 837765192095219756)) (node (node (lf 1318945) (lf 936845485690978352) (lf 1318945) (lf 1318945)) (lf 1695823) (lf 2056379) (lf 9372026949020989390894)) (node (lf 12550758563) (lf 1826911) (lf 3277089) (lf 9150666036628746534988)))) (node (node (node (node (lf 172037) (lf 9150666050922397696102) (lf 172037) (lf 172037)) (lf 97318524510351) (lf 17114587295) (lf 3342661)) (node (node (lf 113811198828687) (lf 1022413883174158368) (lf 113811198828687) (lf 113811198828687)) (lf 1116994424494424216) (lf 1958115) (lf 1144009971924451374)) (node (node (lf 12416393365) (lf 7231916387398939181068) (lf 12416393365) (lf 12416393365)) (lf 1646665) (lf 974965) (lf 1135009369000722476)) (node (node (lf 1026913085091496068) (lf 140751447720016) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 1712209) (lf 17249067257) (lf 8855419039062914973748))) (node (node (node (lf 204817) (lf 1022418279878557708) (lf 204817) (lf 204817)) (lf 7583703085) (lf 1876069) (lf 3342681)) (node (node (lf 5436219409) (lf 124805576327204) (lf 5436219409) (lf 5436219409)) (lf 1024053) (lf 8389501005) (lf 1144052852877934716)) (node (node (lf 10805797013) (lf 7231979438893234110478) (lf 10805797013) (lf 10805797013)) (lf 1663051) (lf 7852564533) (lf 1144040757645852716)) (node (lf 15503581351) (lf 16443285653) (lf 3211529) (lf 9298276004821570879540))) (node (node (node (lf 1138699) (lf 124804099932174) (lf 1138699) (lf 1138699)) (lf 1482805) (lf 1071984270166999238) (lf 3359083)) (node (node (lf 10403094675) (lf 140749300326448) (lf 10403094675) (lf 10403094675)) (lf 105015911243935) (lf 8523735119) (lf 8855274911780210950174)) (node (node (lf 52228882915343) (lf 882793494069411872) (lf 52228882915343) (lf 52228882915343)) (lf 51132727140421) (lf 141303956185273) (lf 9150422825756193669166)) (node (lf 15637749925) (lf 104576584825608357357961242) (lf 3227925) (lf 9298194943326812946490))) (node (node (node (lf 9887797121270128132100) (lf 1022408384944848918) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 12819259543) (lf 9150666052579048063176) (lf 3219847)) (node (node (lf 1237139) (lf 1044959921408114758) (lf 1237139) (lf 1237139)) (lf 13624729795) (lf 13577312605488510992432) (lf 837768490630152236)) (node (node (lf 1319071) (lf 1153043562209460272) (lf 1319071) (lf 1319071)) (lf 100949364644900102929465414) (lf 14020088513050675347548) (lf 8043618184630142189620)) (node (lf 3288703013) (lf 69825364353055) (lf 3309863) (lf 9298185947122674466894)))) (node (node (node (node (lf 1220741) (lf 9372081023002843512934) (lf 1220741) (lf 1220741)) (lf 131404458762415) (lf 17248690337) (lf 3457359)) (node (node (lf 7600842271574581174406) (lf 1022431475360464928) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 1126004372998078634) (lf 1859787) (lf 1116991672560844852)) (node (node (lf 10404369013426501148690) (lf 7231952416195958210572) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 7047028807) (lf 974931) (lf 1135019264605519916)) (node (node (lf 1368103) (lf 140753058463836) (lf 1368103) (lf 1368103)) (lf 101553901283135817486237712) (lf 17249018097) (lf 8486529193584326639668))) (node (node (node (lf 1187975) (lf 124803965714444) (lf 1187975) (lf 1187975)) (lf 131953275027624) (lf 107598678076771388835266596) (lf 3244381)) (node (node (lf 14026940559) (lf 1022418281623388198) (lf 14026940559) (lf 14026940559)) (lf 4228341807) (lf 16980517101) (lf 1116979577059901470)) (node (node (lf 10738679956) (lf 8191210130727875624974) (lf 10738679956) (lf 10738679956)) (lf 6107521091) (lf 2072821) (lf 1135043453861691436)) (node (lf 3825541159) (lf 16376168596) (lf 3326217) (lf 9150503897146556252218))) (node (node (node (lf 1812062219) (lf 1022399588717477908) (lf 1812062219) (lf 1812062219)) (lf 101716973625493) (lf 62129454243941) (lf 3375473)) (node (node (lf 1243006692703223812) (lf 1022425979412856888) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 17114325151) (lf 17114734831) (lf 8043708244528061857822)) (node (node (lf 88521357615255) (lf 1153018272770555942) (lf 88521357615255) (lf 88521357615255)) (lf 112713566560397) (lf 136905574121656) (lf 8486529190285791756334)) (node (lf 1400875) (lf 137453853434010) (lf 3227927) (lf 9372026955618059157562))) (node (node (node (lf 918813498284261508) (lf 124804636835862) (lf 918813498284261508) (lf 918813498284261508)) (lf 104465954128022) (lf 9150666052579047833768) (lf 3359103)) (node (node (lf 2214797335) (lf 140752723771472) (lf 2214797335) (lf 2214797335)) (lf 13758931139) (lf 132507191877809) (lf 1026919677798285356)) (node (node (lf 2617548835) (lf 882806688208945208) (lf 2617548835) (lf 2617548835)) (lf 114912858300559) (lf 2089087) (lf 9297996781644673400884)) (node (lf 3020201997) (lf 17114587355) (lf 3440943) (lf 9372081009808703979598))))) (node (node (node (node (node (lf 548875) (lf 8855473108646722584676) (lf 548875) (lf 548875)) (lf 91276186993368266130636814) (lf 17114587343) (lf 3391803)) (node (node (lf 81605370651179753903570950) (lf 1022418280818081818) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 8120639513) (lf 614443) (lf 3506559)) (node (node (lf 3825475609) (lf 17181925464) (lf 3825475609) (lf 3825475609)) (lf 12027736542807803314182) (lf 132506789224625) (lf 918836583665713196)) (node (node (lf 1351717) (lf 1153043562746331192) (lf 1351717) (lf 1351717)) (lf 122609439694991) (lf 115457101795695841518534718) (lf 9371864822732938641460))) (node (node (node (lf 188423) (lf 1022398488668962828) (lf 188423) (lf 188423)) (lf 8781442908838841073806) (lf 1859683) (lf 3260753)) (node (node (lf 3288473615) (lf 140752723378208) (lf 3288473615) (lf 3288473615)) (lf 483381) (lf 1941613) (lf 1080966174076698682)) (node (node (lf 14698111123) (lf 140746884317196) (lf 14698111123) (lf 14698111123)) (lf 7047159881) (lf 2007219) (lf 1035947767908483116)) (node (lf 10847144907794660253702) (lf 16174948559) (lf 3416479) (lf 8855473082258443518004))) (node (node (node (lf 1253521) (lf 1022401787338113038) (lf 1253521) (lf 1253521)) (lf 12550840499) (lf 57731273252903) (lf 3391845)) (node (node (lf 14027071633) (lf 1022424879364341808) (lf 14027071633) (lf 14027071633)) (lf 8523341855) (lf 1957999) (lf 9371729702649489375262)) (node (node (lf 18144022454295) (lf 1153018271562596372) (lf 18144022454295) (lf 18144022454295)) (lf 13893198019) (lf 8121147495) (lf 9150395804158429397038)) (node (lf 7046897705) (lf 14899789974) (lf 3326221) (lf 9298086856935755857978))) (node (node (node (lf 10403045515) (lf 1022421578950361108) (lf 10403045515) (lf 10403045515)) (lf 1098977826827436180) (lf 132506789404901) (lf 3252619)) (node (node (lf 1253525) (lf 140752723574840) (lf 1253525) (lf 1253525)) (lf 466993) (lf 16040911023) (lf 9150666011339979096094)) (node (node (lf 122606218043535) (lf 882802290162434096) (lf 122606218043535) (lf 122606218043535)) (lf 1062963875027697804) (lf 2072827) (lf 9150620984139798331438)) (node (lf 3154468875) (lf 191323345494106) (lf 3178785) (lf 8855473095452583051340)))) (node (node (node (node (lf 1597579) (lf 9372026978707803340900) (lf 1597579) (lf 1597579)) (lf 91277957943850287122137102) (lf 14967070879) (lf 3195205)) (node (node (lf 96216999387275) (lf 1044959918455324698) (lf 96216999387275) (lf 96216999387275)) (lf 16711622837) (lf 2056429) (lf 139646903238700)) (node (node (lf 10805780631) (lf 7674566187574735667212) (lf 10805780631) (lf 10805780631)) (lf 15503777987) (lf 9445818464107209818288) (lf 1035930175722176556)) (node (node (lf 88253503491431971867082756) (lf 1153043563551637572) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 8781587041621250719886) (lf 1153061709118423230) (lf 9150512901047276126260))) (node (node (node (lf 1237127) (lf 1022407284762116108) (lf 1237127) (lf 1237127)) (lf 3288719405) (lf 1892579) (lf 3227993)) (node (node (lf 5435957261) (lf 1022418281489170468) (lf 5435957261) (lf 5435957261)) (lf 8389091381) (lf 8389501029) (lf 1144034161046044762)) (node (node (lf 102815008776339) (lf 1153018271159943182) (lf 102815008776339) (lf 102815008776339)) (lf 14027399365) (lf 8121131109) (lf 1080990361923141676)) (node (lf 11745419427) (lf 8855378520966094717072) (lf 3547567) (lf 9150666023434607001652))) (node (node (node (lf 1646745) (lf 1022421578547707918) (lf 1646745) (lf 1646745)) (lf 1466515) (lf 108203214782563297027211302) (lf 3408231)) (node (node (lf 1812111379) (lf 124806381666352) (lf 1812111379) (lf 1812111379)) (lf 12819325103) (lf 7584210991) (lf 9150395795362336374814)) (node (node (lf 52229017165847) (lf 1153018272367902752) (lf 52229017165847) (lf 52229017165847)) (lf 14698504331) (lf 13872496543863466164312) (lf 8043618181331607306286)) (node (lf 15637749927) (lf 1549304248486395928) (lf 3293455) (lf 9150611983537613340730))) (node (node (node (lf 1155085) (lf 1044959918052671508) (lf 1155085) (lf 1155085)) (lf 12819308711) (lf 136905372803301) (lf 3449251)) (node (node (lf 10256524826167014998022) (lf 1044959920871243838) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1441185969377509408) (lf 1974385) (lf 1116988373152940076)) (node (node (lf 2214846489) (lf 1153035865627951152) (lf 2214846489) (lf 2214846489)) (lf 44535523139655) (lf 2072701) (lf 9298276001523035996206)) (node (lf 12550758539) (lf 69825364451407) (lf 3260709) (lf 8412697195586731589710)))) (node (node (node (node (lf 303109) (lf 9372026979807314968678) (lf 303109) (lf 303109)) (lf 105015240155303) (lf 17248805073) (lf 3162439)) (node (node (lf 6420178585566483398790) (lf 1022418281220735008) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1531963) (lf 2056431) (lf 1080962874132037637)) (node (node (lf 12416458905) (lf 7674638245168773726220) (lf 12416458905) (lf 12416458905)) (lf 4899528773) (lf 958547) (lf 1144016568389681196)) (node (node (lf 8412526037914533249156) (lf 17180622936) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 62127843434573) (lf 17249067249) (lf 9150566944242804670516))) (node (node (node (lf 598033) (lf 1022421578413490188) (lf 598033) (lf 598033)) (lf 132503030849705) (lf 57731139018789) (lf 3359067)) (node (node (lf 9731956877) (lf 124805576359972) (lf 9731956877) (lf 9731956877)) (lf 1024045) (lf 8389500973) (lf 783713199668428830)) (node (node (lf 10805797005) (lf 7305766415188206534670) (lf 10805797005) (lf 10805797005)) (lf 5302231115) (lf 16712114405) (lf 1117024657037197356)) (node (lf 8486285992611741450374) (lf 1999044) (lf 3227913) (lf 9372062981116543303732))) (node (node (node (lf 1006739467) (lf 1044959917650018318) (lf 1006739467) (lf 1006739467)) (lf 3825639445) (lf 1071984270166999206) (lf 3391851)) (node (node (lf 10403111059) (lf 140752723509296) (lf 10403111059) (lf 10403111059)) (lf 140200551866527) (lf 8523735087) (lf 9297996769550045495326)) (node (node (lf 52231030431771) (lf 936836689597956128) (lf 52231030431771) (lf 52231030431771)) (lf 44535388872717) (lf 140754200461544) (lf 9297996778346138517550)) (node (lf 12416589993) (lf 104576584825608357357895706) (lf 3277077) (lf 9371981919621785370682))) (node (node (node (lf 9887797121270329483268) (lf 1022425977131155478) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12013854871) (lf 9150666052579048063144) (lf 3375485)) (node (node (lf 1302679) (lf 140754334302278) (lf 1302679) (lf 1302679)) (lf 1017924579749298371) (lf 111225344864161882050265136) (lf 918833285130780716)) (node (node (lf 10805829785) (lf 1153049059767681072) (lf 10805829785) (lf 10805829785)) (lf 100949364644900102929465358) (lf 1153060609606975724) (lf 8412553066105004310580)) (node (lf 26941055082509) (lf 1576329145188302878) (lf 3326247) (lf 9298194954321929224270)))) (node (node (node (node (lf 1351813) (lf 9298276037806919712880) (lf 1351813) (lf 1351813)) (lf 131403519221903) (lf 17181688016) (lf 3490127)) (node (node (lf 7600842271574514024582) (lf 124805307891744) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 1126004372998078618) (lf 1859755) (lf 1116991671687872519)) (node (node (lf 10404369013426501148682) (lf 7674674273965792755724) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 5436416069) (lf 811091) (lf 1144026463994478636)) (node (lf 56628003282983) (lf 12396716465226540187664) (lf 1157564759124410608) (lf 8855464075059188760628))) (node (node (node (lf 1384583) (lf 1022439170599796748) (lf 1384583) (lf 1384583)) (lf 131953275027600) (lf 130307766132933) (lf 3162463)) (node (node (lf 10805715085) (lf 1022431475763118118) (lf 10805715085) (lf 10805715085)) (lf 4228341791) (lf 16175177933) (lf 1134993975837818910)) (node (node (lf 10738679948) (lf 8560145012202737745934) (lf 10738679948) (lf 10738679948)) (lf 13893214411) (lf 16980549813) (lf 1144050653250650156)) (node (lf 7046766631) (lf 14966907031) (lf 3178765) (lf 8043708259921224646714))) (node (node (node (lf 9597722763) (lf 1022401787740766228) (lf 9597722763) (lf 9597722763)) (lf 828761849185206420) (lf 66527500755045) (lf 3408241)) (node (node (lf 1243022086067363844) (lf 1022431476971077688) (lf 1243022086067363844) (lf 1243022086067363844)) (lf 1144019321196232862) (lf 16175194319) (lf 8486430102297896402974)) (node (node (lf 88521357615247) (lf 1153035864956862502) (lf 88521357615247) (lf 88521357615247)) (lf 114912724033677) (lf 1024123) (lf 8855464071760653877294)) (node (lf 3154485291) (lf 137453651968154) (lf 3162395) (lf 9372080998813587701818))) (node (node (node (lf 1171471) (lf 1044959918186889238) (lf 1171471) (lf 1171471)) (lf 101167016493206) (lf 9150666052578913616040) (lf 3383707)) (node (node (lf 3825410071) (lf 140754334384208) (lf 3825410071) (lf 3825410071)) (lf 13758963909) (lf 141303419347177) (lf 1080962874132037676)) (node (node (lf 11208532131) (lf 1153030368606601272) (lf 11208532131) (lf 11208532131)) (lf 122609573945543) (lf 14093884496544902529118) (lf 9371783757939645825076)) (node (lf 1433647) (lf 14967070879) (lf 3457327) (lf 8855464095949909688410))))))
set_option maxRecDepth 524288 in
private def p15277 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x19fc32e441586721584207c6810b4e18e433e85b10cee0f8c2ba851707a50e660da874682d7132c0ce842b0a920e6415d838d0d0616a4328844b02d6117421687a0871b132c105c5610b0105ae1cc816b0d9e152421584cb033a112c227845b08ba0c143d08415001a1c0425682bb099615840ce838d0b0219f434285b10b5619742ff820b0e8e088c2074415892224d2207c56d094a0e3c2538701072a08d427c4399849a05ac36785490ada067414e838d899615840ee81e90e021d1c11882cd126216020b5c16b030309342b682d103d218020b5c6a1088a05ac168824d0ada06dc0c0860082d70734168816a841700340ce870103be08c427c820b072a01fc1c7437187da0fbc3cb813307c10036006836f8f6a09de15b870082d7093407b827c801b1c04006837102d61edc2a481ad0f5105ae1b88519001a07240e786030f4212cc21484c7033a13a426e84eb09c61e3c3d787470f52077c118816b04ee17e42fd85fd0b62169c2d4865d0cae194427b848906de113213bc4dd0f5e13ac3a384e90f1e131c24b819d04ee082c15d80830d9e10542c9858e86e300340e481cf0c061e8425984290396131c0ce838d0f6e13a426e84eb09c61e3c3d787470f52077c118816b11a6112c326864f0ca216c42d385a90cba195c2fe84f709120dc4105438d87320e343d78561001a07240e786030f4212cc2638235081e160433e86850b6216ac32e85ff09ea09dc22e874703561ea2207c2c5081d0e6600684c7033a0e64207c1a90e8d0e662b0869a871b137c3c784dd07321eda16ec66f0ca109de263819d0e02026e0ef8231041100360ce827702fe103c3cb800d0e8e06c427684e109d61e3c3db83ef0135060e229844a82d7116c22e86030f41026e3d787a90a9210ac263857f0d0616a4328844b08ba1e842a08442801b103c3cb856304ee05fc263819d071a1edc27484dd09c61e3c3d787a906760034119816b126e10ac04d8177934e12220b5c4dd0f5e138c25584a90f6a1e8429d8442813717ec1058083082a1b3a006c277001a060c207879703fe0e343db84e90d4205ac3c7809b0d9e027c04182c3127a16244a2409b8d42026a0b5c78f0d420fb41f886cf013703dc16e827d052a011c0bb809b02d50e3620787970ac609dc0ce847d12720fb41f7878f09ca137c3d487af04660b1421584c70932160433e86830d0a16c42d485ab0cba19442ff844f0412083c182848300fe0e341ca84f8927309dc49c847d8a9211f249cc40f0f2e1c040ce8563098e1a6e0ef82c50d3524c62d082088d37161c34285ab0bfe08bc104464585a20a72207c277081e11f60d987a8881f126424b840f0a921edc20683da881f24c420744518932125c1ed4443892a122c228440f888a09dc0bf84950916103c32287a1127211f419885410885191634d87b5081e1ebc255842b098e067422e8533089619342d886450cba10ec25584c709ea07d4380493984ee05fc24a848b126b1504220440f8d361ed42af842b04ee060c263819d09c2137426f87470f6e1e3c49a85870d061a142d485ab0ca217fc2278305081d180e24a848b0c051a6e13b81830d35103e20786cf0106084449bc1df0e01103e20783c781ee0f1a49ac49b092e0aec16682cb0d9e1dec09982a49263126424b869f87da0f6a34dc497092a14f4295457f8ac215fa228c4411366110a183c39509e509de34d827708a20c1c27387a909d61edc2a48561085613843d784c7092e12540ce852b0afe1a0c2d48651089611742a087a088a71584229469b88a20c1c27587b709ce1ea40ce869a8aef14f42bb469b8a92158421584c70afe1a0c2d48651089e0c141e246038a761102229c6510b521a0c2bf4451860e13ac3db84ed0f1e0e6624c849707da0fbc1ed8796860f1a840db8453060e0e641f683c68733138c3db856109ca1e3c26d87af08a61d1c263819d08a2180c3678083059a0e642638233041d180e24d84970c060b2c3bd8617849a1802301c4c70ac208cc2c2867d0d0a16c42d5865d0bfe083c104848309f20dcc202898888a31584263819d0576180c367839908a1180e15d8561098e020c1198399041d114615d82d10c050c1e27187b709ca136c3d7845308a211140ce827304f209dc18346038ef6079411982088c03048415245a58cca17fa2d0c5ff0cca1a12183c5610f1e1d1c263849b092e1a8434e869f0d3603cc07b86cf01060b341fa8307013e019c152877b03ca08441ccc5ff0b561a142c24307926e24c449f831d038e24ec08582890c02180c2d085a50c2e16e4183803b05e202841cc893500a60cbc49c49cb8cb616e2134c2f30625097e00f81c902fe065a08fc25f0a4e09a208ec6750bd1001608f800502392726123829c87030cac1c083ae938f007408a8052938b05fc0ca49c38a86098a4e0c031039a014a4dfc033065a014a4dec13504cd26ee19985550a0611f2164c2c90106056a4dcc5a70d01182e07b83c28b5f158426a833b0afe14741e9440b8b5e182a1a4c56b08160d241ed49b78ada26d6126829c8c0f19ec303443d8852063421e49b3866211f24d8c24d054526be1a483e0935b158426b81df0b0226ae24489a98d02269e33d8656934b19fc33e49a38a7a15ea4d0c2cf053916b62d68686933f10bc27381b508b111de023804d048511d623a805108ed) (q (ReplayFast.packedGroup 6 0x159c4d1425f8ad60f72118c2f3076d05ae129825102d507862b38576801b07843bd800d0f6e0f1c247848b05a616320f0c67d0f6a13143c182310f2e078419b878f07f60c2a0f0c2310f2e1244247869f0cfa1ed425e87af09821e84262878305961e3c1cb84cd094e10a438081e10aca122432a867f0cba13cc22e87a908b61234245825f060a1152165c2310f2e19f43da870103c213043d08429097a1ebc2b284a706160fb420887b7099612244d482ca86171a6c118c23106de08c41f6867d0f6a13143c183390e02078426087a1085212f43d78565094e123424584cd072e097c24483050caa19fc32e84f308b6117422a87a884bf13341cb84890c360dd2118c67d0f6a12f43d784c10f4208c422e87a908b613141e3848f091a122c34e858b0f6e115c22a825f06220c3c185878f06060fbc4c7843712b508c633e87b5098a1e0c19c870103c213043d08429097a1ebc2b283c7094e1244247848b0b161edc26584890caa196433f86650cba1a1427984f5072a0e5c118878f0e8e0b2c1c883f3012a1b3a28dc6650ca51056117820c878f16a43db800d0ef60f1c3d784bd0ced0f1e2d487b7001a1dec28d83c7082a1e8421486850cca19642d487b709961a843cb800d0ef6158425383390912078438044158b521edc006877b098219da1e3c5a90f6e10541f686a10f2e0fbc3c783f30d9e161425587a906220f1a2c2c00d05821dea20ac5a90f6e132c006877b0ac210541608584882b16a43db800d0ef6105428dc783098a19da20ac6850cca19642d487b709961a843cb800d0ef615842538339082a1ed426087a10e0210a40f08488859700343bd85610b0a1934165851a8d43124424783f907b51a6e3cb8491091e0f6a33ec2b10e0119de15587b4890300343db85930901195e0f4856d049a2682326c54909a215fa2d3c0bb0131145624e83de87c3149c12883b705fa0042006c00d0e8e07a42b689b5001a0f82150c1e90ada0b3c150447788ee0e660eb8294801b19dc006851486df10043c7400d86de0e6416284d70ac2003432686570b4e1a042c2467982720ee233bc56d04ee1ed44d1856d092626c2328c33100a5193625384c509821e0c38087a10672077c21484888bbf19cc2ef4645939600ea31cc56d09460f7a31bc56d1361186e32b867b0c35185e07683c28c0b19043024603899615fa300c6590911137626e858a8bff169c33c440f8ac60ce425a840e8bfb0c441e045f983d212922d8c095072116be180836281ef048407b45a98b260dba2c4c527077516062b085848a371ea43a385178622267a240c56d089f14f42bc43e1859e1d1a1ebc4d50b090f562af867d0d0216c42d386770c720f5c1ea84810a2e15d211fc56d0b1104ce2b6824d0c8903de2b6824d05a20a7a048c56d049a0a7a006c13309460fb42b6800d07c21e5a006c1330e0207a43a3822f047e1edc16284a30936124c1f683ef07e61e3c367844f0122146c3d7800d049a03da28dc7010a33166c27b409192c608f41d3850907220764048823a889f08fc3db83f3089d0b5e0ec823a847f04cc24d8518847b08fc024823c82670fb42b682d70f2e04cc24c83e1825a0f82099c1330f6e14661f6847d8ada11f216bc2d70d9e04cc3db83ed0ada0fc43c784e908fb0b4c2c842d7849a04cc3db856d05ae180207bc0f7050104ce099856d049a0a9423e86cf07e61456096879688fb15b430b8133826611f21a5c34b068e0042099c5150f1e0fbc1fa879702661b3a28ac1210d9e0fcc1a48796895715842a484d10b0111f62b6844f07da0fd41f9878f135e1e5a229c3a30841110e2178433036d109e4d5857e87a716c432a848887330dbc29e856d0af506c625a83e303610dc62b6812501c60a9413c80d883630fbc2b081b10aea19dc2d886370cfa16ba0d8c3ef067613542b085150a2e15fc04d83d2830719ec31c400d8d3a00340bf81c9032505ae1a283410021026e4dc8638801b06740b5800d03ba128c0f487010e8e132c2b081830f06114c16285850b42026a0c1c231095a132c2b0856d072e0cdc27c865d0b6217e432a867d01361224166851b0d9e0dc42bf400d8e0205ac26585610ada00340ce86a10d3a110c3c184530a32060c2528345068206c42bf858508fa152415d80110f52094c0da82a50e8e04bc16686ce836306740b584430f06114c0c184ab0f2e146419d84ad0996158434085a70cae109c24481b103be15241cc44278cfa16c432e84ad0852109a0d8c67d0b6219740b584430f0612ac3cb85190ada00340ce8453030612941a08345067612b426581b1084f1e842a0844108b617ea0d8c4cb0d02169c32b84ad0ac212240ef87470d0616a4328856d033a1a8434e84270f5206c40088253024a0a8a2fdc23509e9109e22e844a8307132c213842d085e1e843d4854908ba060a2d5c2dd0d05146628c87828b1309341524519898a13de15b87b4895704b425544c7886210cc00844ab88861e0c1a184838ada0f7a229c56d07de0fd43cb86cf06860dc2221c4ad099615b41cb823509f219742d8867d08860fb41f783f50f2e1b3c09983dc888715842bf85850a920b141ccc3990f5105ae3c7816b0f520e643c7816b0f5210bc265800d033a08cc162831108aa116c221444f85a21b3a221c4430e0111364d2865c888712b404d84f50bf2) (ReplayFast.packedGroup 6 0x274e4d2857e93a311cc4e7c69f00a526ce0a989b2939708140d0436b939e15921b2c36b09220d92128c25103da0a8a307c31705e203744e582fa8bef111c0d14001800201ca184c44703460c2430785f6939f176c2da80ef034205140ff8096887f0cc425f843e89c7138c2c8460985f618242e349cd891612641b349cb8c1217622dbc05d0b6d272629f857a821b00c408681a900a52716007807c887f10fc18149a3816e268a272c4e508ad26ee06680dc937309b42954935926a03724d9c057136526d602b80889367021c2e5857700e526c602f80b7013126be294827e9353150c075826384c6099c4d3c1d30329194601086509347017c03e49a18c6a15424cfc05d010d262619188fa813f06ec04f495b91e623042238902927f075c11d493b8a9212ac2d5846a831f05f40c7486f90de096c45c4939843602ec11d4937856e0aac15a86f4920f15b4483409d8172027249ac5c50bad24c62a28582841b0b0c0ef820c9227126c1524907849a14aa47fc5430a5523de0c68535087523c616684d70b01234e19d84d906f10d2e1a584a49153135c3b2420d81061364106485b8676020c26c83769087150c07583ba8cf7150419483028ceb0eec1dc854106050e761fa82c707ad0c3e27684a4813f0c3c1ce406980d2027a339c4e30b1519be09a83ba83d705ec212408f83d6023c114466d86060eda01dc2fb0c1200ea333c28304c1199603380968cc7076c23c465b8a5e117c2a846498a72155a323c067013d16f62de82fa8b5f0cfc261c4c30b5d15d6033809886870d0c1ed44b5896a15d2321c4c503c1190626081e08c7f02f404e440789d2101c2c5429983b211e20f2c1e505310f8605d809c84a7094c1f045238026148a035c02d00d50dbe059836e8b5b10ac2d6446b885611aa10bc031042d12260eb8488887310a421c4449885611220c8c0170321063e00b818e85f7006417d4075802601d2038c01300e101ce009807280ef004c03b40f1804e03c2077c02701dd02160128084811300940444087804a021a046c0250119022e012808a834700a40d141a5805206920d0c0290341037e00a80de834f00a40d340dd802a0372184c02b0611160e2b08582889710ac22546278cf6191a309c65b0c2517be32d85ee8b8b196c2e246118cb6189a306c6670c2117ce33385f28bbb199c2ee45d58cce17522f2c60d0bc9178e32185e28c031994300463b8cca198a31ac66f0cd9185633786488c13182430a46298c1218d230cc6090c51183e30486188beb19042fa400b8cea002a2f8c6750c7516f633a860e8b7719cc31f45b58ce617c201dc5bd007516ce2dd803a8b4716d401d45658b6600ea005c5a300150f5e2b083d68533159414c45758abe15d22c3c5610b0d0f662b183d8887710a421d42f580660bd23c7c02d0f1d169e01685a687f710bc1fd4747874a1d1a33bc4bf0ced13762b484dc889f159c2274269806609a23d0c56d13911e0e0e489c48ed7076c4dd41b7806206da189c0330625163e2b4858e8b1715a42c545918ad216420cac01f03290a962b682a487bf15ac1ef43db8ad60f6a2bcc5670af10616219818485ef10c417b409f805a027a22cc42f08b10276016809c812f00b404b4099805a026203ec01b00f91106216844088af10bc22b4455885e11520c9c01f0325066e00f819a832f007c0cb4199803e0662181c02106050a762b6829c853f15b414f42a38ada0a8a2bdc5670af50dee016837a8e73157c3c145158ad61452221c031088507d60fc81f5122501ae04b806900d6129230fc61f046608d4378461f8ed608bc39c406d893e127403684c68b5b1344225437d8ac213541bb85870b5a187a1bdc0bd06fa1e3a17ac37b05ea0c4a3cbc5250aad1e3e035809888df14dc23785568f07158c2b088048c171014305429185260a423bec5390ab51d1e26f833f07210a4614880528e2b11cc14885588d9f0f8c45b469f803a00841dc4677803600841d4836a8c97137c1d3850e8c3b199430e4209845e0822317c49b0a1d17060dd88c28a4700ec2e0807687f7136c22b420983be08221dec3fb0a460ef22e4c6650c950ef600e8021077916de01286730b92021a235c4d1089110de33385b700750c3e187803a87f711ac21b83fb08e6125c33b850f0cfe13bc317469b8b9219cc2f381728c5f23fc291869f115202cc2a58907064604241cf86250cce18bc1e7446b8a4610dc1fd8473092e19dc287867f0d3e11ac277854b11fe22a4059855b120e042447f890706460db41e6862f0cce18941d086cf0d360f1405d811100a51b3e1a8831304d2003c47883571086030403e4217842e06da350c29300a51a7e244855a8d3b18ac2edc6730bb5122608b84888d3723fc47b837310b519de1fd8473086e19dc33f85230ab6271c1dd43dd87ba00ea2d4c1730b52177233fc02f00660f1233ec62d0ba719d42e9467787f6141c06388db05d622a22e0c5770b69047608e85c08cb30eb40294655805e00c414046538cce18ba30dc6730b9116e631785a98cce17aa2c6c58d0e2a0acc3be458d85520a9c38145858c4615de33a85c08913031402944378a4611c42ab4411818e014a1fdc5230aad0f762dc80dd0cb6175a1e3c3cf06eb00ec4e58630861f0c3c2db436f864604241e783a1062318bc187c6670c490c2e016822a8597))) (q (q (ReplayFast.packedGroup 6 0xcfc18083628b17164c2c5848b13b1294e15b870e8b6705f42d94639897e0ea428643a5867e0d8e1d28362890718e4241416b897e1974294816b0bf10c3e0f4830e949b12fc5264a43867218024f0c42d148517e62b685f88d0f0b144f045fd880217f22cbc5930d0d120e09682a30a4e165c241436b80520daa333c52f0ccd0c260df830894a305d42028422949f100c2c54a4d8752143a525c46108be1e7a2cbc4910af513762cb84dc88a7100422944dd88061372524c2f306050d2e26f834a8d3b040434e40e98a860edc1dd82ff01d1216e42d8a4785f20eda074c0e900a52916200841e80f301e41a2836688d7118423548d38106234a186c1d7138d0bde18682f6881b10341e046038a8a180a521c42f08ea242a26cc33b09b129060d785a6947f13541fa857e93bf02e404c46878d0e12644ef4627899e189a51ec2c50d8d0836117820c940b137c1d2850c9303281433446c789ae082a2fcc4e10bf118e60968638857b12fc1d28980807b00f400840f5857e0af436340d981ea036251dc5d50c490926124852a923f151c0394247848e0a8a489c5f30349136626c860086c313241b045858e8a08bc37f45478b0a0e6a225c4c908c2151c22545b1825a279a23ec24d05a6244c23e43ff85a616c2091c12307fe097a48ec91f06aa2472026c04f009a11fa279c39709e513ae27582db0b2128e61d18981867e0d9a490c98106ae2482088c111142d0d8623084f486bb0d741b084a489f318ec27c46278952118c42d862709e928ce234845694431004210476d8eda288439d48f7895211744f2862711ed1db611a822f0ed9202e230880a944308cc37945a7844a169c11545b1936e126c2c844ed89da16c232ec1e905aa0a922c1c2c707e6160a2fdc2c707e616021e9c5fb07a6197250ec1db065a11fa4f0c2330b0d26861a683da8cbf12a423185c90c76216c1aa84f28c27161c2a282e708c626843094587899612a430984630cbd056e26b83f50106056c2c349d193c213d232cc3ab0cb116e623889d0862f04242dc41c9862e07222d9c1bf0b6519ae29a866a94270c9c50e41a7837e069a4d9c0a31365043600e810c85f70c9c17d4411805e1042508c0a91441275e0548a1281df0404077407181fa01c22fbc1bf0bed196e2a3865a936b0e14519418f8376063a42dc4a913ad05960b28a108f07028c4da41d183a206522d6c5490b5911ae2a4846a842f072c10b4097816e025a247c59b09790cae26282ca85eb0cac17a43bd891e0ef2134c32904d1121e00f8782849713b404a822a8493092c124437987e2216a108c08309b20b341fa85870d0a169430e8211090e0de24e2c9c5060528de262857a946b0ed4295409780be26c427680969467059c31f4a31804e040421b4575817a0e140b28574943b071c306c10b086d0bee0858a1c80070064306843700060bea1c9c49b09460e4a506c149141928be2a0844084930924008406380c601f2516c4df067e12fc252467b87760ee433d83c48823043c2084193863e0d540c982fa945704a409284c68bc7085405d806a898310c421783c106560c4a25ec4bd03c104ae260812a8a7f1e8429f84930af5056e2f1815a945302e42ba4687881a0f6a2f1c5e30d0d26ee07d89ba882715dc209444189761102184c099012e0db40ff8308944f0d64512c0571449069e10281a6944b028c0394a2382fa0682510c05d142527de0b389f6943b15341e741638712058c4d841a7888e069a304c3570c12287250fc3230791064e0c983c8943b02bc1ab807294370d64039441380b201ca10fc413043d28660ed805284d709ac2954a1783b60a5250ac35b00e5072601582f1007501960ed847a80c7018c03284a4810b0814042417f839205fa509c373010d13a60a9899e87bb00541ee421f89d2164210ac215043e12922dcc1730b720f222d9c029063a111c2d985f5034916a607e80d1028e16a407740cf819e19f608280dd0cfa0f220c8c1bb02fa0642508c3890ae9283e00c83210c89283602e808494170ba417588c494130a3c4f64a07805e00c44d74853814a214a502c9a50b0522ae278889c8b8322ac2e088b8940702dc02f80969157070c0df88aa9403168c2e980de84bb09744f640478092011c14a49ff8402215a4fec04f00a20a52467c4f1119d1a76077869d079104763cf845f0f4d01c60558059028e01c408e817293f710b421781db08f6013c14a49ed885a10cc4f6490191c61534480437f885e10c41e283c306fe0c4a482c90b120a153447349f18a5227c24fcc42d086607540cb49f7870a26c2061c0c30a1d27d619783028a77007429d49f391ca0bb446849f181ea09fa4f7c5250666155a4f6c1d3032d27ae45388e705da235a29dc0d500c2131a095c53b0af5049e09581270021184e265854504150dd61ba83c88327184c318417f82fe064a4ebc52f13ad274e05c86648a27274c33445118a26122c28849e9897e0ea428449e787f2097a335c4b3050a063433549e588ba13242fd49e383a208ea1a1c3f9068527862a886350cc117ee25685fa93bf0ff42c549dd86620c0a4edc4690ab927662c981e093ab08d44b146678d0a1a0c2e48635087615440c386668cbf275434246278c4e197a4d0c9a10d0519ae21d866b0aa1275e23184388cd7189c335411f81d6047a4eac63b09e9) (ReplayFast.packedGroup 6 0x10c4021803c8b030cf408b83db13f616e415986a48ad714a424f82a30ab31a44062c68f1455007e216842f003e2824515804100c9011602280c50ad5142e0e781b689e7220c44281f7105503160228291035203144528505114d031617488e50a0a239a049c1cb088501160498045042e09e4285849f0a52149413089b704fd01160498217018a281c0d4852904f60584022823b0a4a142c29482610cae09fe49b874105521f7a022c49f0a52011411b845105bd024e0d48495091a024c28784190c961302049c1a90b3a127c50381a9092a127429483db083a106c2ac827b04fe05842c08521008a01244f884eb098e13cc1c880930cca0a8c16f4581865a13aa2acc1a907b61494216842f039e11ec19883b68a6b2124174884c8a170a440d4842d0866138c24389f3114a0f6e24a848d0a16107428642918352149422d829107b616742ac453388ee0bb44648447117511de45e844711b910f61af830287b711dc271842f087a0a44294842d0a4a098415a83da88ef06a422d848d092a14ca148c45b03521254216848d0862149414884770a1914ce286842d0862149423bc639075619b2148c29108ee12d6075848488ef14941cc811507750a4621e828f08ee1a7c1484477856a1a92148c1a908b61674148445194560a8a148c495091a14244f780c9052110f622d81a9092a10b4246842f0a4a204c35a86b3103a117c411843d0a12142c38a855913de0324350443d835210b4409842f103a117c2ce8822842f14a4217843304fa085c4d74243827604d40364127886610c409341a9885a10bc0d482430cc60cc416dc525076d090e0d48243051e10f4217852505b6155c2cc845108ba11da228c5250aae1664147842f08a211de3d682b510391146264852505b6155c2cc84a9051e114427a86610c2a11dc3dc8535096911de33086150a4a14cc25a44518a4a155c2cc828f046a1d0415a870485b70a3c24682db085a1e9415a8812848706a421e842d091a16042c7859f04861cb411a88d1139211da121c451087a163c2cf858103520a0c21789090b2e11dc46882350e6a132432d86710c76197c19582428b2f12344e44451887a163c2cf842d091a10bc408881b0e7e23dc4e487b68513233c4844227831a22e20d4c4510352089a132c1cf088506a622881a9085e10b42cc847484871fac4f2871e835310b42288243087a10cc24382650a4a0edc216842f08ea152c503849d0a521234218852500420cc418183bb08f206e40e7827f01a6131c144876d0352017c0498367082e1302144c8cd118a042c2cb83cf0c66181415a82888b2f10bc191831b119623242c8c3a304d10996294842d085e1494409881d0e8223dc13287b889e710bc21884f2848710bc216845103b20a6402582428b1f27842c0c42f0b01114621e84510a2b1234292857a824f049c28a445188a210bc2928559121616062c0846308ba206a2c0c42d085e202c408445188a2167a120c0bb048215f6294821b043209ea2b5ca0b112e0b9c44a44eb88360f02271c42d08660742255c8a511562252228c5250ab908a613c8228887b12342928451087a12ac2ae857b0b3d12ae255845109c61ecc294852504c1114627187b3085a203c2178817091a149414781e508be15ec22844e385661cea21ec227087912d65238438887b10b4407842f102e149421e426581d60992255c42d0866121a242c525077511462cf89e0887b15640f2845f1215089e216842f0a4a156c23a41a9892a127c0d48226882b27fc461434d885a0d321edc7b70f4a117c3d6434d8a82241a19ec0c5127d0bd629e890685b716640f042d388e211cc029425f83be1052124c5b104921f741a487c307ea048c36a424984be1aa435383ed0b2e1f6c1ed834d04920ad43bc425f85a6097a165c539120d097e1f684510b2101ae10a806a843f0cf41ec415b859a056a0f2c1e510861eba0f2c1e50fb20ab439b41e583ca087c40f41e583ca195c3b484d70b02097c40182f50dce0fcc2b182cb065604ac39b84a70fda20340ef84ab067210a44d5421f85721cda107c5350879079641081e50fb20b4c10f4207841e121410341e590420bd4373825f10060afc10f82db0ed2138c20387f907e207940b6840308450bd607b82f488fb0f8c25a425f87f2097c09682f58fb20aa439b421f843e15f420184eb0ad6182c3ec86e705ea11f22c0c581058a1da22c0c2c703021b9a255c58109560f5c26b88150ff2145c3b4456b9042163c271c5930556207a17ac4e30ed21fe40a282c30106191c49e83f105ea200a1a7c4ab0b5616b2124c5430ad612741a7824887a712b41e94521885e10b423d448783aa06521a0c3410da511fe03080108137026c1ce42c9890e116423f845683cb046c19d82c90bc2060c30383d90a42079222ac4cd08a913ce196831289db057c5144307860e13b222ac46309e5084626d83fb08aa067418282108faf08b411447d5875210923e9c68511e11f461f783d68f9b04e41b3470f8996160223fc32d03aa11fa369c4bf0bf1103626a83ef0afd0ff650c89d90fa2294c3ea85930b321f5c3e9860b0da60b1c38782350b0e04ac3e642f587fa0f6c12f8349081a09a417a83b9026a10824ecc48f13b1286622789d994a61f521b2c3a906c914c61998a1888df0a14298855086c7167423743018976)) (q (ReplayFast.packedGroup 6 0x28e407186ad0039021e0258035085a10c4197830306a228942df861b0f0607fc2bb85c30146004c01280210866021c208844301d6065c2e085a3048603fc43d4087804a01fc01f81b90b46090c07f887b01a6007202ec035085a10c4197830306a228942df861b0f0607fc2e185770146004c012807f085e10cc101820100ba10540db81cd03722394121890280bb149418e81c50b46021c06b802101120234017806d01a60172046c0d700420234071806d0062230408088748113022409a808d885e10cc431885d036e073407f8864811304d402ec86304f2219a01ac0d7108200d4419805d011204d441340898a4a021e06d83ba80bb029c19780d7004220ac02e882902a613a42e685dd01dd0176415805d038a029c18e80c7004a01fc0178411021e01b406580d3104e0f7408188351382074c418882f040205f404485f70bea173a01ac0d710820cbc03f802103f220ac02e8155011a00d404385cd0bba03bc414802f00da122406988350206209a046c0d71056055418e832f085a10c4181848d085e02340ff80931062111c10288370376058451c86de837720ac41480d10375023606b807f004220ac0aa805d011a17342ea85dd01de20a4017806d0196034c06e882682ab055420c883e83f314943374057860a0cc402b80a3014e07e406b8227106507e603f81f881df0344077883c80af0c1403f8525048e015c02e81f901ae19bc415424780fe0c14123842d08620cc418183510112172c2bb807303f210b42178525083a0ea423a86630ab507e624a849d071e20ec24f8529085a10cc29281370a2a04ec24382a304ce21ac0fc88b2848f10b42188331060607fc1328229117e080446581d9093a12341b380bf0475089e216842f044d08a6216843106620c0c1d4822884870c6c3064229885a0cc4217852508ea198c20e855a83a310b42178431113a0cbc06b8303105a0d440098057014601cc2e185bf0c3602240ff81d104ca224c1008895044f141c14c41d1914a227c0d3c31d0be600942928a130776225c12e8891038628c4439827104e622640d388928397072c45081cb05b61274182849500fe0e541c781d10081086639282af0e11074624f8529085a10cc29281370a2a04ec151886d04c610b4219819903f222da0e5c49d060a125403f8395071e0c6416d849f0a5210b421981cb03a2010409b851502760a8c42f89a90332220c0fcc25b03ef1dcc3c882b10df1010624e842d091a10c41b38303008212140edc0e30039074644081d1015220b402b8359123d074600d83c48397127408c83df00ba0c1424a807f072a0e3c18c80a9085a10c429281cb06a20c0c0208331077607444eb85d10c320e7c0fb83e3085a1234217852501c615ec00e87f503b61fda0fbc42d085e1b743f787f102ea076e22e88a483a314941dd849d02320f7c24f8529091a1494151857b03a21f1c08d87f283a30f8c3df80eb055e1e220e5c49d02320c1424a807f072a0e3c18c80a9093e14a4246852507361884311861b0be22844151857b03960aac15b870883970fa408d87c6818302a403f8495093a10bc134836d07220e6c1df8621018216da0ddc829107a054c34e40d7885a10c4197843c803700bc06b801a8353034c2634071805a01c200dc4330862006c23f413183960864221412f805206fc2d1412d826a034c017806c81ab125424f822904c9007600e8242818b117c22e81e481830304061c14702922112023c0470062125424f82d50616011e2948046818321cc0a9884880e30074219843100ce035400840498092226a032c065064e0c9447c40659312240a025c31d0636240a024c893088e2292023c65d025e04c42634045893e14a4228401f803e06a42cd801f097a06a200fc01f008e1ad4022853b009603ac3dc40458092011c35a801f0036011414881a9092a14a4216848d08661494032828b051a099c32c81d10a1901964f6886f0f71012603280490089019602386b5003e01140d48495091a01942aa81f70182030a032c047008a0a3c3dc8a09052221bc0238045051e1ee435a801f0a76012e24f852905460a9c3ef4047803e01140d4849f0a521214023828f02720a8c15a82ab0efd011e0238049896a27ea023c525076e045402380eb0529011e24a842d086201440eb86390605007e00f884304fd007e02281a90522007c038804702da0124064859d0849012624a848d075a16742874047809610b4217804700ca2104024849f0ab2091a024c049085a10cc0ca81fd117101c6062801f008a0a44038893f025a06ec11781f8837710b4217843311a220cc0ed8265090e11ec1968331002602ac45d88ad062a0ccc46488c7119a00a40dd88cb05e204242d183570b7907e615b8770825b011449f8291035210b4504828f052604b434986950ec61d2c1698226825b0114147829103520acc11786a503ee2342038c01f008a0a440d4849f0a521a442ac82a5048e09c403881f713f501c6420887f00e2223a062c529059e0a8432a80c50a520b3c32a82a1008a06a424f842d0f4204b4515867713da1a8c35986b10d5e1aac0c686ce803f195c00f41f7852616e201ec82d112a07dc448401f8ad6011424f852905460494094803d003e24fc416804383f2225200fc125025200f402281a90a52149419e858107b6007c4de403d8866) (ReplayFast.packedGroup 6 0x9c42ca884f058e007a00dc01d02da109416d803f014e024c0198021092a1274216801b01f2042407e805111f222d443d802f006a0ca41c788f310860dcc022805d00ea063410c401b803a0b6c01f80a70126010401980650086006c2e08031006a09cc01ec3290789006e16d803f014e00f4012801d0c8a168c2f6857702e6052c0a8801b111209c4438401b8116006c138883711d2289c476408b8a4a21e443e8a27105204e41dd403d802e00f402f81391105021e00e8093008200cc16d803f014e019442b8903117200940848017018205cc2f385eb0c3610dc2e08049006207fc01a808b0652021a060c14b02a221fc13888ee81270b6c016803505fe00740b68485134601c409f40518b32165c14a403385b600fc0538033012500fe028803f0069029e21684330329024e00e804100fe019416d809310ae2154426884b038e153400b83c7005700ac0118851065200d2049c065003a01fc020848500860ba401288df11c6239444388af038604e400b85a3106a15dc513407f8212041c4704075891a14942bd81f680bf005c009882e8087009400e82db085e0524021817303fe179c2f6861b133e0db413480490c8a005c4598a11116101260dc84430b81010e0a4869b141901060598852807b005400b88608067121416d802d006a0144294842f086600cc4d781b7044609f2019c071003a00b4218843305b60084071801100be00d4028842d1086065c17f8033024e0f040b3804104f224e4292855d092a123428689f3008602cc024803d06b220e441e8835105e20c408580170b6500f6299803c808310cc21681970a4a157400e8495093e14a424682a504f604c428689f300860124020803d018a1c643f087bb0db6046c27940498a4a1574480828903c9010e46582ed11bd01061ac8835106e0b94419403d885a10bc3f387e908c61f8a01ac021085a1234218852506060eec03c80e3098d00ce0168021085a123421784310a4a09a4194838906060f0c1dd80790351007616d842f0082007401a84eb0652015c0194035803a010416d8485083a00d200ec2db008200744248485085a10c401e8331060600b4010849d091a10cc44f8043113a0d9c19180b700be004406580d301c20394439865113f204040dc81cf03b222444498895002e05f405a836a808710c4216803d113e0cc41818351085e035c28180570ed6089c41684791136225c44a807f037200ac18d810b012500f601680a7065e02f401e8485061a227c2178057007a04c40248043112222942168525112e15742a680751012063407587a8807b14941dd80d7105a22540568043007a2294217805711360c74015842d08620cbc1818351114202f444881c300421274038889f00ea22041ef889700b204542918073138204042e18893009221cc2f9817d03461c9c0ff83d1136a228a053c8a5008622440e18017005a008424a848d085e22741928485113e030444a84ab0a1a029c05a80d5146221cc06984c700be00f43978273085a12342188049065201e418140d5816a00b401086251142038c1d084c706b2017c41640c1890a22740168021086610c406080af105a017c00880d3042e1214016889d018202bc416805f00862244098889302fa02ec03888a5064a127c294842f03ae271c194889b00920c24210840902d2007c44c82a505820ff2060c043112204c4449817d0176121444f8071114a227419281c3002e00b4010843308620304416805f0022032c069887302020daa060c06f027d029e44b88a50a4a15342ae80c08087029c44b88a50086149444f855d0a9a138c060c495091a12ac28681e4814f10b421989a6808700b4010842d08620cbc05e83030086074c07489ec8087035c41680a709c6010a053c075112d024e056852280eb10b4218832f06060d4406b882d0a4a227c1dd80711102016403a85c30ca60bea020c01d0082229a044c5c50c6101fe2168433090e00f202bc38304d1010616d804104520cc4019404185b6010442c87970066014442189fd0f2e123424a8509120a079447e890b09e2090446b4033893a10b424684310a4a00ca020c2db085a1234218832f01ae0c0c51c8419098100ce18183bb02760d9a00ec2db003a00cc16d807f00ae0102043c8fb06e623d202bc52507760b6c06b807f004204b416d842f06da09a41e24033885e0db4134889b06e622742168431065e0c0c1a880d7105a28942e185250776194c06b882d0146004c197842d086603ac44f831b006621cc518810103720f2c0cb854b112214840e188a4806703ac2f9882d0146004c03f842d086606640d38891114a089c06a8895112607041008a22803b0b6c216842f0862007402b889b04d20ca418183a3085a10c4194830306a200cc292889d113e0c8c04383bb0a7603044404087893a12341b3405785b610b42188057065e035c1818351010e20e403f8525011221dc01781db0775023612b80de811328942e185d5136626ec445813510d1021e2168431065e0c0c217859080af015c16d405d8fea1c8415887c080af01fc020401d80fe0b6c0e581d100ae0074020c485006b04ec020401d8a4a0eec089805d006a10b4218832f06060d4451285bf0c361e0c0ff80d7060a01fc0108087003a04d407180eb00da00fc2928295083a155a00ec48d085e2314472809308ee)))) (q (q (q (ReplayFast.packedGroup 6 0xe4211bc2b5056e1bea115c0ab062d08a625884b901d1032e1d383ab07820f0c18980f3019503be16680ee844f0fcc0b5c3ef0dc1005e00b816a80d7005c0354063802e018a112c01706b9022600b80888447005c369421f802e26e210ec01705e9029e00b80a68433005c2fc4217802e28d210ac0171459084e00b826a8413005c25240cb8196027a102c0170595080e00b890683eb005c26f8493094607d2100c493093614220fac1f5071d07f600b84010efa19244dc8151078905f61f08017017605f20d3c017034d07e63e283970f79072626b81c883ef24dc2c641f5870e137c1c285e30a1d07ae25d84bf087e27d428841db8a9a26720ebc6430a7a190433641d3892618ba0a4c14903c9074623084630eb900ee01d8584823b04740f241cd8ac2135c0ef842683970acc3c341c9858a1b1c2d08208838f10ac26980c28163077c061402b899211842258449033a0c1401540478a8a1b1a012c04705aa1b4c01280b0828f14dc4ed40038006051a0e2c3b9065e19d20e1c24513850706249849b0a1906ee17582e312c5000e00182ad05721b5a0dbc46300e10386070870e831b12dc0c641b58a8a144c2a841ad8a5e15420d4c2e905c626042a941a7937215720d1c4910932143a0ccc2370472273a0cbc2c1058a1b0a0cac4bf1409063625780e8830f12a44e8417d8f1e08520b5c213043a1292011c319004503f608480fc82370c6c08d415787e2234a057c34705ed008e057802281ff258c4a6815712e9007e161801e80bb01744b44035871a113401a405781fe015a0afc91d06b20d6c4bd40ff82be03fa0b4c4a9095a03a205ec0bd0cc902d605480b5125d02b605680af12dd057e1ac8355121905364a5814d12c5051e36886b905621b2209fc13f02bd01ae1c3806a80fb051c4a6406180c201f201dc23504661baa00cc4ef1496118c3ce40038d760abc35f400186b6000c0008019086e170c1ad8a15000e00ea000c5c30001054e497894d02a6252a0a5c94f125e052c4a54147929e051c4a54167802a28020afc94f05d225820aac17902f6273a0a8c33105e600842348312829308d411986ee827f0bac1738950826315a4028c01700a104b625f83a4824f016418f82f10c11045e497837312d500fe0fa803e8097108c20f8117018e012a08dc1010799043629383b6820f03242838333075d040e0e7818481ff254c1ad890e81fb0c8c1e740318062073c4e740ef81060df2074c0ef01d103e62a2846e81d303a438640ef854e210c37e40e9849a15b4074853d0e56150c15a86fc81d3005c29540e58a5e185431a843b0aa2061c141807a81c313e434240df89ce07a416781b50542145c2d380670455036e37d82b10ee9036626884cb1151035e3b785170ff503563a38a030579034e2178050819706b423683fa8187158c52140c1875a07aa023c69f008d02c634f816a814f1a7c1a5409f8d3e1962049c69f0821023e34f825280231a7c0084039811e00e44b6835712cd00e61ad8038811f246448b83551229022e2548454811315b418740878762087a042c431068101fe12780d880f7150c130407582be274a038c5430ccd01b62b184d880cb14bc309405f8032072202ec0cd01f6183a02bc91112ae0d5c4aa4053884a04ec1dc4051848a23fa025c69f0a610126491892b0a9a249a022c2cf09c207a411240418b2a101a01fc91b03fa256201ec24d050100e61ac8964806b132c27a40338a7216742ab402b812a0e4c1254025806200b425184990455008e51283730a8d00861948a48803f0b1c15f8758803b0adc1f5401b86460e6c18883c8802f007416d8021085a10bc218852500360cc418183bb1086039c1a889f9004a035c09c807b007e00d42908479137e00bc01680230062152c277801f008200ac47c88b511e621544608319002e0dcc04f402b86de22342d48878804b006c16d8331091a10b42188303093a0d9c21780250752198a012c2db066212342168431060612741b382271416007200dc01d05b60084217852500360cbc06b83bb01ce00cc01780250056028405880ab00a62094419805703ae15f44da83c080570b6c010801b01ae149419783bb01c600cc0128431086600bc0088055085a0c0c1a8801d085e00ac01c810900fe215441e825d04e6015c03988b51182256c2e1817d122500ae16d80210036035c292832f0776039c0718033004a10c4219802f00220154216830306a200ac01e807110ae2154412832700e6010e04483c8807b0b6c010802f065e14941dd80d7092a127c294842f00da02f402b8053078226d4086827b03ae0892015c02f05b6038c06b801d02da00842178271005601b402b83c1136a086c20b89ea805701c429a402585b6006c19785250776038c2188433004200cc017801100aa10b4181835101ce210c06b801d091a10bc0cc8043004a00ac51c8268804b017c0528025007a28942e185bf086e186c084807f04e209cc47588c102a20212021c02f092a06e42e0804900a609e4064808e807b017c420883d105e04240e1837480670b6c00d832f06fd00ae02588f3064e23d200fc10901fa21ea00dc01d02da0b6c24e842d091a10c42928065007e029c019809300821094043801b10aa212c0158109002e070c32285ed02e6007c0618847007a0c0c3e683ba803f00bc01a884313fa) (ReplayFast.packedGroup 6 0x4c40fb409985fa004204bc40307fd02562aa8a16812713ec27f8208811f03244f1408988c6061a000c321000100c61fc89e71342007409a80310841007e00f80f50db1006600c811c804f009c15140858232056a03ec2330c4d01de0ec80c10475005e00b823c80e7150c10981c280d70e2c035406f858e065a035c0bb00d5019e4bc898b0a9a2632030c98503b6265a02ec39d0b42083200dc3f913ce268400d40258242009202dc74b05661bca02cc13b06d10156111808503d20a8427082cf068a0494520801080830cfc044403f80b21d5c01f87590806162a01fc03f00b2123c3ab403f80821d4c02c8757007e1a142e4853d10b604ac3a8403f807e01042a2840d147e1d3c09186c2807f1d3401f85fd07f900fe3a687530c160d243a784cb0082151436183f30afe1a1428d846b060a00fa020c60b0eaa01043ac805505be016c02c875680b7123c2cc87530dda08f44ea404180b601043a6405b8b2a0db420181a7078219cc1344059856e1bb202ac01f032d012e0b682ee808709bc08f40198032001201fc401078100de26d846d0356115a018c67f019500be33f8198805b19fc053402b8cfe027a013c67f011d004633f80108043077c0e3401d87760ee41e085410041006e20f8423026a071200ac3f507e22012009c149001b08f4001400980560b74330809500120d840ee87d6801310ac26484610056193c16e81770cc20cd4183400787ea1354041824a800b001413b87b5001a0782002c701000a14640f2400589de00142c984f6800b167c00284810ef5001615487008007001c4a5800512e204244a7810b12c204144a382710012253446d800308320efc10f896f12d60ed409d8969024e246a001c00512e20024084894f01fe05d4004800512e2042c4b080071296210c136829f089e000a004c0050012253c09a8947020a25c2004c231000b25c40048947002604d44b9894d002a25d41e8800507920c54190831b12d225ac1da82f303ae04d44f388430406036a002c0071296236c09a8973129a25d41e8862b0c5a17c41f283e70ade001409d891b06b625a410b805104ea093407f8002800b16ec2ef897307a2001c4a5814502c200141fb82c112c500560048947002604d44a68973083225bc191813b0792246c3168359015a104a009c0070026252a004c00712960024009c94f0846005405580268013004c003894b005e006c20f804b12ee0c9c06783c9129a18cc316827102ba17d42e9827312c625740df80dd001206844e581ff017a24ba00dc41912de0c8c00d80cf1299006e20c896f0036100400e401392c2004c046401d89da02d200dc007129625cc20c83bf080225bc276811700360d6402e4013800e252c2e985e90026253c21180ab0059004e4b0801d1236176431482fb12ee175c2f780071296043c05f803700260ccc0498031037207544ae8959005209640c88a0f086a25a41af89c4806f17643148036803b176431482fb0ba617a42eb85ef0026007401bc037079100764bb806f000e252c016801d129d00b600a8172803b0ccc08780c7012600c40ea895d12b2096401f818e802717643148a1f12dd001e00e805b00ce251c00380ad00ed001e02d806112e625c420f8067128e001c4b4896f0646044c4a6804312d6015409d891b002601640118073125e170c2e3802d0172194c5188619023606e41d084650ca225da02ac35900ed010e02d806112e625c420f896f0646253406880ed00861a740a281530712058c4ef891b00aa286a021c05b12e225bc19181010085001e4b783230202253406880ed03261a741e4800705e2054c316896b02c615dc48d80ad142901de09d891a80cf01844a680d100b625bc4b883230cf901860308135128d01864b9805b12de019c49780fb019a0182033c05b12de04dc276891b06da04d4056894701f60334033896b063225cc1ac839b14760372033c05b09da0e2420f406180ba24d4513405d826e246a02dc4190c2d0076211842512e210142008419129e0054084801d006e02840b9894b0bce176c078401d8832253c00a805b123626c400e405b8832253c00a822a804f028418b401d925e029418b401580ba246c059814502da06ec03e814b002a252c0a789750aea25bc09f80670132009c0a6823111b22354030811512e60d6400e81b9012e016c31880eb052a152c07e8970803b10dc291863d0039016e2e2861100ee0e6c1d0807303e6133402d83d2812f06fc137895c80c301740b6814280bb06ec4a5814f12ea05b40a5814d00fa051446d80b7012e280c09c81650442251c4b5806106a2089402e4015802a004c4a38139123504fe1918970816705b409f40ab816602ac052896f123627dc49741bb82da06ea050c31b077e25aa04cc0a1016602641c2896e846304244b841fd8f461e4c1f18780837704fc13881ba837b0d64011416784ae06f40b3403386c600cc2ce83bd0a72069c01081fd0781069e29c83b6806716743ea803308e211cc0aac67f02a90546421870081b7054406d82b9055e1c2a0a8c7cb0e520ab43cc4147878214e40a381a702a20eda0a3c3c1092e14e411883b7065209a4181814704e628ca125c3770c3a1f4a0bfc46707f605fc2204247825603a2121c2bb136d07460e880c50eca118c3b341d18ec207443af4241858e0b1435b423989be)) (q (ReplayFast.packedGroup 6 0xde01b8064806700cc03240eb84720192035c06b00c903960f5806481c3070403240df83460192017c02f00c903760ca8064818303040324045808a019206dc21100c903663ea8064805b00b403240d789ba019206ac21900c900ae015806481a7085403240ab89de02aa068c59d00c903362828064816f140403240af89fe0192053c4fd00c9028625f806481370ea40324099874e0192043c3ab00c901ce2888064802f005c526406d846e0292014c02902cd01ae25081f480cb002c032806d00d602ba036c2a7108602da035c2050155019642180b7054e02bc32b800c80a301ac0be4047801601ba01dc0f7009900c62708031149a27a43ea81d90662055201ac051014d005e03b89e8802701c4005c01b0016210c11b400b80160ad415b805910861c12005c0cf00a60adc2af80130232048400b83ef09aa0cec01a840d0d0a1a041ea85a5030615cc2b8808707b20ecc06682b7056a014c06780a103ba1354421868b0d1a1ae412186570dd6056c04180ef03c6079c17482eb02e205bc0d48323001606d40978206806b0cec1f7851d0a8a0f6404d86bc802f033c15b80170a8a152439185fd0e61005e029801302420adc1558017007628f42c180348077014c0098121024a04a4067856d056a0adc34085ff1086001435c852d058e11f437b83a30b5e03a403286ff042a04b40f68098802f0ad415b88430df1004e00980cf00a60ad415b865701ee09341518241053e077425180d1000a1be437586b90a8a0fbc0d887d1067603bc37b8685072a130c0c680e9085201b2009c05304a2033c2b682b50cae0934151829f0926128c00980ab002e000c039803a8027014c32b80f7049a004c15b8241056a034437586b9008e0fcc20780970ded034602980738ada03ac0394013856e033c15a800500261bbc35e81e507e623c4207871b060226a2067c5390406014a066c51f0a3a109a009c4ef0025032e2a0817e8193074c16b8200802702ac0094097897e100402080d480b3025c20180590845030e0f4813301bd01a62d8804c801b030c006401583d201a2004c0090029031e00481fc818b002406b40c38012187a05fc0090e7102ae00480aa817b00243a440bb80121e4205cc0090e7902de00487b0816b002436b40b380122062058c0090e8102be00487da815b00243dc40a780121b42052c0090f31027e0048702812b00243d5408b80121e12044c0090e39020600486f080fb0024394407b80121c92038c0090d7d01be004873280bf00243d14059812e100c26e8a4f080e19cc2458499078209a40bd841f077201641c040558c7e027421240539086013600481f680630d941d48052804b009402a4007866e001a00dc00907f20d0c1a483c30062051c055801a804312e4010401f80de007a021c98513060d6449140098a7a00242bc403f85820b1401f401982be24844be40098086006404b80090e2e210c159877e8087210c004809705520a9c3824019803200242cd809710860cac29e812b0906010c12386570e761bcc523807c8087010c15987b28087072c32b82b30e961e6c3d284cf03be158c19c842908c60f4a00cc009012e1664053873e801300242cc80190c16029200cc32b043a166c2cc800903ca010c1548235025605a426587cf00321f242fd853d10860edc342800505f217241074019858e166c2cc800903ca132c1a4801903f20382021c5990012087438982a702a100661fa83490f89002600c80090b36010c10e87108087166c04f80098256006400482c10099002609580190a8a15842b380e902d21a1c231804300be150c51b857b0916091405681b701ca00fc38386030cc2034c16c83ed01160ff4004870880bf010c07b805f02560064074852f0996151437a828505c2022202fc12b0032013603280e8808704ac00c80e90d0e00d41638064806b1adc32b86ba803300642b38050803300d400c859b0566027c3bc40358032166c2cc80350cae010c02682b30e8901360218545058a0acc51e84d703921a1434185c90b4a18d412f87a7033a1a5c34c824d02561e7c29784b300be116c0268439087606b42a7809503160624143832104f6069416885b50d9a02042b2405f88ae139424d878d026608343664043849a0a5c2a2812b139214fc056848b094e131415d805f085201ec342807108b6010c3f380d90eca077c06184831001010e22b82c9008501ee2a28a3d12621b1412483f30eb5017e3af880703920674164845908ae287403d4035849a00642a2859b0b3210ac2688657006a04ac4e4853f094e131415d820b0d0a120c057807100be1d7a057c42b088a03140e8805f8fca02c43ff403581ee04ac268842b0a8a02bc01a82c7041624ec1a786850d0617242d2863508de1e7c3a2852f0966196c21c848304be26b40cf82870f2a020419c805e815f0acc52540358dca19ac36640198256210c2cd8599015e08d432b80f700320acc3438587058e1b0200cc4ad046a151415987430d960b1402e81c9006a1e2c0ce845b09ca0062057c0af056602ca057c60b015d02ce1548776815f08d4159858705520b1c36440ad85a214fa00ac0ad002a1fcc11387fc815b1b8c0b586e88157025c2cf40a790860acc00240a581420acc35e40a190860012008c0af0021027e04b854b0b3e159c02882a705521bfa04bc593012e) (ReplayFast.packedGroup 5 0x93412a8019001e07b40328185069a066a007c00d003215b4057803304aa003c092802d0536093401e811104f5003e00680af008615b4007802d01c601fa007c00d049a15b425181ef0022050409e8a030836003a008c0e3042e004200cc00d015e010c00c81ed0bfa142a00cc00d049a15b4057801906e200b200cc1b304a200342b68093068e034c01481cf04aa00cc04c834d08f627744fe83b90cf204d400c4043801a15b40f48045054206bc092802c80730b1c027402183e207ec300401d9086014c00e8039008e02940218029002a151416385830d0a008432b80bc8043003404f84b9067200544d6802108520254065805e808f00e402982b300fa003400a854501ee004c2c186830c6a0d3407c80e908b6117c03780c30bfa020406d807a8073003442180d100710076006884301a2007401cc005004b0acc05c401d908600740298043001a005402980251086051401c809f017a017404b80ba8073003400a85450b061a2420586830c6a1a1430e85a500a6009401c809b049a0a1407c845b0566020402382ef045a0374070807b010a0a8a023c081002a00e40b682eb08a6003422d801500f6020c0ab80db040e111c0234051802a1934478893107ae0314059404f80720604009401f80b2007a004c0590011010602c80be807f016416f4039807e010200cc01900ae0bb401c404381ee004a006c00b00a6033c0558657001900564218059002900fe07b803e80830b1c0094029801600a415980888053210c045402380160076028806c802b002c05682b30161003e04c80ea8003014c0008843001e05ec20c83ed02ea004c0b68657019218dc08c8137026a1624020829d01da0efc1388279057605642f28689003a00544a089251322257c4a4898301460c6c0828028802b0c8c00a810b079218b431885d30c22008c046892c8047035c054839f07ae020c02d40159266010c491802312fd003e2b68175009e015400a84ed013a277c11f82a30436035400780e50219015620c81750712093432b806b00ea0a8a00ec997132a249c4a181bd1325000620f809902ea006c06b800100160022000c179005606e404c817500a6266c4cc801d078604ec09a82030cae02441388929076a01544c3898f128a042c051800080cb07540814051856601f2027c49100a20dec06f404187720f14179867a806b013c07380f30772010433a40138016004c05a856d00ca00d2009c2a900250196159807080830bcc1e24025814201040124017802e0192018c03100c903260648064812f025c03240cb81960192077ca2f00c90036277800c804b009403240938126019203bc07700c9))) (q (q (ReplayFast.packedGroup 3 0x124114842906a6002c00a809f017a15140e6402d80360062012c00d0036021c00c8023801a0004212400f8016003c00d801c801f00340bc80d90069002612a80690032002c006803304aa013401d80130cae009400a80690012008c15983f3017224c414286850d121874205800f00e61094116804a804b095402680390029007e00f803f00cd0066005801c801f003404c839500f601f41bc808080130034004803300160092004c00d003600cc007845b04aa002c00a80f90cd22694026801501ee00e4009800900a1003e006800f019a003404c8a44801f003404c8a4504aa003c0264011801a0264510400f81ee) (ReplayFast.packedGroup 2 0xac2c184d5000e1a1405e8037012a10ac010809e802f006c00c8009001a0094050809b00f2210c00780cf0732001401880d9002e01dc0ba849b139a007c09b8026804b00340048843001e033c1cc8005003600a4012802f005a03040008023009a108c04c8107014e02dc047856d07da018403180ef018e)) (q (ReplayFast.packedGroup 1 0x7400180010062027c11780bc8003003400480171086033c00d800b003a000c00280150a8a0294020800f0052000419c8a510022008c00980bb072a) (ReplayFast.packedGroup 0 0xd0012006c42180170016)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15277 : (runProg 6 (evenMask 217) (s15277,get4 s15277 0) p15277).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h64 h78 h86 h91 h96 h106 h107 h112
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u42 := (R u106 Z2136 106)
  have u43 := (R u107 Z2189 107)
  have u108 := (R u112 (R u107 (R u106 Z2269 106) 107) 112)
  have u110 := (R u112 (R u106 (R u78 Z2387 78) 106) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u105 := (R u121 (R u107 (R u106 Z2112 106) 107) 121)
  have good : Claims4 f s15277 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z5828,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1135,(R u112 (R u107 Z2432 107) 112),Z3581⟩,⟨⟨Z289,Z6234,Z289,Z289⟩,(R (R u91 Z1393 91) u123 123),(R u53 Z2724 53),Z3882⟩,⟨⟨(R u4 Z555 4),(R (R Z6674 u108 108) u110 110),(R u4 Z555 4),(R u4 Z555 4)⟩,(R u106 Z1755 106),Z2901,(R Z5085 u86 86)⟩,⟨⟨(R u65 Z849 65),(R Z7719 u110 110),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2009,(R Z3233 u64 64),Z5357⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z5870,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,Z1169,(R u112 (R (R Z2502 u108 108) u110 110) 112),Z3689⟩,⟨⟨Z334,(R Z6334 u110 110),Z334,Z334⟩,(R Z1497 u94 94),(R u117 Z2750 117),Z4304⟩,⟨⟨(R u78 Z628 78),(R Z6835 u110 110),(R u78 Z628 78),(R u78 Z628 78)⟩,(R u4 Z1833 4),(R u57 Z2928 57),(R Z5142 u86 86)⟩,⟨(R Z938 u27 27),(R Z2056 u48 48),Z3318,Z5405⟩⟩,⟨⟨⟨(R u68 Z163 68),Z6022,(R u68 Z163 68),(R u68 Z163 68)⟩,(R Z1233 u96 96),Z2608,Z3756⟩,⟨⟨(R u68 Z372 68),(R Z6430 u108 108),(R u68 Z372 68),(R u68 Z372 68)⟩,(R u32 Z1557 32),(R u117 Z2784 117),Z4921⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),(R Z7026 u64 64),(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,(R u117 Z1903 117),(R u121 (R u106 Z2980 106) 121),(R Z5192 u86 86)⟩,⟨(R u4 Z982 4),(R (R (R u107 (R Z2236 u105 105) 107) u108 108) u123 123),Z3373,Z5536⟩⟩,⟨⟨⟨(R u65 Z206 65),Z6114,(R u65 Z206 65),(R u65 Z206 65)⟩,(R Z1336 u94 94),Z2671,Z3828⟩,⟨⟨(R u106 Z470 106),(R Z6514 u108 108),(R u106 Z470 106),(R u106 Z470 106)⟩,(R u32 (R u30 Z1608 30) 32),(R u117 Z2836 117),Z5010⟩,⟨⟨Z737,(R Z7642 u64 64),Z737,Z737⟩,Z1969,(R u57 (R u53 Z3116 53) 57),Z5300⟩,⟨(R u53 Z1032 53),(R Z2347 u105 105),Z3462,Z5681⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5854,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1151,(R u112 Z2437 112),Z3613⟩,⟨⟨Z304,Z6258,Z304,Z304⟩,(R Z1418 u27 27),(R u53 Z2736 53),Z3886⟩,⟨⟨(R u4 Z564 4),(R Z6694 u110 110),(R u4 Z564 4),(R u4 Z564 4)⟩,(R Z1790 u43 43),Z2906,(R Z5104 u86 86)⟩,⟨⟨Z871,Z7779,Z871,Z871⟩,Z2021,Z3246,Z5365⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z5962,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,Z1179,(R u57 (R u53 Z2512 53) 57),Z3696⟩,⟨⟨(R u4 Z341 4),(R Z6348 u64 64),(R u4 Z341 4),(R u4 Z341 4)⟩,(R u32 (R u30 Z1502 30) 32),(R u53 Z2754 53),Z4408⟩,⟨⟨(R u78 Z633 78),(R Z6882 u64 64),(R u78 Z633 78),(R u78 Z633 78)⟩,(R u68 Z1848 68),(R u121 Z2943 121),(R Z5170 u86 86)⟩,⟨(R u91 Z948 91),(R u112 Z2070 112),Z3333,Z5409⟩⟩,⟨⟨⟨(R u68 Z169 68),Z6042,(R u68 Z169 68),(R u68 Z169 68)⟩,(R u121 Z1270 121),Z2634,Z3778⟩,⟨⟨(R u68 Z379 68),Z6466,(R u68 Z379 68),(R u68 Z379 68)⟩,Z1567,(R u53 Z2807 53),Z4938⟩,⟨⟨Z707,(R Z7162 u64 64),Z707,Z707⟩,(R u117 Z1911 117),(R u57 Z3010 57),Z5206⟩,⟨(R u68 Z999 68),(R (R (R Z2264 u42 42) u43 43) u48 48),Z3382,Z5563⟩⟩,⟨⟨⟨(R u65 Z213 65),Z6142,(R u65 Z213 65),(R u65 Z213 65)⟩,(R Z1340 u94 94),Z2694,Z3858⟩,⟨⟨(R u106 Z482 106),Z6578,(R u106 Z482 106),(R u106 Z482 106)⟩,(R u32 (R u30 Z1618 30) 32),(R u117 Z2846 117),Z5056⟩,⟨⟨Z751,(R Z7666 u64 64),Z751,Z751⟩,(R Z1975 u110 110),(R u121 (R u117 Z3142 117) 121),Z5307⟩,⟨(R u117 Z1064 117),(R (R Z2372 u14 14) u48 48),Z3470,Z5699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5861,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1155,Z2441,Z3635⟩,⟨⟨Z316,Z6294,Z316,Z316⟩,(R u91 Z1429 91),(R u117 Z2740 117),(R Z4188 u86 86)⟩,⟨⟨(R u68 Z580 68),(R Z6789 u110 110),(R u68 Z580 68),(R u68 Z580 68)⟩,(R u107 Z1808 107),Z2910,(R Z5111 u86 86)⟩,⟨⟨Z888,(R Z7822 u64 64),Z888,Z888⟩,Z2027,(R Z3263 u123 123),Z5371⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5978,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,Z1186,(R u121 (R u117 Z2550 117) 121),Z3729⟩,⟨⟨(R u4 Z351 4),Z6374,(R u4 Z351 4),(R u4 Z351 4)⟩,(R u30 Z1509 30),(R u53 Z2759 53),Z4690⟩,⟨⟨Z639,Z6983,Z639,Z639⟩,(R u68 Z1860 68),(R u57 Z2950 57),(R Z5184 u86 86)⟩,⟨Z956,(R u57 Z2100 57),Z3341,Z5413⟩⟩,⟨⟨⟨(R u68 Z173 68),Z6074,(R u68 Z173 68),(R u68 Z173 68)⟩,(R u121 Z1279 121),Z2646,Z3787⟩,⟨⟨(R u1 Z398 1),Z6486,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u91 Z1591 91),(R u53 Z2817 53),Z4950⟩,⟨⟨Z713,(R Z7443 u64 64),Z713,Z713⟩,Z1924,(R Z3074 u64 64),Z5229⟩,⟨(R u68 Z1008 68),Z2299,Z3390,Z5577⟩⟩,⟨⟨⟨(R Z249 u14 14),Z6170,(R Z249 u14 14),(R Z249 u14 14)⟩,(R u91 Z1373 91),Z2709,Z3862⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R Z6628 u64 64),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,(R u1 Z1663 1),Z2878,(R Z5071 u86 86)⟩,⟨⟨(R u32 Z766 32),(R (R Z7681 u64 64) u108 108),(R u32 Z766 32),(R u32 Z766 32)⟩,Z1981,(R u30 Z3177 30),Z5312⟩,⟨(R u30 Z1078 30),Z2416,Z3498,Z5727⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z5866,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,Z1161,(R u112 Z2489 112),Z3651⟩,⟨⟨Z329,Z6314,Z329,Z329⟩,Z1473,(R u117 Z2744 117),Z4299⟩,⟨⟨Z599,(R Z6825 u110 110),Z599,Z599⟩,(R u4 Z1825 4),(R u57 Z2919 57),(R Z5132 u86 86)⟩,⟨⟨(R Z915 u86 86),(R (R Z7847 u64 64) u108 108),(R Z915 u86 86),(R Z915 u86 86)⟩,Z2040,(R u112 Z3302 112),Z5395⟩⟩,⟨⟨⟨(R u4 Z155 4),Z6002,(R u4 Z155 4),(R u4 Z155 4)⟩,Z1218,Z2581,Z3735⟩,⟨⟨(R u68 Z365 68),Z6394,(R u68 Z365 68),(R u68 Z365 68)⟩,(R u30 Z1518 30),(R u53 Z2763 53),(R Z4905 u86 86)⟩,⟨⟨(R u78 Z683 78),Z7003,(R u78 Z683 78),(R u78 Z683 78)⟩,(R u53 Z1879 53),(R u121 (R u106 Z2975 106) 121),(R Z5188 u86 86)⟩,⟨Z970,(R (R (R u106 (R Z2184 u105 105) 106) u108 108) u110 110),Z3355,Z5417⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z6098 u64 64),(R u1 Z180 1),(R u1 Z180 1)⟩,Z1302,(R Z2665 u123 123),Z3806⟩,⟨⟨(R Z436 u105 105),(R Z6491 u64 64),(R Z436 u105 105),(R Z436 u105 105)⟩,(R u91 Z1596 91),(R u53 Z2822 53),Z4978⟩,⟨⟨Z728,(R Z7511 u64 64),Z728,Z728⟩,Z1939,(R Z3100 u123 123),Z5234⟩,⟨(R u68 Z1015 68),Z2321,Z3420,Z5581⟩⟩,⟨⟨⟨(R u78 Z263 78),Z6210,(R u78 Z263 78),(R u78 Z263 78)⟩,(R u91 Z1384 91),Z2715,Z3874⟩,⟨⟨Z546,(R Z6654 u108 108),Z546,Z546⟩,Z1712,(R Z2883 u64 64),(R Z5077 u86 86)⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R Z7704 u64 64),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,Z2003,(R (R Z3207 u94 94) u110 110),Z5336⟩,⟨(R u30 Z1090 30),(R u112 (R u107 Z2428 107) 112),Z3536,Z5747⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z5832,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1137,(R u112 (R u107 Z2433 107) 112),Z3585⟩,⟨⟨Z301,Z6238,Z301,Z301⟩,Z1394,(R u53 Z2725 53),Z3883⟩,⟨⟨(R u4 Z560 4),(R Z6682 u108 108),(R u4 Z560 4),(R u4 Z560 4)⟩,Z1761,Z2902,(R Z5086 u86 86)⟩,⟨⟨(R u65 Z851 65),(R Z7722 u64 64),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2010,(R Z3234 u64 64),Z5360⟩⟩,⟨⟨⟨Z88,Z5872,Z88,Z88⟩,Z1172,(R u112 (R (R Z2503 u108 108) u110 110) 112),Z3690⟩,⟨⟨(R u4 Z335 4),Z6338,(R u4 Z335 4),(R u4 Z335 4)⟩,(R Z1498 u94 94),(R u117 Z2751 117),Z4310⟩,⟨⟨(R u78 Z629 78),(R Z6838 u64 64),(R u78 Z629 78),(R u78 Z629 78)⟩,(R u4 Z1836 4),(R u121 Z2931 121),(R Z5145 u86 86)⟩,⟨Z940,(R u112 Z2058 112),Z3319,Z5406⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z6028 u64 64),(R u68 Z164 68),(R u68 Z164 68)⟩,(R (R Z1234 u86 86) u96 96),Z2611,Z3763⟩,⟨⟨(R u68 Z373 68),Z6442,(R u68 Z373 68),(R u68 Z373 68)⟩,(R u32 Z1561 32),(R u117 Z2785 117),Z4923⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),(R (R Z7030 u64 64) u108 108),(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,(R u117 Z1905 117),(R u121 (R u106 Z2982 106) 121),Z5202⟩,⟨(R u4 Z986 4),(R (R (R u107 (R Z2238 u105 105) 107) u108 108) u123 123),Z3375,Z5538⟩⟩,⟨⟨⟨(R u65 Z207 65),Z6118,(R u65 Z207 65),(R u65 Z207 65)⟩,(R Z1337 u94 94),Z2677,Z3829⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z6518 u110 110),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,(R u32 (R u30 Z1609 30) 32),(R u117 Z2843 117),Z5034⟩,⟨⟨Z740,(R Z7659 u64 64),Z740,Z740⟩,(R Z1971 u110 110),(R u57 (R u53 Z3122 53) 57),Z5302⟩,⟨(R u53 Z1036 53),Z2356,Z3465,Z5693⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5856,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1152,(R u107 Z2438 107),Z3619⟩,⟨⟨Z306,Z6266,Z306,Z306⟩,(R u91 Z1422 91),(R u117 Z2737 117),(R Z4125 u86 86)⟩,⟨⟨(R u4 Z566 4),(R Z6710 u64 64),(R u4 Z566 4),(R u4 Z566 4)⟩,(R u107 Z1799 107),Z2907,(R Z5107 u86 86)⟩,⟨⟨Z877,(R (R Z7790 u64 64) u108 108),Z877,Z877⟩,Z2023,(R Z3258 u123 123),Z5367⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z5966,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,Z1181,(R u57 (R u53 Z2518 53) 57),Z3725⟩,⟨⟨(R u4 Z345 4),Z6350,(R u4 Z345 4),(R u4 Z345 4)⟩,(R u32 (R u30 Z1504 30) 32),(R u53 Z2755 53),Z4510⟩,⟨⟨(R u78 Z634 78),(R Z6883 u64 64),(R u78 Z634 78),(R u78 Z634 78)⟩,(R u68 Z1851 68),(R (R u121 (R Z2945 u105 105) 121) u123 123),(R Z5181 u86 86)⟩,⟨Z950,(R u112 Z2073 112),Z3335,Z5410⟩⟩,⟨⟨⟨(R u68 Z170 68),Z6046,(R u68 Z170 68),(R u68 Z170 68)⟩,(R u121 Z1271 121),Z2635,Z3780⟩,⟨⟨Z387,Z6470,Z387,Z387⟩,Z1568,(R u53 Z2808 53),Z4946⟩,⟨⟨Z710,(R Z7237 u64 64),Z710,Z710⟩,(R u117 Z1913 117),Z3052,Z5207⟩,⟨(R u68 Z1002 68),(R (R Z2266 u42 42) u43 43),Z3384,Z5564⟩⟩,⟨⟨⟨(R u65 Z214 65),Z6146,(R u65 Z214 65),(R u65 Z214 65)⟩,(R u91 Z1368 91),Z2697,Z3859⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R Z6582 u108 108),(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,(R u32 (R u30 Z1620 30) 32),(R u117 Z2847 117),(R Z5057 u86 86)⟩,⟨⟨Z756,(R Z7672 u64 64),Z756,Z756⟩,(R Z1976 u110 110),(R u121 (R u117 Z3148 117) 121),Z5308⟩,⟨(R u117 Z1065 117),(R (R (R Z2374 u14 14) u42 42) u48 48),Z3471,Z5701⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z5862,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,Z1157,(R u107 Z2444 107),Z3637⟩,⟨⟨Z323,Z6298,Z323,Z323⟩,(R u91 Z1430 91),(R u117 Z2741 117),Z4250⟩,⟨⟨(R u68 Z583 68),(R Z6805 u64 64),(R u68 Z583 68),(R u68 Z583 68)⟩,Z1814,Z2911,(R Z5112 u86 86)⟩,⟨⟨(R Z911 u86 86),(R (R Z7826 u64 64) u108 108),(R Z911 u86 86),(R Z911 u86 86)⟩,Z2029,(R u112 Z3293 112),Z5391⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5982,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R u32 Z1191 32),(R u121 (R u117 Z2551 117) 121),Z3730⟩,⟨⟨(R u4 Z352 4),Z6378,(R u4 Z352 4),(R u4 Z352 4)⟩,(R u32 (R u30 Z1511 30) 32),(R u53 Z2760 53),Z4730⟩,⟨⟨Z641,(R Z6991 u64 64),Z641,Z641⟩,(R u68 Z1863 68),(R u57 Z2951 57),(R Z5185 u86 86)⟩,⟨(R u91 Z958 91),(R u57 Z2102 57),Z3351,Z5414⟩⟩,⟨⟨⟨(R u68 Z174 68),Z6078,(R u68 Z174 68),(R u68 Z174 68)⟩,(R u121 Z1280 121),Z2658,Z3789⟩,⟨⟨(R u65 Z415 65),Z6487,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u91 Z1592 91),(R u53 Z2819 53),Z4974⟩,⟨⟨Z716,Z7462,Z716,Z716⟩,Z1933,(R Z3075 u64 64),Z5231⟩,⟨(R u68 Z1010 68),Z2316,Z3413,Z5578⟩⟩,⟨⟨⟨(R Z250 u14 14),Z6174,(R Z250 u14 14),(R Z250 u14 14)⟩,(R u91 Z1375 91),Z2710,Z3866⟩,⟨⟨(R u107 (R u91 Z529 91) 107),(R Z6634 u108 108),(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,(R u65 Z1689 65),(R Z2880 u64 64),(R Z5072 u86 86)⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R (R Z7684 u64 64) u110 110),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,Z1984,(R u30 Z3178 30),Z5329⟩,⟨(R u30 Z1084 30),Z2417,Z3501,Z5730⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z5867,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,Z1163,(R u112 Z2490 112),Z3682⟩,⟨⟨Z330,Z6322,Z330,Z330⟩,Z1487,(R u117 Z2745 117),Z4301⟩,⟨⟨Z615,(R Z6828 u64 64),Z615,Z615⟩,(R u4 Z1827 4),(R u57 Z2920 57),(R Z5135 u86 86)⟩,⟨⟨(R Z916 u86 86),(R (R Z7850 u64 64) u110 110),(R Z916 u86 86),(R Z916 u86 86)⟩,(R Z2052 u48 48),(R u112 Z3304 112),Z5396⟩⟩,⟨⟨⟨(R u4 Z158 4),Z6006,(R u4 Z158 4),(R u4 Z158 4)⟩,(R (R Z1229 u86 86) u96 96),Z2582,Z3743⟩,⟨⟨(R u68 Z366 68),Z6402,(R u68 Z366 68),(R u68 Z366 68)⟩,Z1553,(R u117 Z2780 117),(R Z4907 u86 86)⟩,⟨⟨(R u78 Z689 78),(R Z7004 u108 108),(R u78 Z689 78),(R u78 Z689 78)⟩,(R u53 Z1885 53),(R u121 Z2977 121),(R Z5189 u86 86)⟩,⟨(R u4 Z973 4),(R (R (R u106 (R Z2185 u105 105) 106) u108 108) u110 110),Z3357,Z5526⟩⟩,⟨⟨⟨(R u1 Z182 1),(R Z6100 u64 64),(R u1 Z182 1),(R u1 Z182 1)⟩,(R u30 Z1305 30),Z2666,Z3823⟩,⟨⟨Z440,(R Z6492 u64 64),Z440,Z440⟩,(R u91 Z1597 91),(R u117 Z2833 117),Z4996⟩,⟨⟨Z729,(R Z7565 u64 64),Z729,Z729⟩,Z1942,(R (R Z3101 u108 108) u123 123),Z5288⟩,⟨(R u68 Z1016 68),(R (R Z2342 u105 105) u110 110),Z3422,Z5582⟩⟩,⟨⟨⟨(R u78 Z269 78),(R Z6214 u108 108),(R u78 Z269 78),(R u78 Z269 78)⟩,(R (R u91 Z1389 91) u123 123),Z2716,Z3875⟩,⟨⟨(R u4 Z548 4),Z6666,(R u4 Z548 4),(R u4 Z548 4)⟩,(R Z1734 u42 42),Z2890,(R Z5080 u86 86)⟩,⟨⟨(R u112 (R u78 Z799 78) 112),Z7706,(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,Z2004,(R (R Z3209 u94 94) u110 110),Z5337⟩,⟨(R u30 Z1091 30),(R u112 Z2429 112),Z3538,Z5750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5837,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1146,(R u112 (R u107 Z2434 107) 112),Z3586⟩,⟨⟨Z302,Z6246,Z302,Z302⟩,(R u32 Z1407 32),(R u53 Z2729 53),Z3884⟩,⟨⟨(R u4 Z561 4),(R (R Z6686 u64 64) u108 108),(R u4 Z561 4),(R u4 Z561 4)⟩,Z1765,Z2903,(R Z5087 u86 86)⟩,⟨⟨Z859,(R (R Z7729 u64 64) u110 110),Z859,Z859⟩,Z2012,(R Z3235 u64 64),Z5361⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z5954,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,Z1177,(R u112 (R (R Z2506 u108 108) u110 110) 112),Z3691⟩,⟨⟨(R u4 Z339 4),Z6342,(R u4 Z339 4),(R u4 Z339 4)⟩,Z1499,(R u117 Z2752 117),Z4312⟩,⟨⟨(R u78 Z631 78),(R Z6873 u64 64),(R u78 Z631 78),(R u78 Z631 78)⟩,(R u4 Z1837 4),(R u121 Z2932 121),(R Z5146 u86 86)⟩,⟨(R Z941 u27 27),Z2059,Z3324,Z5407⟩⟩,⟨⟨⟨(R u68 Z166 68),Z6034,(R u68 Z166 68),(R u68 Z166 68)⟩,(R u121 (R u91 Z1265 91) 121),Z2613,Z3775⟩,⟨⟨(R u68 Z377 68),Z6450,(R u68 Z377 68),(R u68 Z377 68)⟩,(R u32 Z1562 32),(R u117 Z2787 117),Z4933⟩,⟨⟨Z705,(R Z7035 u64 64),Z705,Z705⟩,(R u117 Z1907 117),(R u57 Z3000 57),Z5204⟩,⟨(R u4 Z989 4),(R (R (R u107 (R Z2239 u105 105) 107) u108 108) u123 123),Z3376,Z5539⟩⟩,⟨⟨⟨(R u65 Z208 65),Z6126,(R u65 Z208 65),(R u65 Z208 65)⟩,Z1338,Z2684,Z3830⟩,⟨⟨(R u106 Z476 106),Z6526,(R u106 Z476 106),(R u106 Z476 106)⟩,(R u32 Z1611 32),(R u117 Z2844 117),Z5043⟩,⟨⟨Z746,Z7661,Z746,Z746⟩,(R Z1972 u110 110),(R u57 (R u53 Z3123 53) 57),Z5303⟩,⟨(R u53 Z1038 53),(R (R (R Z2370 u14 14) u42 42) u48 48),Z3467,Z5694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5857,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1153,(R u107 Z2439 107),Z3620⟩,⟨⟨Z307,Z6270,Z307,Z307⟩,(R u91 Z1423 91),(R u117 Z2738 117),(R Z4127 u86 86)⟩,⟨⟨(R u68 Z574 68),Z6785,(R u68 Z574 68),(R u68 Z574 68)⟩,(R u107 Z1802 107),Z2908,(R Z5109 u86 86)⟩,⟨⟨Z882,(R Z7796 u64 64),Z882,Z882⟩,Z2025,(R Z3259 u123 123),Z5369⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5970,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,Z1182,(R u121 (R u117 Z2538 117) 121),Z3726⟩,⟨⟨(R u4 Z346 4),Z6354,(R u4 Z346 4),(R u4 Z346 4)⟩,(R u30 Z1505 30),(R u53 Z2757 53),Z4536⟩,⟨⟨(R u78 Z635 78),(R Z6900 u64 64),(R u78 Z635 78),(R u78 Z635 78)⟩,(R u68 Z1854 68),(R u57 Z2947 57),(R Z5182 u86 86)⟩,⟨(R u91 Z952 91),(R u112 Z2076 112),Z3337,Z5411⟩⟩,⟨⟨⟨(R u68 Z171 68),Z6058,(R u68 Z171 68),(R u68 Z171 68)⟩,(R u121 (R u91 Z1274 91) 121),Z2636,Z3784⟩,⟨⟨(R u1 Z389 1),(R Z6474 u108 108),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1573,(R u53 Z2809 53),Z4948⟩,⟨⟨Z711,(R Z7342 u64 64),Z711,Z711⟩,(R u117 Z1914 117),Z3072,Z5224⟩,⟨(R u68 Z1004 68),(R (R Z2267 u43 43) u48 48),Z3385,Z5572⟩⟩,⟨⟨⟨Z225,(R Z6154 u110 110),Z225,Z225⟩,(R u91 Z1370 91),Z2699,Z3860⟩,⟨⟨Z493,(R Z6586 u110 110),Z493,Z493⟩,(R u32 Z1623 32),(R u117 Z2848 117),(R Z5059 u86 86)⟩,⟨⟨Z758,(R Z7674 u110 110),Z758,Z758⟩,Z1977,(R u121 (R u117 Z3149 117) 121),Z5309⟩,⟨(R u117 Z1067 117),Z2401,Z3472,Z5702⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z5863,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,Z1158,(R u107 Z2446 107),Z3641⟩,⟨⟨Z327,Z6302,Z327,Z327⟩,(R Z1446 u96 96),(R u117 Z2742 117),Z4252⟩,⟨⟨(R u68 Z586 68),Z6821,(R u68 Z586 68),(R u68 Z586 68)⟩,Z1818,(R u57 Z2914 57),(R Z5113 u86 86)⟩,⟨⟨(R Z913 u86 86),(R (R Z7836 u64 64) u108 108),(R Z913 u86 86),(R Z913 u86 86)⟩,Z2030,(R u112 Z3296 112),Z5393⟩⟩,⟨⟨⟨(R u4 Z152 4),Z5986,(R u4 Z152 4),(R u4 Z152 4)⟩,(R u32 Z1197 32),Z2560,Z3732⟩,⟨⟨(R u4 Z353 4),(R Z6382 u108 108),(R u4 Z353 4),(R u4 Z353 4)⟩,(R u32 (R u30 Z1513 30) 32),(R u53 Z2761 53),Z4732⟩,⟨⟨(R u78 Z679 78),Z7001,(R u78 Z679 78),(R u78 Z679 78)⟩,Z1871,(R u57 Z2955 57),(R Z5186 u86 86)⟩,⟨(R u91 Z961 91),(R u106 Z2182 106),Z3352,Z5415⟩⟩,⟨⟨⟨Z175,(R Z6082 u108 108),Z175,Z175⟩,Z1288,(R Z2660 u123 123),Z3801⟩,⟨⟨(R u65 Z418 65),(R Z6489 u64 64),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1593,(R u53 Z2820 53),Z4975⟩,⟨⟨Z720,(R Z7464 u110 110),Z720,Z720⟩,Z1935,Z3096,Z5232⟩,⟨(R u68 Z1012 68),Z2318,Z3415,Z5579⟩⟩,⟨⟨⟨(R Z253 u14 14),Z6182,(R Z253 u14 14),(R Z253 u14 14)⟩,(R u91 Z1379 91),Z2713,Z3868⟩,⟨⟨(R u107 (R u91 Z535 91) 107),Z6646,(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,(R u65 Z1698 65),(R Z2881 u64 64),(R Z5074 u86 86)⟩,⟨⟨(R u112 (R u78 Z788 78) 112),(R Z7686 u64 64),(R u112 (R u78 Z788 78) 112),(R u112 (R u78 Z788 78) 112)⟩,Z1998,(R Z3179 u64 64),Z5332⟩,⟨(R u30 Z1087 30),Z2421,Z3505,Z5741⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z5868,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,Z1164,(R u112 Z2500 112),Z3684⟩,⟨⟨Z332,Z6326,Z332,Z332⟩,(R Z1495 u94 94),(R u117 Z2747 117),Z4302⟩,⟨⟨(R Z622 u14 14),Z6831,(R Z622 u14 14),(R Z622 u14 14)⟩,(R u4 Z1828 4),(R u57 Z2921 57),(R Z5136 u86 86)⟩,⟨⟨Z917,(R (R Z7851 u64 64) u110 110),Z917,Z917⟩,Z2053,(R u112 Z3307 112),Z5403⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z6010 u108 108),(R u68 Z160 68),(R u68 Z160 68)⟩,(R (R Z1230 u86 86) u96 96),Z2585,Z3745⟩,⟨⟨(R u68 Z367 68),Z6406,(R u68 Z367 68),(R u68 Z367 68)⟩,(R u32 Z1555 32),(R u117 Z2781 117),(R Z4918 u86 86)⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),Z7006,(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,(R u53 Z1888 53),(R u121 (R u106 Z2978 106) 121),(R Z5190 u86 86)⟩,⟨(R u4 Z978 4),(R (R u106 (R Z2186 u105 105) 106) u108 108),Z3359,Z5529⟩⟩,⟨⟨⟨(R u1 Z186 1),Z6102,(R u1 Z186 1),(R u1 Z186 1)⟩,Z1328,Z2667,Z3826⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z6506,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,(R u91 Z1598 91),(R u117 Z2834 117),Z5004⟩,⟨⟨Z732,(R Z7577 u64 64),Z732,Z732⟩,Z1957,(R (R Z3102 u108 108) u123 123),Z5298⟩,⟨Z1023,(R (R Z2344 u105 105) u110 110),Z3425,Z5583⟩⟩,⟨⟨⟨(R Z277 u86 86),(R Z6218 u110 110),(R Z277 u86 86),(R Z277 u86 86)⟩,(R (R u91 Z1390 91) u123 123),Z2717,Z3880⟩,⟨⟨(R u4 Z551 4),(R Z6670 u64 64),(R u4 Z551 4),(R u4 Z551 4)⟩,(R u106 Z1743 106),Z2895,(R Z5082 u86 86)⟩,⟨⟨(R u1 Z814 1),(R Z7708 u110 110),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2007,Z3211,Z5338⟩,⟨(R u30 Z1093 30),(R u112 Z2430 112),Z3539,Z5752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z5853,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1150,(R u112 Z2435 112),Z3591⟩,⟨⟨Z303,Z6250,Z303,Z303⟩,(R u32 Z1413 32),(R u53 Z2735 53),Z3885⟩,⟨⟨(R u4 Z563 4),(R (R Z6688 u64 64) u108 108),(R u4 Z563 4),(R u4 Z563 4)⟩,(R Z1789 u43 43),Z2904,(R Z5103 u86 86)⟩,⟨⟨Z864,(R Z7731 u64 64),Z864,Z864⟩,Z2018,Z3237,Z5362⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z5958,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,Z1178,Z2507,Z3692⟩,⟨⟨(R u4 Z340 4),(R Z6346 u64 64),(R u4 Z340 4),(R u4 Z340 4)⟩,(R u32 (R u30 Z1501 30) 32),Z2753,Z4406⟩,⟨⟨(R u78 Z632 78),(R (R Z6877 u64 64) u108 108),(R u78 Z632 78),(R u78 Z632 78)⟩,(R u4 Z1838 4),(R u121 Z2934 121),(R Z5167 u86 86)⟩,⟨(R Z942 u27 27),(R u112 Z2064 112),Z3331,Z5408⟩⟩,⟨⟨⟨(R u68 Z168 68),Z6038,(R u68 Z168 68),(R u68 Z168 68)⟩,(R u121 Z1268 121),Z2623,Z3776⟩,⟨⟨(R u68 Z378 68),Z6462,(R u68 Z378 68),(R u68 Z378 68)⟩,(R u32 Z1563 32),Z2806,Z4936⟩,⟨⟨Z706,(R Z7117 u64 64),Z706,Z706⟩,(R u117 Z1909 117),(R u57 Z3001 57),Z5205⟩,⟨(R u4 Z990 4),(R (R u107 (R Z2241 u105 105) 107) u123 123),Z3380,Z5540⟩⟩,⟨⟨⟨(R u65 Z212 65),Z6134,(R u65 Z212 65),(R u65 Z212 65)⟩,(R Z1339 u94 94),Z2693,Z3854⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z6530 u64 64),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,(R u32 (R u30 Z1617 30) 32),(R u117 Z2845 117),Z5051⟩,⟨⟨Z749,(R Z7663 u110 110),Z749,Z749⟩,(R Z1974 u110 110),(R u121 (R u117 Z3136 117) 121),Z5304⟩,⟨(R u53 Z1039 53),(R (R (R Z2371 u14 14) u42 42) u48 48),Z3469,Z5698⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5859,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1154,(R u107 Z2440 107),Z3633⟩,⟨⟨Z310,Z6286,Z310,Z310⟩,(R u91 Z1424 91),(R u117 Z2739 117),(R Z4186 u86 86)⟩,⟨⟨(R u68 Z577 68),Z6787,(R u68 Z577 68),(R u68 Z577 68)⟩,(R u107 Z1805 107),Z2909,(R Z5110 u86 86)⟩,⟨⟨Z885,(R Z7816 u64 64),Z885,Z885⟩,Z2026,(R Z3260 u123 123),Z5370⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5974,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R u32 Z1184 32),(R u121 (R u117 Z2544 117) 121),Z3727⟩,⟨⟨(R u4 Z347 4),Z6358,(R u4 Z347 4),(R u4 Z347 4)⟩,(R u30 Z1507 30),(R u53 Z2758 53),Z4646⟩,⟨⟨Z637,(R Z6981 u64 64),Z637,Z637⟩,(R u68 Z1857 68),(R u57 Z2948 57),(R Z5183 u86 86)⟩,⟨(R u91 Z954 91),Z2079,Z3339,Z5412⟩⟩,⟨⟨⟨(R u68 Z172 68),Z6066,(R u68 Z172 68),(R u68 Z172 68)⟩,(R u121 (R u91 Z1277 91) 121),Z2639,Z3786⟩,⟨⟨(R u1 Z392 1),(R Z6478 u110 110),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u91 Z1590 91),(R u53 Z2810 53),Z4949⟩,⟨⟨Z712,(R Z7433 u64 64),Z712,Z712⟩,(R u117 Z1917 117),(R Z3073 u64 64),Z5227⟩,⟨(R u68 Z1006 68),(R (R Z2268 u42 42) u48 48),Z3388,Z5574⟩⟩,⟨⟨⟨Z228,Z6162,Z228,Z228⟩,(R u91 Z1372 91),Z2703,Z3861⟩,⟨⟨(R Z514 u27 27),Z6594,(R Z514 u27 27),(R Z514 u27 27)⟩,(R (R u32 Z1631 32) u64 64),Z2859,(R Z5070 u86 86)⟩,⟨⟨(R u32 Z764 32),(R Z7677 u64 64),(R u32 Z764 32),(R u32 Z764 32)⟩,Z1978,Z3158,Z5310⟩,⟨(R u117 Z1069 117),Z2415,Z3493,Z5726⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z5865,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,Z1160,(R u112 Z2488 112),Z3642⟩,⟨⟨Z328,Z6306,Z328,Z328⟩,Z1447,(R u117 Z2743 117),Z4297⟩,⟨⟨(R u68 Z589 68),Z6823,(R u68 Z589 68),(R u68 Z589 68)⟩,(R u4 Z1822 4),(R u57 Z2917 57),(R Z5114 u86 86)⟩,⟨⟨Z914,(R (R (R Z7845 u64 64) u108 108) u110 110),Z914,Z914⟩,Z2033,(R u112 Z3298 112),Z5394⟩⟩,⟨⟨⟨(R u4 Z154 4),Z5994,(R u4 Z154 4),(R u4 Z154 4)⟩,Z1215,Z2576,Z3733⟩,⟨⟨(R u68 Z361 68),(R Z6386 u110 110),(R u68 Z361 68),(R u68 Z361 68)⟩,(R u32 (R u30 Z1515 30) 32),(R u53 Z2762 53),(R Z4904 u86 86)⟩,⟨⟨(R u78 Z680 78),Z7002,(R u78 Z680 78),(R u78 Z680 78)⟩,(R u53 Z1874 53),(R u121 Z2974 121),(R Z5187 u86 86)⟩,⟨Z966,(R (R (R u106 (R Z2183 u105 105) 106) u108 108) u110 110),Z3353,Z5416⟩⟩,⟨⟨⟨(R u1 Z176 1),Z6094,(R u1 Z176 1),(R u1 Z176 1)⟩,(R u30 Z1300 30),(R Z2661 u123 123),Z3803⟩,⟨⟨(R u65 Z424 65),(R Z6490 u64 64),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1595,(R u53 Z2821 53),Z4977⟩,⟨⟨Z721,(R Z7475 u110 110),Z721,Z721⟩,Z1937,(R (R Z3099 u108 108) u123 123),Z5233⟩,⟨(R u68 Z1013 68),Z2319,Z3417,Z5580⟩⟩,⟨⟨⟨(R Z254 u14 14),Z6206,(R Z254 u14 14),(R Z254 u14 14)⟩,(R u91 Z1381 91),Z2714,Z3873⟩,⟨⟨(R u107 (R u91 Z538 91) 107),(R Z6652 u64 64),(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,(R Z1706 u105 105),Z2882,(R Z5076 u86 86)⟩,⟨⟨(R u112 Z791 112),(R Z7687 u64 64),(R u112 Z791 112),(R u112 Z791 112)⟩,Z2001,(R Z3205 u110 110),Z5334⟩,⟨Z1088,(R (R Z2424 u43 43) u48 48),Z3506,Z5745⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5869,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,Z1165,(R u112 (R (R Z2501 u108 108) u110 110) 112),Z3686⟩,⟨⟨Z333,(R Z6330 u108 108),Z333,Z333⟩,(R Z1496 u94 94),(R u117 Z2748 117),Z4303⟩,⟨⟨(R Z623 u14 14),Z6833,(R Z623 u14 14),(R Z623 u14 14)⟩,(R u4 Z1831 4),(R u57 Z2926 57),(R Z5137 u86 86)⟩,⟨Z924,(R Z2055 u48 48),(R Z3312 u96 96),Z5404⟩⟩,⟨⟨⟨(R u68 Z162 68),Z6018,(R u68 Z162 68),(R u68 Z162 68)⟩,(R (R Z1232 u86 86) u96 96),Z2598,Z3750⟩,⟨⟨(R u68 Z371 68),Z6426,(R u68 Z371 68),(R u68 Z371 68)⟩,(R u32 Z1556 32),(R u117 Z2782 117),(R Z4919 u86 86)⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),Z7007,(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,(R u117 Z1900 117),(R u121 Z2979 121),(R Z5191 u86 86)⟩,⟨(R u4 Z980 4),(R u107 Z2233 107),Z3372,Z5534⟩⟩,⟨⟨⟨(R u65 Z202 65),Z6106,(R u65 Z202 65),(R u65 Z202 65)⟩,(R Z1335 u94 94),Z2668,Z3827⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z6510,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,(R Z1603 u96 96),(R u117 Z2835 117),Z5007⟩,⟨⟨Z733,(R Z7622 u64 64),Z733,Z733⟩,Z1963,(R u57 (R u53 Z3110 53) 57),Z5299⟩,⟨(R u53 Z1027 53),(R (R Z2346 u105 105) u110 110),Z3441,Z5586⟩⟩,⟨⟨⟨Z281,Z6226,Z281,Z281⟩,(R (R u91 Z1391 91) u123 123),Z2718,Z3881⟩,⟨⟨(R u4 Z554 4),(R Z6672 u64 64),(R u4 Z554 4),(R u4 Z554 4)⟩,(R u106 Z1749 106),Z2896,(R Z5084 u86 86)⟩,⟨⟨(R u65 Z840 65),(R Z7717 u64 64),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2008,(R Z3232 u64 64),Z5339⟩,⟨Z1129,(R u112 Z2431 112),Z3540,Z5824⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15277 ok15277)
