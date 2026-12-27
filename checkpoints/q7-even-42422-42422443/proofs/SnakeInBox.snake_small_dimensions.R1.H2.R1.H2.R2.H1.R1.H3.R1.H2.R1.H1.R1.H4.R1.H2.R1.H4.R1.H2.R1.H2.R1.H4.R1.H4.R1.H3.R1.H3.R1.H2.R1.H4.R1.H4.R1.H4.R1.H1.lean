import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1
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
private def s38621 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277139) (lf 1153035863748902932) (lf 90117)) (node (lf 100617059377319) (lf 1144034161046044762) (lf 999907980068044838) (lf 100617059377319)) (node (lf 1663171) (lf 981896874993221690) (lf 1663171) (lf 1663171)) (node (lf 811083) (lf 124809469476926) (lf 811083) (lf 811083))) (node (node (lf 1646725) (lf 3506557) (lf 7674701301061115166742) (lf 1646725)) (node (lf 97318524510351) (lf 100059450884140) (lf 1153029269497610302) (lf 97318524510351)) (node (lf 16174948557) (lf 8486529212276024311894) (lf 16174948557) (lf 16174948557)) (node (lf 132507057660081) (lf 7010438364923710062604) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1812111379) (lf 1144009971319816199) (lf 8560172040397571784730) (lf 1812111379)) (node (lf 105015642742935) (lf 8855256906177794457646) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571270) (lf 1044959917515800588) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13872496543863466164312) (lf 7305586271203111387150) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1269909) (lf 119855827861562) (lf 1153029267484344352) (lf 1269909)) (node (lf 5033746499) (lf 1080983764853276724) (lf 5033746499) (lf 5033746499)) (node (lf 107598678076773038304280644) (lf 138003608715290) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277077) (lf 1153035863346249742) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597573) (lf 3408225) (lf 8117261029244364079126) (lf 1597573)) (node (lf 3288670245) (lf 1144039658134208519) (lf 8117396151526836600880) (lf 3288670245)) (node (lf 100344827939109294114947084) (lf 1080983764853276730) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056363) (lf 1022438074980466758) (lf 2056363) (lf 2056363))) (node (node (lf 13624254603) (lf 8925954092) (lf 8117504223624242528278) (lf 13624254603)) (node (lf 1450033) (lf 8053538860) (lf 1153049060707205182) (lf 1450033)) (node (lf 1728659) (lf 1026940570130219098) (lf 1728659) (lf 1728659)) (node (lf 974899) (lf 7674566187574735667212) (lf 974899) (lf 974899))) (node (node (lf 1243006692703223812) (lf 126452897726516) (lf 140752387784730) (lf 1243006692703223812)) (node (lf 11511308765289750265880) (lf 8855401021365870575662) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1794139) (lf 124809469083662) (lf 1794139) (lf 1794139)) (node (lf 1711436586065690716) (lf 1153006176531857422) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 2214813719) (lf 139646903238714) (lf 8560280130087163756576) (lf 2214813719)) (node (lf 125907840311491) (lf 8322482228) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563847118798886) (lf 140752723378208) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227943) (lf 8117243013746342936596) (lf 3227943) (lf 3227943)))) (node (node (node (lf 565253) (lf 3342697) (lf 1153009475603660822) (lf 565253)) (node (lf 8560118009301034123428) (lf 1144046255673950320) (lf 1153030368069730352) (lf 8560118009301034123428)) (node (lf 8117504253868195217548) (lf 8322482234) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676941) (lf 124809469689944) (lf 15906676941) (lf 15906676941))) (node (node (lf 1171471) (lf 8926494764) (lf 7010483408616565243930) (lf 1171471)) (node (lf 1080961229026295952) (lf 1035947767908483116) (lf 1044957172629045318) (lf 1080961229026295952)) (node (lf 16443449493) (lf 1080989263216902244) (lf 16443449493) (lf 16443449493)) (node (lf 1859795) (lf 8560117989505461846028) (lf 1859795) (lf 1859795))) (node (node (lf 963870386017198214) (lf 918834388602028086) (lf 7674593220167616217120) (lf 963870386017198214)) (node (lf 8523341883) (lf 9372026949020989390894) (lf 8523341883) (lf 8523341883)) (node (lf 1810525) (lf 124809469132820) (lf 1810525) (lf 1810525)) (node (lf 9445881521099734106302) (lf 7674584203072756809742) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1319065) (lf 112159246712908) (lf 7674701308757696561188) (lf 1319065)) (node (lf 127008023044291) (lf 8855355989767643299894) (lf 127008023044291) (lf 127008023044291)) (node (lf 66528037642343) (lf 1022421580158320678) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359031) (lf 999887088138846228) (lf 3359031) (lf 3359031)))) (node (node (node (lf 335879) (lf 3506547) (lf 6789194535126662774806) (lf 335879)) (node (lf 11068532857727317475340) (lf 1026916379263352876) (lf 1153025970560024632) (lf 11068532857727317475340)) (node (lf 16040845455) (lf 1026932873280389196) (lf 16040845455) (lf 16040845455)) (node (lf 2089199) (lf 140754334580840) (lf 2089199) (lf 2089199))) (node (node (lf 5435957261) (lf 981880385204600878) (lf 7010555466210603302938) (lf 5435957261)) (node (lf 34638441930775) (lf 1144046255204073516) (lf 1153049062452035672) (lf 34638441930775)) (node (lf 103367511405016791359471638) (lf 1022398488668962828) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8121147447) (lf 5534689832924518449166) (lf 8121147447) (lf 8121147447))) (node (node (lf 14563877015) (lf 100064618807350) (lf 7674674284960909033504) (lf 14563877015)) (node (lf 17248542905) (lf 8053538868) (lf 17248542905) (lf 17248542905)) (node (lf 6241787937) (lf 138003608682518) (lf 6241787937) (lf 6241787937)) (node (lf 3260681) (lf 8560117990604973473806) (lf 3260681) (lf 3260681))) (node (node (lf 88255274414894044227608580) (lf 117656804884566) (lf 1153042461892509732) (lf 88255274414894044227608580)) (node (lf 14564270279) (lf 8486529194683838267446) (lf 14564270279) (lf 14564270279)) (node (lf 132506789404841) (lf 1044959919931719728) (lf 132506789404841) (lf 132506789404841)) (node (lf 3350935) (lf 7969822183543728963604) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155655) (lf 3473751) (lf 1153042460818767892) (lf 155655)) (node (lf 127005875298467) (lf 1035953267547095140) (lf 8560226090190170095654) (lf 127005875298467)) (node (lf 14698504331) (lf 112158239719482) (lf 14698504331) (lf 14698504331)) (node (lf 1958125) (lf 140752723623998) (lf 1958125) (lf 1958125))) (node (node (lf 1384601) (lf 3408255) (lf 8560145016600784257046) (lf 1384601)) (node (lf 131403519221903) (lf 1026920777309929516) (lf 8117504245614475083838) (lf 131403519221903)) (node (lf 132505178579089) (lf 8855473100950141190230) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419117745) (lf 1153003977374351372) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 5570256915) (lf 100064618266676) (lf 999907979262738458) (lf 5570256915)) (node (lf 9076653869361651925158) (lf 918829986595946542) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061472918) (lf 1022399588314824718) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13872496543862660726840) (lf 999881590177972238) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1810587) (lf 126452763508794) (lf 8560181050895361425440) (lf 1810587)) (node (lf 14161584323) (lf 1035953265466703924) (lf 14161584323) (lf 14161584323)) (node (lf 130307766132901) (lf 1022408385615937568) (lf 130307766132901) (lf 130307766132901)) (node (lf 3211543) (lf 999920073085517838) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597575) (lf 3375461) (lf 6051252714582900473878) (lf 1597575)) (node (lf 7046832169) (lf 126452763656294) (lf 7969849220534656024624) (lf 7046832169)) (node (lf 114912724082829) (lf 1035953265466703930) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194661) (lf 140752723689542) (lf 7584194661) (lf 7584194661))) (node (node (lf 11476885643) (lf 117656670355500) (lf 8117540252421261557782) (lf 11476885643)) (node (lf 62125695688721) (lf 981896874993221676) (lf 1153042464039993412) (lf 62125695688721)) (node (lf 14698569923) (lf 1035947769384976474) (lf 14698569923) (lf 14698569923)) (node (lf 111830139851395718072385586) (lf 8560009903114404757516) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1220755) (lf 9060679732) (lf 7010501426313609642016) (lf 1220755)) (node (lf 101717040758936) (lf 981880384332185646) (lf 101717040758936) (lf 101717040758936)) (node (lf 12765696388745191309338) (lf 1022399588717477908) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 14093884496544902529086) (lf 6789122473134578204686) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 4228128791) (lf 981896878013235276) (lf 1153049058693939232) (lf 4228128791)) (node (lf 15369609413) (lf 963870381587251254) (lf 15369609413) (lf 15369609413)) (node (lf 131407143297191) (lf 1022418281489170468) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457325) (lf 5903651739295679725588) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1613957) (lf 3506539) (lf 8117306065240637866006) (lf 1613957)) (node (lf 3959791659) (lf 8926494840) (lf 8560226095687728234544) (lf 3959791659)) (node (lf 8707854109071898083468) (lf 8855401037858544992332) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523751535) (lf 140754334449752) (lf 8523751535) (lf 8523751535))) (node (node (lf 96216999387275) (lf 139647037456428) (lf 8117288053041151606810) (lf 96216999387275)) (node (lf 3959873587) (lf 1144034160575987756) (lf 8560262142076933308496) (lf 3959873587)) (node (lf 16443285653) (lf 1144039658134405220) (lf 16443285653) (lf 16443285653)) (node (lf 2007157) (lf 7674728317161321299980) (lf 2007157) (lf 2007157))) (node (node (lf 2214797335) (lf 1026920779524898870) (lf 6789194540624220913696) (lf 2214797335)) (node (lf 8523341871) (lf 100059450884148) (lf 8523341871) (lf 8523341871)) (node (lf 8389369933) (lf 1022401787874983958) (lf 8389369933) (lf 8389369933)) (node (lf 17249067249) (lf 1153012773601722382) (lf 17249067249) (lf 17249067249))) (node (node (lf 11208532131) (lf 1144026464598868044) (lf 7674728330355460833316) (lf 11208532131)) (node (lf 4899528773) (lf 8412679167994082541622) (lf 4899528773) (lf 4899528773)) (node (lf 66527500754985) (lf 1022435873809694758) (lf 66527500754985) (lf 66527500754985)) (node (lf 3522871) (lf 6789140490831622602772) (lf 3522871) (lf 3522871)))) (node (node (node (lf 598033) (lf 3424633) (lf 8117360108436166410262) (lf 598033)) (node (lf 26941189349391) (lf 1144009971319816236) (lf 1153030368606601272) (lf 26941189349391)) (node (lf 1071978771065159822) (lf 1035940072803582028) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 62129856913457) (lf 6493893502061884063756) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9731956877) (lf 1026916381612605486) (lf 1153018271965249562) (lf 9731956877)) (node (lf 93696104730989123407855654) (lf 819750793317351470) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441748119) (lf 1022407284762116108) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798679) (lf 7010429358823966933006) (lf 7986798679) (lf 7986798679))) (node (node (lf 1269787) (lf 1144014369366392837) (lf 8560118000500578123808) (lf 1269787)) (node (lf 1515697) (lf 981896874993221684) (lf 1515697) (lf 1515697)) (node (lf 193520221159456) (lf 1022405086678351898) (lf 193520221159456) (lf 193520221159456)) (node (lf 3195149) (lf 8117423154432903200782) (lf 3195149) (lf 3195149))) (node (node (lf 1026913085091496068) (lf 1035947767908483077) (lf 8560081975002093977638) (lf 1026913085091496068)) (node (lf 15638012101) (lf 9371972910223507357750) (lf 15638012101) (lf 15638012101)) (node (lf 1080992019110461608) (lf 1022424879901212728) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3260741) (lf 8117423157731438084116) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 286731) (lf 3359067) (lf 6051225692985136201750) (lf 286731)) (node (lf 8486322021408760414342) (lf 1080989263955099748) (lf 999920074696130598) (lf 8486322021408760414342)) (node (lf 51132458688581) (lf 1026938369496236090) (lf 51132458688581) (lf 51132458688581)) (node (lf 1941675) (lf 1022435875822960708) (lf 1941675) (lf 1941675))) (node (node (lf 1138699) (lf 3539327) (lf 999906879482658838) (lf 1138699)) (node (lf 105015105872015) (lf 100063880069164) (lf 8117540274411494113342) (lf 105015105872015)) (node (lf 5839151171) (lf 1080981566367072342) (lf 5839151171) (lf 5839151171)) (node (lf 9445818464107209818288) (lf 8559982881516640485388) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14161191059) (lf 117656670355508) (lf 8560226083593100328986) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 1035923578652409902) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901719) (lf 1022408384407977998) (lf 8120901719) (lf 8120901719)) (node (lf 1007707) (lf 6493947546356924235790) (lf 1007707) (lf 1007707))) (node (node (lf 1319053) (lf 131948912001031) (lf 999913477223612448) (lf 1319053)) (node (lf 1613893) (lf 1144039658134208564) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229124) (lf 1022424878290599968) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3408159) (lf 140752387686414) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1335443) (lf 3359079) (lf 7010483406417541988374) (lf 1335443)) (node (lf 12416524455) (lf 126452763689062) (lf 1153025970023153712) (lf 12416524455)) (node (lf 130306155323589) (lf 1144039658134208570) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389501029) (lf 124809469624400) (lf 8389501029) (lf 8389501029))) (node (node (lf 42334217707533) (lf 126450682658821) (lf 999920073622388758) (lf 42334217707533)) (node (lf 91882494582086001678942224) (lf 112158508154924) (lf 8117504250012521594950) (lf 91882494582086001678942224)) (node (lf 14564352149) (lf 9372026973210245202010) (lf 14564352149) (lf 14564352149)) (node (lf 2007251) (lf 7674584201973245181964) (lf 2007251) (lf 2007251))) (node (node (lf 5838659603) (lf 139646432870405) (lf 8117306070738196004896) (lf 5838659603)) (node (lf 11585104749883086422042) (lf 1026916380605972526) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122610379350171) (lf 1022413882368851988) (lf 122610379350171) (lf 122610379350171)) (node (lf 141304358953199) (lf 7969714093854136991758) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 4228079631) (lf 1035940071326973957) (lf 8117360116132747804708) (lf 4228079631)) (node (lf 56630687883331) (lf 1080963973643714614) (lf 56630687883331) (lf 56630687883331)) (node (lf 8781695141208057757862) (lf 1022431475628900388) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3522863) (lf 1153006176934510612) (lf 3522863) (lf 3522863)))) (node (node (node (lf 319495) (lf 3408241) (lf 6494001593950499291158) (lf 319495)) (node (lf 11745452171) (lf 139646903238776) (lf 999920075367219248) (lf 11745452171)) (node (lf 14027382927) (lf 8412697194487219961932) (lf 14027382927) (lf 14027382927)) (node (lf 8523735087) (lf 140752253116508) (lf 8523735087) (lf 8523735087))) (node (node (lf 783705509597364358) (lf 819750798753185838) (lf 6789140494130157486106) (lf 783705509597364358)) (node (lf 100067571941522) (lf 125352647884844) (lf 1153042464845299792) (lf 100067571941522)) (node (lf 1098997070428668052) (lf 126452159676518) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 8389566565) (lf 8117504218126684389388) (lf 8389566565) (lf 8389566565))) (node (node (lf 3825410069) (lf 1035927978913873974) (lf 7969786161343779700768) (lf 3825410069)) (node (lf 140200551833775) (lf 100063611633716) (lf 140200551833775) (lf 140200551833775)) (node (lf 1810637) (lf 1022418280549646358) (lf 1810637) (lf 1810637)) (node (lf 3260675) (lf 8117360104038119899150) (lf 3260675) (lf 3260675))) (node (node (lf 12013854883) (lf 1026938371845161046) (lf 999907979933827108) (lf 12013854883)) (node (lf 5436416069) (lf 963870384137617462) (lf 5436416069) (lf 5436416069)) (node (lf 66527500738633) (lf 140754334040102) (lf 66527500738633) (lf 66527500738633)) (node (lf 3309881) (lf 6789194534027151147028) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1106053) (lf 3539321) (lf 7010591492808599076886) (lf 1106053)) (node (lf 25841409253391) (lf 117653515960364) (lf 1153035866164822072) (lf 25841409253391)) (node (lf 5436448841) (lf 112158508515404) (lf 5436448841) (lf 5436448841)) (node (lf 13577312605488510992464) (lf 6051198665889813790732) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11879456909) (lf 1080959575597105159) (lf 7231979445490303877146) (lf 11879456909)) (node (lf 101717107957911) (lf 95665833541678) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415303) (lf 1022421578413490188) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114783959) (lf 5682272792713718054926) (lf 17114783959) (lf 17114783959))) (node (node (lf 14698111123) (lf 112159112134714) (lf 7969849211738563002400) (lf 14698111123)) (node (lf 2105521) (lf 112158508154932) (lf 2105521) (lf 2105521)) (node (lf 827491) (lf 1022418280818081818) (lf 827491) (lf 827491)) (node (lf 3326221) (lf 7305793436785970806798) (lf 3326221) (lf 3326221))) (node (node (lf 56628003282983) (lf 1080983766396960858) (lf 999900283486535718) (lf 56628003282983)) (node (lf 1663051) (lf 9371981917422762115126) (lf 1663051) (lf 1663051)) (node (lf 1080992018976014504) (lf 1022438074040942648) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3227975) (lf 8560172037099036901396) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 7231817313704694988822) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 125353252061284) (lf 1153049059096592422) (lf 2751782949)) (node (lf 51132727140365) (lf 117656066375738) (lf 51132727140365) (lf 51132727140365)) (node (lf 1958059) (lf 1044959921273897028) (lf 1958059) (lf 1958059))) (node (node (lf 5033385995) (lf 95666437472300) (lf 8117459187627968741398) (lf 5033385995)) (node (lf 8781442908838841073806) (lf 119852807700524) (lf 999920076306743358) (lf 8781442908838841073806)) (node (lf 12470404365078690807826) (lf 1144031961552978006) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 958547) (lf 6493974566855176880140) (lf 958547) (lf 958547))) (node (node (lf 12013756563) (lf 119855827861556) (lf 999920073890824218) (lf 12013756563)) (node (lf 66524279136281) (lf 1144009971319914542) (lf 66524279136281) (lf 66524279136281)) (node (lf 12691900403601495359512) (lf 1022425976594284558) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 68727329366109) (lf 7305604285601620901902) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14832279693) (lf 8926494778) (lf 999917875270189088) (lf 14832279693)) (node (lf 11953940559313576148996) (lf 1144040757645852724) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9003074083391570215076) (lf 1022438072430329888) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227941) (lf 6493929535256949604372) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1089541) (lf 3539303) (lf 7969714098252183502870) (lf 1089541)) (node (lf 15637749925) (lf 1144040758250029158) (lf 8560172052492199690288) (lf 15637749925)) (node (lf 121509793800333) (lf 1144040757645852730) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389500973) (lf 140752723771472) (lf 8389500973) (lf 8389500973))) (node (node (lf 9887797121270329483268) (lf 131950321729580) (lf 140752387751958) (lf 9887797121270329483268)) (node (lf 11879702673) (lf 117655797940268) (lf 8560262136579375169606) (lf 11879702673)) (node (lf 16443482329) (lf 1035953266674679908) (lf 16443482329) (lf 16443482329)) (node (lf 2023635) (lf 8117360102938608271372) (lf 2023635) (lf 2023635))) (node (node (lf 118209782145171) (lf 100064484081718) (lf 6494001599448057430048) (lf 118209782145171)) (node (lf 4228341815) (lf 1035923580129165358) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029675162) (lf 1022425976996937748) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304358887615) (lf 1153009475066789902) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1288063580033433614) (lf 1080976068271767559) (lf 7674674287159932289060) (lf 1288063580033433614)) (node (lf 12027736550504451858438) (lf 7896125297933001785398) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 62129454243941) (lf 140752723410980) (lf 62129454243941) (lf 62129454243941)) (node (lf 3309873) (lf 7010483405318030360596) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1368199) (lf 3539313) (lf 8117315072439892623382) (lf 1368199)) (node (lf 26941055082509) (lf 139646903238780) (lf 1153049059767681072) (lf 26941055082509)) (node (lf 13624729743) (lf 981896877275037772) (lf 13624729743) (lf 13624729743)) (node (lf 16175194287) (lf 17181728990) (lf 16175194287) (lf 16175194287))) (node (node (lf 3288473615) (lf 918829990421299246) (lf 1153011674895384602) (lf 3288473615)) (node (lf 11363716797751741530132) (lf 126452159529004) (lf 8560280160873489334360) (lf 11363716797751741530132)) (node (lf 48934106587207) (lf 1144046255204139120) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023543) (lf 1153040261258608652) (lf 2023543) (lf 2023543))) (node (node (lf 5973155865) (lf 1080963975187660854) (lf 1153018272367902752) (lf 5973155865)) (node (lf 1564833) (lf 117653516009524) (lf 1564833) (lf 1564833)) (node (lf 17114587351) (lf 1022431474689376278) (lf 17114587351) (lf 17114587351)) (node (lf 3383707) (lf 7010591488410552565774) (lf 3383707) (lf 3383707))) (node (node (lf 55528894341157) (lf 1080981567373705302) (lf 1153035864822644772) (lf 55528894341157)) (node (lf 7047094345) (lf 8855419040162426601526) (lf 7047094345) (lf 7047094345)) (node (lf 108807751456828358694338600) (lf 1022431476434206768) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3440955) (lf 8117360107336654782484) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1646727) (lf 3391869) (lf 999900282412793878) (lf 1646727)) (node (lf 91277957880799342247591950) (lf 131948911951916) (lf 1153042463234687032) (lf 91277957880799342247591950)) (node (lf 7583965257) (lf 8855419057754612645974) (lf 7583965257) (lf 7583965257)) (node (lf 132507192074417) (lf 5903633720499123699724) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14027202705) (lf 95666572296238) (lf 999903581216161818) (lf 14027202705)) (node (lf 135802102669463) (lf 7896026214343152943150) (lf 135802102669463) (lf 135802102669463)) (node (lf 118211661586583) (lf 1022435872064864268) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577650871) (lf 6493929531958414721038) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805797005) (lf 117653516009479) (lf 1153025968949411872) (lf 10805797005)) (node (lf 17248493729) (lf 117655797940276) (lf 17248493729) (lf 17248493729)) (node (lf 1859779) (lf 1022431474957811738) (lf 1859779) (lf 1859779)) (node (lf 3293455) (lf 8560181040999756775438) (lf 3293455) (lf 3293455))) (node (node (lf 88859811084653856798556166) (lf 119855828107354) (lf 8117423167627042734118) (lf 88859811084653856798556166)) (node (lf 1679563) (lf 100063880609846) (lf 1679563) (lf 1679563)) (node (lf 892971) (lf 1022424880303865918) (lf 892971) (lf 892971)) (node (lf 3342667) (lf 1153030366190682132) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 155653) (lf 3359063) (lf 999917874464882708) (lf 155653)) (node (lf 127005875314855) (lf 1144034160575987719) (lf 1153030367398641702) (lf 127005875314855)) (node (lf 1794251) (lf 1026932871938015290) (lf 1794251) (lf 1794251)) (node (lf 811051) (lf 138003609010238) (lf 811051) (lf 811051))) (node (node (lf 1253521) (lf 3539325) (lf 7969849206241004863510) (lf 1253521)) (node (lf 105015240155303) (lf 918834384642424876) (lf 999907981678657598) (lf 105015240155303)) (node (lf 14027432081) (lf 1026938370838528086) (lf 14027432081) (lf 14027432081)) (node (lf 141303419314385) (lf 7674521151578461880332) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 5570207763) (lf 1144009971924451374) (lf 1153029267081691162) (lf 5570207763)) (node (lf 135802505322647) (lf 819750797746552878) (lf 135802505322647) (lf 135802505322647)) (node (lf 8191327264458147414166) (lf 140752723214348) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13872496543863466164280) (lf 7674521152677973508110) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14832328853) (lf 125353251864634) (lf 7674737335355692335136) (lf 14832328853)) (node (lf 5570617411) (lf 119854821228596) (lf 5570617411) (lf 5570617411)) (node (lf 107598678076773038304280612) (lf 1044959918455324698) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293461) (lf 8117540248023215046670) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1138823) (lf 3473761) (lf 999883789738131478) (lf 1138823)) (node (lf 3825541157) (lf 1144039658738401380) (lf 999900284157624368) (lf 3825541157)) (node (lf 100344827939107644646129676) (lf 119854821228602) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1663147) (lf 124809469542470) (lf 1663147) (lf 1663147))) (node (node (lf 10403045515) (lf 112159112134700) (lf 999913476552523798) (lf 10403045515)) (node (lf 26941189365777) (lf 8321974316) (lf 8560181070686570725444) (lf 26941189365777)) (node (lf 14698602707) (lf 9371972930014716657754) (lf 14698602707) (lf 14698602707)) (node (lf 811091) (lf 7969714092754625363980) (lf 811091) (lf 811091))) (node (node (lf 10182836929063844724740) (lf 131950321729588) (lf 1153049058291286042) (lf 10182836929063844724740)) (node (lf 11511308765289616048152) (lf 963865985822670894) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 50033349713947) (lf 1044959917650018318) (lf 50033349713947) (lf 50033349713947)) (node (lf 14020088513050675347548) (lf 6051252710184853962766) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 2214813711) (lf 139646432919559) (lf 1153042461624074272) (lf 2214813711)) (node (lf 15369543875) (lf 139646433427508) (lf 15369543875) (lf 15369543875)) (node (lf 108203214755541699262988326) (lf 140754333990944) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3309863) (lf 999881590580625428) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1155205) (lf 3359083) (lf 6493992586751244533782) (lf 1155205)) (node (lf 1400875) (lf 1144046255204073479) (lf 7969930285327948841008) (lf 1400875)) (node (lf 8707800064226900869260) (lf 139646433427514) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131957302001868) (lf 138003609223256) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 3154255887) (lf 9060712492) (lf 7231844337501482516506) (lf 3154255887)) (node (lf 3691421747) (lf 1080983764853276716) (lf 140752388145222) (lf 3691421747)) (node (lf 16443482309) (lf 9372026978707803340900) (lf 16443482309) (lf 16443482309)) (node (lf 1859763) (lf 7969849200743446724620) (lf 1859763) (lf 1859763))) (node (node (lf 963870385950048390) (lf 963870384741597238) (lf 999890387479085088) (lf 963870385950048390)) (node (lf 4228309039) (lf 95665834098734) (lf 4228309039) (lf 4228309039)) (node (lf 6241869901) (lf 138003608666132) (lf 6241869901) (lf 6241869901)) (node (lf 9445881521099733975230) (lf 8560027918612425900046) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1319057) (lf 112159112527948) (lf 7969849213937586257956) (lf 1319057)) (node (lf 15503909063) (lf 918834387595395126) (lf 15503909063) (lf 15503909063)) (node (lf 62129454243913) (lf 1022424878693253158) (lf 62129454243913) (lf 62129454243913)) (node (lf 3408183) (lf 8560009907512451268628) (lf 3408183) (lf 3408183)))) (node (node (node (lf 598023) (lf 3252619) (lf 7010555464011580047382) (lf 598023)) (node (lf 1433647) (lf 1035923578652311596) (lf 7674728341350577111096) (lf 1433647)) (node (lf 1071978771065159878) (lf 9371972922318135263308) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 17114718383) (lf 5534662810227242549260) (lf 17114718383) (lf 17114718383))) (node (node (lf 3288604689) (lf 981880382318559239) (lf 7231916395095520575514) (lf 3288604689)) (node (lf 31339772698647) (lf 8322482220) (lf 140752388325468) (lf 31339772698647)) (node (lf 12618104419557713690646) (lf 1022399588180606988) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 8523800679) (lf 5682263785514463297550) (lf 8523800679) (lf 8523800679))) (node (node (lf 14563877013) (lf 100063880069125) (lf 7969822190140798730272) (lf 14563877013)) (node (lf 12819243169) (lf 8321974324) (lf 12819243169) (lf 12819243169)) (node (lf 5973352481) (lf 1044959918186889238) (lf 5973352481) (lf 5973352481)) (node (lf 3293449) (lf 1153022669206519822) (lf 3293449) (lf 3293449))) (node (node (lf 125905424130211) (lf 1144031962157006934) (lf 140752387866660) (lf 125905424130211)) (node (lf 15638012103) (lf 8855464076158700388406) (lf 15638012103) (lf 15638012103)) (node (lf 132506789388489) (lf 140752723509296) (lf 132506789388489) (lf 132506789388489)) (node (lf 3547567) (lf 8560117993903508357140) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286727) (lf 3490135) (lf 140752387735572) (lf 286727)) (node (lf 127005875364007) (lf 1035953267681312868) (lf 1153035864956862502) (lf 127005875364007)) (node (lf 1679437) (lf 112158508154938) (lf 1679437) (lf 1679437)) (node (lf 1941731) (lf 140754334236734) (lf 1941731) (lf 1941731))) (node (node (lf 1646745) (lf 3441023) (lf 1153025968278323222) (lf 1646745)) (node (lf 105015105904807) (lf 1035927976698888236) (lf 999913479236878398) (lf 105015105904807)) (node (lf 1080978823225868432) (lf 1035945570093285462) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 9445818464107210014928) (lf 5903651734897633214476) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10134659219) (lf 8925954100) (lf 1153030366593335322) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 963865983540740142) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 1022401787338113038) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872496542763149099064) (lf 8559964868217642598414) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10805747853) (lf 126450682773511) (lf 1153030366995988512) (lf 10805747853)) (node (lf 13624729795) (lf 1080989262411497524) (lf 13624729795) (lf 13624729795)) (node (lf 134705812644037) (lf 1022413883174158368) (lf 134705812644037) (lf 134705812644037)) (node (lf 3277079) (lf 8560280120191559106574) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1204363) (lf 3391845) (lf 6125039690877872898070) (lf 1204363)) (node (lf 7046897705) (lf 126451891093511) (lf 8117423173124600873008) (lf 7046897705)) (node (lf 112713566560397) (lf 1080989262411497530) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389533805) (lf 140754334302278) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624369291) (lf 119855693643820) (lf 999917874599100438) (lf 13624369291)) (node (lf 62125695672361) (lf 1026932871938015276) (lf 140752388128836) (lf 62125695672361)) (node (lf 14698569875) (lf 9371981937213971415130) (lf 14698569875) (lf 14698569875)) (node (lf 2023669) (lf 1153009474932572172) (lf 2023669) (lf 2023669))) (node (node (lf 1253525) (lf 8321925125) (lf 7231862355198526914592) (lf 1253525)) (node (lf 11585104751532957909034) (lf 981880384600621102) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 104576584816600607743361050) (lf 1022401787740766228) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1720444884832141374) (lf 7010483402019495477262) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 4228128783) (lf 1026932874152804428) (lf 7674593222366639472676) (lf 4228128783)) (node (lf 8412634141899923931268) (lf 981884780365168694) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805189808295) (lf 1022421580024102948) (lf 135805189808295) (lf 135805189808295)) (node (lf 3522861) (lf 6493947549655459119124) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1105927) (lf 3539307) (lf 999889287296352278) (lf 1105927)) (node (lf 3959808043) (lf 8322482183) (lf 1153035865627951152) (lf 3959808043)) (node (lf 14966989003) (lf 963882478497087564) (lf 14966989003) (lf 14966989003)) (node (lf 7584210991) (lf 124809469722716) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956875) (lf 95666437521454) (lf 999887088541499418) (lf 9731956875)) (node (lf 3959840787) (lf 1035953265466703916) (lf 1153040265822011472) (lf 3959840787)) (node (lf 1098999269854691524) (lf 1080990362460094566) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 8389599349) (lf 1153029266142167052) (lf 8389599349) (lf 8389599349))) (node (node (lf 3825410071) (lf 1035927976698888197) (lf 7010555469509138186272) (lf 3825410071)) (node (lf 12819292335) (lf 981884780365135924) (lf 12819292335) (lf 12819292335)) (node (lf 14832853197) (lf 1022405086409916438) (lf 14832853197) (lf 14832853197)) (node (lf 17249059056) (lf 6789194530728616263694) (lf 17249059056) (lf 17249059056))) (node (node (lf 11476967587) (lf 981902375437156438) (lf 7969876235535350530084) (lf 11476967587)) (node (lf 5436416071) (lf 8486466144289054965814) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642341) (lf 1022438072832983078) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178809) (lf 7231862348601457147924) (lf 3178809) (lf 3178809)))) (node (node (node (lf 598041) (lf 3449251) (lf 999895884366217238) (lf 598041)) (node (lf 34637904994343) (lf 100059182432300) (lf 8117504242315940200504) (lf 34637904994343)) (node (lf 1071978771065127054) (lf 1080976068808933452) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 62129856716849) (lf 7674485122781442850828) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10805715087) (lf 1035923580733145134) (lf 999900282681229338) (lf 10805715087)) (node (lf 93696104730989123407855638) (lf 95661404356654) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610110881991) (lf 1022408384273760268) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986798647) (lf 7674512145478718750734) (lf 7986798647) (lf 7986798647))) (node (node (lf 6107127827) (lf 1144014369836744758) (lf 1153022670414479392) (lf 6107127827)) (node (lf 1515681) (lf 1035940071326974004) (lf 1515681) (lf 1515681)) (node (lf 193519952724000) (lf 1022407285701640218) (lf 193519952724000) (lf 193519952724000)) (node (lf 3244301) (lf 999903580410855438) (lf 3244301) (lf 3244301))) (node (node (lf 125355399856260) (lf 1035947769988956250) (lf 1153018272770555942) (lf 125355399856260)) (node (lf 14564335817) (lf 8855473083357955145782) (lf 14564335817) (lf 14564335817)) (node (lf 8855486620552901755048) (lf 1022425979412856888) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3342661) (lf 999903580813508628) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548875) (lf 3391835) (lf 6493947550754970746902) (lf 548875)) (node (lf 8486322024707362447494) (lf 125353252028516) (lf 8560280133385698639910) (lf 8486322024707362447494)) (node (lf 42336231399437) (lf 1035945568885194810) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958115) (lf 1022438074846249028) (lf 1958115) (lf 1958115))) (node (node (lf 1006739467) (lf 95666437472263) (lf 8560172038198548529174) (lf 1006739467)) (node (lf 131403384938639) (lf 1144014369366392876) (lf 999917877283455038) (lf 131403384938639)) (node (lf 5839151123) (lf 1080981566635507798) (lf 5839151123) (lf 5839151123)) (node (lf 9445818464106941382832) (lf 1153006176397639692) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10403111059) (lf 117656804573236) (lf 1153035864151556122) (lf 10403111059)) (node (lf 1515577) (lf 1080959575597203502) (lf 1515577) (lf 1515577)) (node (lf 5973401625) (lf 1022413881966198798) (lf 5973401625) (lf 5973401625)) (node (lf 1007675) (lf 6789095451536813932558) (lf 1007675) (lf 1007675))) (node (node (lf 14832377997) (lf 131950455947322) (lf 8560226086891635212320) (lf 14832377997)) (node (lf 55530505183301) (lf 1080990361923141684) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074085041039229092) (lf 1022425977802244128) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3490079) (lf 1153049057485979662) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597587) (lf 3408231) (lf 7231844335302459260950) (lf 1597587)) (node (lf 15637749927) (lf 126452897906790) (lf 7305793455477668479024) (lf 15637749927)) (node (lf 114912724033677) (lf 1080990361923141690) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315693645) (lf 138003609157712) (lf 7315693645) (lf 7315693645))) (node (node (lf 9887652990688889487364) (lf 126452763508780) (lf 8560280124589605617686) (lf 9887652990688889487364)) (node (lf 11216124826914795094032) (lf 1144026463994478636) (lf 8560226107782356140102) (lf 11216124826914795094032)) (node (lf 14832787653) (lf 119855089909850) (lf 14832787653) (lf 14832787653)) (node (lf 2007219) (lf 6789194529629104635916) (lf 2007219) (lf 2007219))) (node (node (lf 5838921751) (lf 139646903238708) (lf 999889287967440928) (lf 5838921751)) (node (lf 94905178124557991190806554) (lf 1026916380874407982) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122610245066907) (lf 1022418280415428628) (lf 122610245066907) (lf 122610245066907)) (node (lf 141304358953183) (lf 8117288046444081840142) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 4228046863) (lf 1035940073407561804) (lf 8560081973902582349860) (lf 4228046863)) (node (lf 12027664485213765386246) (lf 100063611666486) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9076843046387410583718) (lf 1022435873675477028) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211569) (lf 6125039689778361270292) (lf 3211569) (lf 3211569)))) (node (node (node (lf 581639) (lf 3441009) (lf 6789149499130388987926) (lf 581639)) (node (lf 95668988559498) (lf 139646433427463) (lf 8560280138883256778800) (lf 95668988559498)) (node (lf 16040845521) (lf 8486484170782192386124) (lf 16040845521) (lf 16040845521)) (node (lf 16175194343) (lf 140752723869788) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187857) (lf 95666437570606) (lf 7010501423015074758682) (lf 1187857)) (node (lf 31339638464533) (lf 1144039658134208556) (lf 140752388227152) (lf 31339638464533)) (node (lf 1098999269451923604) (lf 1144040757646000230) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8389566517) (lf 8560226075896518934540) (lf 8389566517) (lf 8389566517))) (node (node (lf 5972893717) (lf 1080963973643681797) (lf 8117360113933724549152) (lf 5972893717)) (node (lf 139650796011694) (lf 100063880069172) (lf 139650796011694) (lf 139650796011694)) (node (lf 14967070935) (lf 1022421579084578838) (lf 14967070935) (lf 14967070935)) (node (lf 3416479) (lf 999895883829346318) (lf 3416479) (lf 3416479))) (node (node (lf 12013887651) (lf 1035945571099918422) (lf 1153030367264423972) (lf 12013887651)) (node (lf 5973286981) (lf 9371909859828724056118) (lf 5973286981) (lf 5973286981)) (node (lf 66527500738601) (lf 1022418282294476848) (lf 66527500738601) (lf 66527500738601)) (node (lf 3326265) (lf 7010555462912068419604) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1187975) (lf 3187075) (lf 7674674279463350894614) (lf 1187975)) (node (lf 34637770711055) (lf 119852807651372) (lf 999917876880801848) (lf 34637770711055)) (node (lf 7583965261) (lf 1144026463994839116) (lf 7583965261) (lf 7583965261)) (node (lf 13577312605488510992432) (lf 6493920523659648335884) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14026940557) (lf 1080959577141149742) (lf 7674701303260138422298) (lf 14026940557)) (node (lf 105015777091751) (lf 1144009971319865390) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441649815) (lf 1022424876948422668) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783927) (lf 5903633721598635327502) (lf 17114783927) (lf 17114783927))) (node (node (lf 14698111115) (lf 112159246352442) (lf 8117423164328507850784) (lf 14698111115)) (node (lf 2105505) (lf 1144026463994478644) (lf 2105505) (lf 2105505)) (node (lf 843875) (lf 1022421579353014298) (lf 843875) (lf 843875)) (node (lf 3162383) (lf 8560172033800502018062) (lf 3162383) (lf 3162383))) (node (node (lf 56628003266595) (lf 119854821228549) (lf 8560118003799113007142) (lf 56628003266595)) (node (lf 5167996995) (lf 1080963974181027894) (lf 5167996995) (lf 5167996995)) (node (lf 909421) (lf 122058139525176) (lf 909421) (lf 909421)) (node (lf 3260743) (lf 1153029266679037972) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138821) (lf 3539291) (lf 7305604289999667413014) (lf 1138821)) (node (lf 3288670247) (lf 125353386279012) (lf 7010591507102250238000) (lf 3288670247)) (node (lf 51132458639373) (lf 1144031961552699450) (lf 51132458639373) (lf 51132458639373)) (node (lf 1859787) (lf 140752723673156) (lf 1859787) (lf 1859787))) (node (node (lf 9597722763) (lf 8925904940) (lf 999907978994302998) (lf 9597722763)) (node (lf 8781505959783715651726) (lf 125351036928044) (lf 1153042463637340222) (lf 8781505959783715651726)) (node (lf 1761491) (lf 1144031961553010774) (lf 1761491) (lf 1761491)) (node (lf 958515) (lf 6789122472035066576908) (lf 958515) (lf 958515))) (node (node (lf 14161240211) (lf 125353251864628) (lf 8560280126788628873242) (lf 14161240211)) (node (lf 66524279119897) (lf 8043699246124900122670) (lf 66524279119897) (lf 66524279119897)) (node (lf 14564384969) (lf 1022431474152505358) (lf 14564384969) (lf 14564384969)) (node (lf 14020088513050675347548) (lf 7969687072256372719630) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1810581) (lf 8321974279) (lf 8560262115688654241824) (lf 1810581)) (node (lf 11953940561512800755716) (lf 131949449314356) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1892455) (lf 124809469231136) (lf 1892455) (lf 1892455)) (node (lf 3260709) (lf 6789077440436839301140) (lf 3260709) (lf 3260709)))) (node (node (node (lf 106501) (lf 3211625) (lf 8117288050842128351254) (lf 106501)) (node (lf 12416589993) (lf 131950321827952) (lf 1153029268558086192) (lf 12416589993)) (node (lf 130305886822541) (lf 131949449314362) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315497005) (lf 140754334384208) (lf 7315497005) (lf 7315497005))) (node (node (lf 13758472331) (lf 131948911886343) (lf 1153049058022850582) (lf 13758472331)) (node (lf 16174686383) (lf 117656066375724) (lf 1153040265150922822) (lf 16174686383)) (node (lf 14832836757) (lf 1035953266943115364) (lf 14832836757) (lf 14832836757)) (node (lf 2023603) (lf 999895883695128588) (lf 2023603) (lf 2023603))) (node (node (lf 819738705199775878) (lf 100059450884103) (lf 6789149504627947126816) (lf 819738705199775878)) (node (lf 69823216705591) (lf 9371981913024715604014) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224371956933029609626) (lf 1022431474555158548) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304358756543) (lf 6493992582353198022670) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1318945) (lf 1080976069815566412) (lf 8117396144929766834212) (lf 1318945)) (node (lf 15503794375) (lf 8043699250522946633782) (lf 15503794375) (lf 15503794375)) (node (lf 66527500755045) (lf 140754334023716) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424565) (lf 7231844334202947633172) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1630343) (lf 3359091) (lf 999890386807996438) (lf 1630343)) (node (lf 11068532859376786292772) (lf 139647037456508) (lf 7674701319752812838968) (lf 11068532859376786292772)) (node (lf 14966939791) (lf 9371927886321861476428) (lf 14966939791) (lf 14966939791)) (node (lf 17114718439) (lf 17181925598) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435957263) (lf 918829990555516974) (lf 999890387076431898) (lf 5435957263)) (node (lf 11363716796102272647188) (lf 1144040757645852716) (lf 1153042465382170712) (lf 11363716796102272647188)) (node (lf 48934106488855) (lf 1144046255204171888) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523817079) (lf 1153042460281896972) (lf 8523817079) (lf 8523817079))) (node (node (lf 10268893333) (lf 100063611633669) (lf 7010591498306157215776) (lf 10268893333)) (node (lf 2105535) (lf 119852807700532) (lf 2105535) (lf 2105535)) (node (lf 139652943790294) (lf 1022435872735952918) (lf 139652943790294) (lf 139652943790294)) (node (lf 3178761) (lf 7305739393590442262542) (lf 3178761) (lf 3178761))) (node (node (lf 88253503491431971867082756) (lf 117656670634070) (lf 999917875538624548) (lf 88253503491431971867082756)) (node (lf 7047159881) (lf 981884782378696758) (lf 7047159881) (lf 7047159881)) (node (lf 108807751488355205353373736) (lf 1022435874480783408) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3473723) (lf 8560081965106489327636) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1187973) (lf 3416479) (lf 8560117995003019984918) (lf 1187973)) (node (lf 91277957943850287122169870) (lf 8053489708) (lf 1044957171689521208) (lf 91277957943850287122169870)) (node (lf 7583965201) (lf 981902374564741206) (lf 7583965201) (lf 7583965201)) (node (lf 141303419363537) (lf 6051207673089068548108) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 7674638256168252850316) (lf 95666438111278) (lf 8560145018799807512602) (lf 7674638256168252850316)) (node (lf 105015642841255) (lf 8043600166933097791534) (lf 105015642841255) (lf 105015642841255)) (node (lf 122609976533143) (lf 1022438071088152588) (lf 122609976533143) (lf 122609976533143)) (node (lf 1144050110474928310) (lf 6789077437138304417806) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1319067) (lf 117656804573242) (lf 7305793446681575456800) (lf 1319067)) (node (lf 17248428193) (lf 117656066375732) (lf 17248428193) (lf 17248428193)) (node (lf 1859747) (lf 1022435873004388378) (lf 1859747) (lf 1859747)) (node (lf 3178773) (lf 1153030365788028942) (lf 3178773) (lf 3178773))) (node (node (lf 88859811120682653817520134) (lf 119855693922394) (lf 999903582021468198) (lf 88859811120682653817520134)) (node (lf 13758980291) (lf 1144014369366933558) (lf 13758980291) (lf 13758980291)) (node (lf 909411) (lf 1022425979815510078) (lf 909411) (lf 909411)) (node (lf 3457357) (lf 8117504222524730900500) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 548869) (lf 3408215) (lf 1153040261795479572) (lf 548869)) (node (lf 100617059360931) (lf 1144034161180262490) (lf 8117504232420335550502) (lf 100617059360931)) (node (lf 1663115) (lf 1035940071326974010) (lf 1663115) (lf 1663115)) (node (lf 614443) (lf 1044959920871243838) (lf 614443) (lf 614443))) (node (node (lf 1384593) (lf 3359103) (lf 8117423158830949711894) (lf 1384593)) (node (lf 97318524477583) (lf 963870381587218476) (lf 1153030369009254462) (lf 97318524477583)) (node (lf 16174948553) (lf 1026938371106963542) (lf 16174948553) (lf 16174948553)) (node (lf 141303419314353) (lf 999881590043754508) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1812127763) (lf 100064484048948) (lf 7674737332057157451802) (lf 1812127763)) (node (lf 135801968320663) (lf 819750798014988334) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571222) (lf 140754333827084) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13872496543863466033208) (lf 7969669057857863204878) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1269901) (lf 125353386082362) (lf 7969885240535582031904) (lf 1269901)) (node (lf 13356277955) (lf 119855089664052) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076771388835266596) (lf 140752723329050) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326229) (lf 8560262105793049591822) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1204359) (lf 3490145) (lf 8559982887014198624278) (lf 1204359)) (node (lf 7046766629) (lf 1080990361923141637) (lf 8560118009296671146032) (lf 7046766629)) (node (lf 100344827939109294114897932) (lf 119855089664058) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9224444023323630321834) (lf 138003609075782) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11476787339) (lf 112155286667271) (lf 8560226081394077073430) (lf 11476787339)) (node (lf 62125695688749) (lf 139646432919596) (lf 1153030369411907652) (lf 62125695688749)) (node (lf 14430134467) (lf 8855473103149164445786) (lf 14430134467) (lf 14430134467)) (node (lf 811059) (lf 8117288045344570212364) (lf 811059) (lf 811059))) (node (node (lf 1243022086067363844) (lf 8926462004) (lf 6493992592248802672672) (lf 1243022086067363844)) (node (lf 12416639145) (lf 963865986091106350) (lf 12416639145) (lf 12416639145)) (node (lf 12765696388745191374922) (lf 140752723230734) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 2089087) (lf 6125039686479826386958) (lf 2089087) (lf 2089087))) (node (node (lf 4228128795) (lf 139647037456442) (lf 1044957170078908448) (lf 4228128795)) (node (lf 13758963909) (lf 139646433460276) (lf 13758963909) (lf 13758963909)) (node (lf 108203214782563297027211302) (lf 1022408385884373028) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3375405) (lf 8559964871516177481748) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1220741) (lf 3391851) (lf 6789140491931134230550) (lf 1220741)) (node (lf 3154485291) (lf 1144046255808168048) (lf 8117504237917893689392) (lf 3154485291)) (node (lf 8707854109071898132620) (lf 139646433460282) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1957999) (lf 1044959922616074328) (lf 1957999) (lf 1957999))) (node (node (lf 3154239499) (lf 139646903238700) (lf 7674566195271317061658) (lf 3154239499)) (node (lf 3959857203) (lf 119854821228588) (lf 1153049061244076102) (lf 3959857203)) (node (lf 14832672917) (lf 125352648048740) (lf 14832672917) (lf 14832672917)) (node (lf 1728691) (lf 999903580276637708) (lf 1728691) (lf 1728691))) (node (node (lf 1253401) (lf 963870384875814966) (lf 8560036935707285307424) (lf 1253401)) (node (lf 69823216672815) (lf 1144009971320422446) (lf 69823216672815) (lf 69823216672815)) (node (lf 8389369947) (lf 1044959918052671508) (lf 8389369947) (lf 8389369947)) (node (lf 9445881521099197104318) (lf 1153011674090078222) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1335331) (lf 112159246745676) (lf 999903581887250468) (lf 1335331)) (node (lf 8486466154191170060422) (lf 918834387863830582) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454243881) (lf 1022425978204897318) (lf 62129454243881) (lf 62129454243881)) (node (lf 3424567) (lf 1153009475469443092) (lf 3424567) (lf 3424567)))) (node (node (node (lf 204817) (lf 3375481) (lf 7231916392896497319958) (lf 204817)) (node (lf 26941189349415) (lf 95665565057068) (lf 7674737348549831868472) (lf 26941189349415)) (node (lf 999913480043151502) (lf 8855473095452583051340) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1958063) (lf 5682236762817187397644) (lf 1958063) (lf 1958063))) (node (node (lf 5436088337) (lf 981880385338818606) (lf 7674638252865355120666) (lf 5436088337)) (node (lf 34638307680279) (lf 139646433427500) (lf 1153049062720471132) (lf 34638307680279)) (node (lf 12618104419007622332438) (lf 1022401787203895308) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8523800663) (lf 5903624714399380570126) (lf 8523800663) (lf 8523800663))) (node (node (lf 14563942553) (lf 100064484622390) (lf 8117396142730743578656) (lf 14563942553)) (node (lf 17248542897) (lf 139646432919604) (lf 17248542897) (lf 17248542897)) (node (lf 193520221225040) (lf 140752723296278) (lf 193520221225040) (lf 193520221225040)) (node (lf 3326217) (lf 7674701296663068655630) (lf 3326217) (lf 3326217))) (node (node (lf 92370051022980) (lf 1026940570734198874) (lf 1153049058962374692) (lf 92370051022980)) (node (lf 14027399365) (lf 1026920778652483638) (lf 14027399365) (lf 14027399365)) (node (lf 132506789388457) (lf 140754334122032) (lf 132506789388457) (lf 132506789388457)) (node (lf 3195205) (lf 1153022669609173012) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548871) (lf 3211609) (lf 1153049057888632852) (lf 548871)) (node (lf 6715398561535624495238) (lf 1080989263820882020) (lf 999917875672842278) (lf 6715398561535624495238)) (node (lf 51132727140427) (lf 1144026463994478650) (lf 51132727140427) (lf 51132727140427)) (node (lf 2056429) (lf 1022425980218163268) (lf 2056429) (lf 2056429))) (node (node (lf 1646761) (lf 3473791) (lf 7305793441184017317910) (lf 1646761)) (node (lf 96218744414351) (lf 1080963973643681836) (lf 8560226103384309628990) (lf 96218744414351)) (node (lf 1728595) (lf 1035945570361720918) (lf 1728595) (lf 1728595)) (node (lf 9445818464107210014896) (lf 6493947545257412608012) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10403094675) (lf 112159112134708) (lf 7969930273233320935450) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 981880382318657582) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777753) (lf 1022405085873045518) (lf 1777753) (lf 1777753)) (node (lf 1024123) (lf 1153003977508569102) (lf 1024123) (lf 1024123))) (node (node (lf 1319061) (lf 126452897726522) (lf 7969930276531855818784) (lf 1319061)) (node (lf 14161600707) (lf 125352379449396) (lf 14161600707) (lf 14161600707)) (node (lf 128108474179749) (lf 1022418281220735008) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326231) (lf 1153042460416114702) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335435) (lf 3424613) (lf 6493974572352735019030) (lf 1335435)) (node (lf 11342766245) (lf 126452897874022) (lf 999903582692556848) (lf 11342766245)) (node (lf 121509793849485) (lf 125352379449402) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584194637) (lf 1022435876628267088) (lf 7584194637) (lf 7584194637))) (node (node (lf 7453250302387237781643) (lf 125351036813319) (lf 8560262110191096102934) (lf 7453250302387237781643)) (node (lf 62125695672337) (lf 1080976068271767596) (lf 1153049061109858372) (lf 62125695672337)) (node (lf 14832836819) (lf 1080983765390327898) (lf 14832836819) (lf 14832836819)) (node (lf 2056437) (lf 6789140486433576091660) (lf 2056437) (lf 2056437))) (node (node (lf 1237015) (lf 8926494772) (lf 7305649331493499338784) (lf 1237015)) (node (lf 11585104751532957909018) (lf 9371927869829187059758) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12765696388194831515674) (lf 1022405086275698708) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1720444884832075838) (lf 7231844330904412749838) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1812127759) (lf 1026932871938015239) (lf 6789194542823244169252) (lf 1812127759)) (node (lf 1630279) (lf 1026920777309962294) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394310) (lf 1022424878559035428) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3359023) (lf 7674539170375017906196) (lf 3359023) (lf 3359023)))) (node (node (node (lf 122887) (lf 3285391) (lf 8560027923010472411158) (lf 122887)) (node (lf 3959775243) (lf 9060712568) (lf 8117540266714912718896) (lf 3959775243)) (node (lf 14027415695) (lf 963882478765523020) (lf 14027415695) (lf 14027415695)) (node (lf 8523735143) (lf 138003609256028) (lf 8523735143) (lf 8523735143))) (node (node (lf 11745239183) (lf 819750798618968110) (lf 8560009910810986151962) (lf 11745239183)) (node (lf 12282388643) (lf 1080989262411497516) (lf 999920077514702928) (lf 12282388643)) (node (lf 990910679371776148) (lf 1080990362728530022) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 8121131109) (lf 1153030365653811212) (lf 8121131109) (lf 8121131109))) (node (node (lf 5972893719) (lf 1035927978779656246) (lf 7231916398394055458848) (lf 5972893719)) (node (lf 17114325175) (lf 1026920777309929524) (lf 17114325175) (lf 17114325175)) (node (lf 1810651) (lf 1022407285433204758) (lf 1810651) (lf 1810651)) (node (lf 3162371) (lf 7010555459613533536270) (lf 3162371) (lf 3162371))) (node (node (lf 12013838499) (lf 981902375571374166) (lf 1153029267752779812) (lf 12013838499)) (node (lf 5973286983) (lf 8855401025763917086774) (lf 5973286983) (lf 5973286983)) (node (lf 62129454227529) (lf 1044959919260631078) (lf 62129454227529) (lf 62129454227529)) (node (lf 3227961) (lf 7674584206371291693076) (lf 3227961) (lf 3227961)))) (node (node (node (lf 598057) (lf 3473785) (lf 8560081966206000955414) (lf 598057)) (node (lf 26941189316623) (lf 3892740140) (lf 999913478834225208) (lf 26941189316623)) (node (lf 1071978770662473870) (lf 1080976069077368908) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129722695729) (lf 1152999579327774732) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11879456911) (lf 1035923580867362862) (lf 8560117997202043240474) (lf 11879456911)) (node (lf 93696104730988573316399126) (lf 1080959575597154350) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804653084887) (lf 1022413881831981068) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986667575) (lf 8559955861018387841038) (lf 7986667575) (lf 7986667575))) (node (node (lf 6107127819) (lf 1144014369366392839) (lf 7231979448788838760480) (lf 6107127819)) (node (lf 2105529) (lf 1080976068271767604) (lf 2105529) (lf 2105529)) (node (lf 1585317652275527712) (lf 1022408385213284378) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 3260685) (lf 8560145012202737745934) (lf 3260685) (lf 3260685))) (node (node (lf 125355601207428) (lf 1035947770123173978) (lf 7674674288259443916838) (lf 125355601207428)) (node (lf 15638077641) (lf 1035927977907241014) (lf 15638077641) (lf 15638077641)) (node (lf 1049465172316979368) (lf 1022431476971077688) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3162439) (lf 8560145015501272629268) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 286739) (lf 3440987) (lf 6789095455934860443670) (lf 286739)) (node (lf 8486322024707295297670) (lf 125352379449351) (lf 1153042462026727462) (lf 8486322024707295297670)) (node (lf 51132727140421) (lf 1080981565829988410) (lf 51132727140421) (lf 51132727140421)) (node (lf 2056431) (lf 124809469526084) (lf 2056431) (lf 2056431))) (node (node (lf 1812045835) (lf 8926461959) (lf 1153029266813255702) (lf 1812045835)) (node (lf 7010555477762724118670) (lf 112155286781996) (lf 8560262132181328658494) (lf 7010555477762724118670)) (node (lf 6107586627) (lf 9372026971011221946454) (lf 6107586627) (lf 6107586627)) (node (lf 9445818463007429755056) (lf 6051252709085342334988) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12013723795) (lf 119855693643828) (lf 999917874867535898) (lf 12013723795)) (node (lf 31339772813353) (lf 95665565155374) (lf 31339772813353) (lf 31339772813353)) (node (lf 8120901705) (lf 1022418280012775438) (lf 8120901705) (lf 8120901705)) (node (lf 2089211) (lf 7010456380421731205134) (lf 2089211) (lf 2089211))) (node (node (lf 1810593) (lf 8926462010) (lf 1153035864554209312) (lf 1810593)) (node (lf 11953832472922519257092) (lf 126451891093556) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8707908163813707907236) (lf 1022431475360464928) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3522847) (lf 5682272796012252938260) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1597603) (lf 3424615) (lf 7305631311597431685142) (lf 1597603)) (node (lf 11879653541) (lf 1144040757645852677) (lf 7674728336952530599984) (lf 11879653541)) (node (lf 121510062301325) (lf 126451891093562) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315693613) (lf 1044959922079203408) (lf 7315693613) (lf 7315693613))) (node (node (lf 9887797105876965343236) (lf 126450682658823) (lf 1153042460952985622) (lf 9887797105876965343236)) (node (lf 11216124826914660876304) (lf 981902372551442476) (lf 1153035867104346182) (lf 11216124826914660876304)) (node (lf 14832787605) (lf 1144034160576233562) (lf 14832787605) (lf 14832787605)) (node (lf 2056439) (lf 7231916387398939181068) (lf 2056439) (lf 2056439))) (node (node (lf 84023517546404981246148614) (lf 139646432870407) (lf 8560027928508030550048) (lf 84023517546404981246148614)) (node (lf 1564735) (lf 9371972905825460846638) (lf 1564735) (lf 1564735)) (node (lf 122610245001371) (lf 1022421578950361108) (lf 122610245001371) (lf 122610245001371)) (node (lf 141304358953151) (lf 999887087736193038) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1288047087359016974) (lf 1035940073541779532) (lf 1153018272636338212) (lf 1288047087359016974)) (node (lf 12027736542807803314182) (lf 100063880101942) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9076870067985174806694) (lf 1022438072698765348) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244337) (lf 6493974571253223391252) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1171591) (lf 3457393) (lf 7305658333195195957270) (lf 1171591)) (node (lf 26941055131661) (lf 139647037456504) (lf 1153042462697816112) (lf 26941055131661)) (node (lf 14966988943) (lf 8855419052257054507084) (lf 14966988943) (lf 14966988943)) (node (lf 17114734831) (lf 140754334482524) (lf 17114734831) (lf 17114734831))) (node (node (lf 1140973581) (lf 95661404307463) (lf 8117306067439661121562) (lf 1140973581)) (node (lf 64325255864341) (lf 1080990361923141676) (lf 1153049061915164752) (lf 64325255864341)) (node (lf 1098999269854576788) (lf 1144040757646032998) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 7852564533) (lf 1153035863212032012) (lf 7852564533) (lf 7852564533))) (node (node (lf 3825475609) (lf 1080963975053443126) (lf 999895885037305888) (lf 3825475609)) (node (lf 1564857) (lf 1144014369366392884) (lf 1564857) (lf 1564857)) (node (lf 140202699612375) (lf 1022424877619511318) (lf 140202699612375) (lf 140202699612375)) (node (lf 3514795) (lf 8560081961807954444302) (lf 3514795) (lf 3514795))) (node (node (lf 1351717) (lf 1080981567239487574) (lf 8117504231320823922724) (lf 1351717)) (node (lf 7047028805) (lf 8412697182392592056374) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642313) (lf 1022421580829409328) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359035) (lf 7231916391796985692180) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1253511) (lf 3219847) (lf 7969822184643240591382) (lf 1253511)) (node (lf 61026049777679) (lf 125351036878892) (lf 1153040264211398712) (lf 61026049777679)) (node (lf 5436448785) (lf 1144026463994871884) (lf 5436448785) (lf 5436448785)) (node (lf 13577312605488510795824) (lf 7231790286609372577804) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11879587985) (lf 95666438078510) (lf 7969849208440028119066) (lf 11879587985)) (node (lf 105015777091735) (lf 819750793585803310) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804250415255) (lf 1022425976460066828) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577781975) (lf 6051207674188580175886) (lf 16577781975) (lf 16577781975))) (node (node (lf 119857170497674) (lf 117653516009477) (lf 999903581618815008) (lf 119857170497674)) (node (lf 12416589985) (lf 981902372551442484) (lf 12416589985) (lf 12416589985)) (node (lf 1876195) (lf 1022424877887946778) (lf 1876195) (lf 1876195)) (node (lf 3211535) (lf 1153029266276384782) (lf 3211535) (lf 3211535))) (node (node (lf 56628540203047) (lf 119855693889626) (lf 1153022670817132582) (lf 56628540203047)) (node (lf 6107537483) (lf 1080963974449463350) (lf 6107537483) (lf 6107537483)) (node (lf 893027) (lf 1044959920468590648) (lf 893027) (lf 893027)) (node (lf 3293511) (lf 999907978860085268) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 7674539171474529533974) (lf 1204357)) (node (lf 3825541159) (lf 1144039658134208517) (lf 7231952435987167510576) (lf 3825541159)) (node (lf 100344827939109294114947140) (lf 1026940568519524410) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1859755) (lf 1022431477910601798) (lf 1859755) (lf 1859755))) (node (node (lf 10403029131) (lf 3490021383) (lf 8560181045397803286550) (lf 10403029131)) (node (lf 8781505959783715618958) (lf 126450682773548) (lf 1044957172092174398) (lf 8781505959783715618958)) (node (lf 1794259) (lf 8855464095949909688410) (lf 1794259) (lf 1794259)) (node (lf 974947) (lf 7010483400919983849484) (lf 974947) (lf 974947))) (node (node (lf 7748434236364146507923) (lf 125351036878855) (lf 1153042461221421082) (lf 7748434236364146507923)) (node (lf 11511025036863824265240) (lf 918829989817319470) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14564384921) (lf 1022435872199081998) (lf 14564384921) (lf 14564384921)) (node (lf 1711436586065756268) (lf 8117261024846317568014) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1810573) (lf 9060712506) (lf 1153040262600785952) (lf 1810573)) (node (lf 13490495683) (lf 131949717749812) (lf 13490495683) (lf 13490495683)) (node (lf 57731273252903) (lf 138003608764448) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309861) (lf 7010438369321756573716) (lf 3309861) (lf 3309861)))) (node (node (node (lf 172037) (lf 3260777) (lf 999887088273063958) (lf 172037)) (node (lf 15637815465) (lf 131950456045680) (lf 8117459201921619902512) (lf 15637815465)) (node (lf 130306960629901) (lf 131949717749818) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175177957) (lf 1022438076188426328) (lf 16175177957) (lf 16175177957))) (node (node (lf 13758505101) (lf 8926461996) (lf 6493974574551758274586) (lf 13758505101)) (node (lf 16174686377) (lf 1144031961552699436) (lf 8560280150977884684358) (lf 16174686377)) (node (lf 16443449541) (lf 9371981942711529554020) (lf 16443449541) (lf 16443449541)) (node (lf 2056419) (lf 1153018271025725452) (lf 2056419) (lf 2056419))) (node (node (lf 963853893275631750) (lf 100064618299446) (lf 7010510433512864399392) (lf 963853893275631750)) (node (lf 4228341807) (lf 1080959576134516782) (lf 4228341807) (lf 4228341807)) (node (lf 9224362949183415074970) (lf 1022435872601735188) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 140204310257855) (lf 6789140487533087719438) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 270361) (lf 112158239719429) (lf 8560118002699601379364) (lf 270361)) (node (lf 14430036163) (lf 8412634131997808754742) (lf 14430036163) (lf 14430036163)) (node (lf 57731273498697) (lf 1022413883576811558) (lf 57731273498697) (lf 57731273498697)) (node (lf 3473717) (lf 7674566191972782178324) (lf 3473717) (lf 3473717)))) (node (node (node (lf 139271) (lf 3391859) (lf 8560036930209727168534) (lf 139271)) (node (lf 90673421184014633310388236) (lf 819750793317302316) (lf 8117423177522647384120) (lf 90673421184014633310388236)) (node (lf 14966907023) (lf 8486529206778466173004) (lf 14966907023) (lf 14966907023)) (node (lf 1958119) (lf 140753058463843) (lf 1958119) (lf 1958119))) (node (node (lf 2214731789) (lf 963865986695086126) (lf 1153012774407028762) (lf 2214731789)) (node (lf 1499191) (lf 131949449314348) (lf 1044957173837004888) (lf 1499191)) (node (lf 12618104419557713788998) (lf 139646433460344) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8121147495) (lf 140752387670028) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805780631) (lf 100064484589622) (lf 7231952427191074488352) (lf 10805780631)) (node (lf 12819308721) (lf 126450682773556) (lf 12819308721) (lf 12819308721)) (node (lf 6241853521) (lf 1022438071759241238) (lf 6241853521) (lf 6241853521)) (node (lf 3211529) (lf 7674674275065304383502) (lf 3211529) (lf 3211529))) (node (node (lf 88255274378863047984037892) (lf 117656804851798) (lf 1153040262869221412) (lf 88255274378863047984037892)) (node (lf 13490512069) (lf 981884782647132214) (lf 13490512069) (lf 13490512069)) (node (lf 132506789404901) (lf 1022438073504071728) (lf 132506789404901) (lf 132506789404901)) (node (lf 3506491) (lf 1153018271562596372) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1253509) (lf 3441021) (lf 1153022669743390742) (lf 1253509)) (node (lf 91277957943850287122137102) (lf 8321925164) (lf 140752388030520) (lf 91277957943850287122137102)) (node (lf 12396716465226405969936) (lf 981902374833176662) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132507057856721) (lf 6493929530858903093260) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1204243) (lf 95666572329006) (lf 1153025968546758682) (lf 1204243)) (node (lf 105015642841239) (lf 8412535048407959912494) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804653068439) (lf 124809469067276) (lf 135804653068439) (lf 135804653068439)) (node (lf 66528305946681) (lf 7010438366023221690382) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14832378011) (lf 119855693643834) (lf 7674728328156437577760) (lf 14832378011)) (node (lf 1153025970560958624) (lf 1144031961552699444) (lf 1153025970560958624) (lf 1153025970560958624)) (node (lf 1876069) (lf 1022438072027676698) (lf 1876069) (lf 1876069)) (node (lf 3195157) (lf 8117504219226196017166) (lf 3195157) (lf 3195157))) (node (node (lf 88859811120685952419553286) (lf 119855828140122) (lf 8560145025396877279270) (lf 88859811120685952419553286)) (node (lf 14698520779) (lf 1144014369366966326) (lf 14698520779) (lf 14698520779)) (node (lf 909387) (lf 1022431477373730878) (lf 909387) (lf 909387)) (node (lf 3211601) (lf 999913476418306068) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 90119) (lf 3424599) (lf 8560280123490093989908) (lf 90119)) (node (lf 127005338427555) (lf 1035953265466703877) (lf 999913477626265638) (lf 127005338427555)) (node (lf 14698504387) (lf 1080976068271767610) (lf 14698504387) (lf 14698504387)) (node (lf 109412288176133264657432618) (lf 140750239850558) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1646737) (lf 3383707) (lf 999903580947726358) (lf 1646737)) (node (lf 105015240155279) (lf 981884780365135916) (lf 7969930293024530235454) (lf 105015240155279)) (node (lf 16174948497) (lf 9371972927815693402198) (lf 16174948497) (lf 16174948497)) (node (lf 132506789224625) (lf 8559964867118130970636) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3422740499) (lf 100059182432263) (lf 8117459189826991996954) (lf 3422740499)) (node (lf 7010591510958326464662) (lf 9371765740242601426990) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076770979996205891734) (lf 1022398488803180558) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 113643491687329514818043960) (lf 8117243010447808053262) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14832328845) (lf 126450682773509) (lf 999907979665391648) (lf 14832328845)) (node (lf 13624713411) (lf 1144034160575987764) (lf 13624713411) (lf 13624713411)) (node (lf 130307766132933) (lf 1022407286104293408) (lf 130307766132933) (lf 130307766132933)) (node (lf 3162391) (lf 1153040261392826382) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335431) (lf 3514795) (lf 1153006177068728342) (lf 1335431)) (node (lf 3825606697) (lf 1080990363332509798) (lf 1153022671488221232) (lf 3825606697)) (node (lf 114912724082885) (lf 1144034160575987770) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941613) (lf 1044959921408114758) (lf 1941613) (lf 1941613))) (node (node (lf 13624270987) (lf 112159246352428) (lf 1153035863883120662) (lf 13624270987)) (node (lf 62125695688745) (lf 963882476215304236) (lf 1153035866970128452) (lf 62125695688745)) (node (lf 14430134419) (lf 1035947769116541018) (lf 14430134419) (lf 14430134419)) (node (lf 679987) (lf 999887087601975308) (lf 679987) (lf 679987))) (node (node (lf 10268876947) (lf 8053489671) (lf 6789140497428692369440) (lf 10268876947)) (node (lf 12416639129) (lf 8855419035764380090414) (lf 12416639129) (lf 12416639129)) (node (lf 12765696388745191374874) (lf 140754333843470) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1720444884832141422) (lf 6493974567954688507918) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 2214780943) (lf 981896877879017548) (lf 140752387833888) (lf 2214780943)) (node (lf 15369576645) (lf 918834384642457654) (lf 15369576645) (lf 15369576645)) (node (lf 128108608413863) (lf 1022413883442593828) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440941) (lf 1153003977911222292) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1351813) (lf 3457387) (lf 7674584207470803320854) (lf 1351813)) (node (lf 3020251171) (lf 8322482181) (lf 999913478297354288) (lf 3020251171)) (node (lf 8707854107422429315212) (lf 8043744298613848326220) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584211047) (lf 140752723837016) (lf 7584211047) (lf 7584211047))) (node (node (lf 9961448974183116652550) (lf 139646432804871) (lf 7969714100451206758426) (lf 9961448974183116652550)) (node (lf 3557187603) (lf 119855089664044) (lf 999917878491414608) (lf 3557187603)) (node (lf 16443482261) (lf 1144039658134372452) (lf 16443482261) (lf 16443482261)) (node (lf 9224480056518695862450) (lf 1153025967607234572) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1677910037) (lf 981884783251111990) (lf 1153012774809681952) (lf 1677910037)) (node (lf 8523341879) (lf 1144009971320455214) (lf 8523341879) (lf 8523341879)) (node (lf 68725718605901) (lf 140752723279892) (lf 68725718605901) (lf 68725718605901)) (node (lf 9408965512754617893054) (lf 6789149494732342476814) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 2617548835) (lf 1144026464464650316) (lf 1153025969217847332) (lf 2617548835)) (node (lf 1646665) (lf 8043744286519220420662) (lf 1646665) (lf 1646665)) (node (lf 66527500755017) (lf 1022431475763118118) (lf 66527500755017) (lf 66527500755017)) (node (lf 3473719) (lf 6493992585651732906004) (lf 3473719) (lf 3473719)))) (node (node (node (lf 335889) (lf 3408249) (lf 7674638250666331865110) (lf 335889)) (node (lf 34637904994347) (lf 95665833492524) (lf 999907981276004408) (lf 34637904994347)) (node (lf 1071971074081079438) (lf 1035940072535146572) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1974385) (lf 5903597691702104670220) (lf 1974385) (lf 1974385))) (node (node (lf 5436219409) (lf 1026916381478387758) (lf 8560081968405024210970) (lf 5436219409)) (node (lf 34638307581975) (lf 139646433460268) (lf 140753059430504) (lf 34638307581975)) (node (lf 122610110882003) (lf 1022405085738827788) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523800631) (lf 6493920524759159963662) (lf 8523800631) (lf 8523800631))) (node (node (lf 14564139161) (lf 100064618840118) (lf 999900283083882528) (lf 14564139161)) (node (lf 17248542881) (lf 963882476215304244) (lf 17248542881) (lf 17248542881)) (node (lf 193520221224992) (lf 140754333909014) (lf 193520221224992) (lf 193520221224992)) (node (lf 3178765) (lf 7969849201842958352398) (lf 3178765) (lf 3178765))) (node (node (lf 1026913085091496068) (lf 1026940570868416602) (lf 6789194543922755797030) (lf 1026913085091496068)) (node (lf 14564270277) (lf 1026920778920919094) (lf 14564270277) (lf 14564270277)) (node (lf 1080992019110461640) (lf 1022421581366280248) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3227973) (lf 7674701299961603538964) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 155659) (lf 3277145) (lf 5903651740395191353366) (lf 155659)) (node (lf 8486285992611741450374) (lf 1080989262411497479) (lf 1153040263003439142) (lf 8486285992611741450374)) (node (lf 44535388921869) (lf 981902372551442490) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941707) (lf 1022431477776384068) (lf 1941707) (lf 1941707))) (node (node (lf 7379454317793767374980) (lf 3506559) (lf 7674728322658879438870) (lf 7379454317793767374980)) (node (lf 105015105904783) (lf 100063611633708) (lf 1153035866567475262) (lf 105015105904783)) (node (lf 6107619411) (lf 9371981935014948159574) (lf 6107619411) (lf 6107619411)) (node (lf 8892402629997261095088) (lf 7010456379322219577356) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12013707411) (lf 112159246352436) (lf 999913476820959258) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 1026916379263451182) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973401673) (lf 1022407284896333838) (lf 5973401673) (lf 5973401673)) (node (lf 1040507) (lf 5903651735997144842254) (lf 1040507) (lf 1040507))) (node (node (lf 14832378005) (lf 131950321729594) (lf 8117504229121800667168) (lf 14832378005)) (node (lf 8338874188302428700867) (lf 125352647884852) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307497435301) (lf 1022421579755667488) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359007) (lf 1044957168870948878) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597579) (lf 3457381) (lf 6789122477532624715798) (lf 1597579)) (node (lf 11879653543) (lf 126452159528965) (lf 8560145030894435418160) (lf 11879653543)) (node (lf 121510062301381) (lf 125352647884858) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584194605) (lf 1022438075651555408) (lf 7584194605) (lf 7584194605))) (node (node (lf 1155085) (lf 125353386082348) (lf 1153040261929697302) (lf 1155085)) (node (lf 11215841098488869093392) (lf 112158239719468) (lf 7969930297422576746566) (lf 11215841098488869093392)) (node (lf 14564352197) (lf 1080983765658763354) (lf 14564352197) (lf 14564352197)) (node (lf 2007267) (lf 7231862344203410636812) (lf 2007267) (lf 2007267))) (node (node (lf 5838675991) (lf 9060712500) (lf 7674584212968361459744) (lf 5838675991)) (node (lf 11585104751532957843482) (lf 8486529190285791756334) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 122610379350219) (lf 1022408384810631188) (lf 122610379350219) (lf 122610379350219)) (node (lf 14093884496544902529086) (lf 7674566188674247294990) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 4228079639) (lf 1026932874287022156) (lf 7010555471708161441828) (lf 4228079639)) (node (lf 56630687899719) (lf 1035927976698921014) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870068535266394278) (lf 1022425978070679588) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457327) (lf 999883789603913748) (lf 3457327) (lf 3457327)))) (node (node (node (lf 188423) (lf 3375473) (lf 1153011674626949142) (lf 188423)) (node (lf 11745452195) (lf 139646433427461) (lf 1153040263674527792) (lf 11745452195)) (node (lf 14966988999) (lf 9371909871923351961676) (lf 14966988999) (lf 14966988999)) (node (lf 7449927727) (lf 1044959922884509788) (lf 7449927727) (lf 7449927727))) (node (node (lf 11745222795) (lf 819750793317302279) (lf 1153009475872096282) (lf 11745222795)) (node (lf 12282388627) (lf 125352379449388) (lf 8560280156475442823248) (lf 12282388627)) (node (lf 1098999269854691476) (lf 9372026979807314968678) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 8121131061) (lf 7969930265536739541004) (lf 8121131061) (lf 8121131061))) (node (node (lf 2214797333) (lf 1035927976698888199) (lf 7674638256163890004000) (lf 2214797333)) (node (lf 17114325167) (lf 1080963973643681844) (lf 17114325167) (lf 17114325167)) (node (lf 14832853197) (lf 1022408384944848918) (lf 14832853197) (lf 14832853197)) (node (lf 3227907) (lf 7674638246268285353998) (lf 3227907) (lf 3227907))) (node (node (lf 11476983971) (lf 1026938371710943318) (lf 7674737337554715590692) (lf 11476983971)) (node (lf 7047028807) (lf 963870383869182006) (lf 7047028807) (lf 7047028807)) (node (lf 62129454227497) (lf 140752723427366) (lf 62129454227497) (lf 62129454227497)) (node (lf 3277113) (lf 8560027921910960783380) (lf 3277113) (lf 3277113)))) (node (node (node (lf 79791760605869320014184452) (lf 3506553) (lf 1153018271696814102) (lf 79791760605869320014184452)) (node (lf 34637904994319) (lf 112155286732844) (lf 8560226100085774745656) (lf 34637904994319)) (node (lf 1712209) (lf 9372026965513663807564) (lf 1712209) (lf 1712209)) (node (lf 62129454063665) (lf 5903624713299868942348) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14026940559) (lf 1080959577006932014) (lf 1153022670011826202) (lf 14026940559)) (node (lf 101717107957927) (lf 95665565106222) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610110881943) (lf 1022418279878557708) (lf 122610110881943) (lf 122610110881943)) (node (lf 17114783975) (lf 1153002877996924942) (lf 17114783975) (lf 17114783975))) (node (node (lf 6107389979) (lf 1144014369970962486) (lf 7674701306558673305632) (lf 6107389979)) (node (lf 1450145) (lf 112158239719476) (lf 1450145) (lf 1450145)) (node (lf 1859683) (lf 1022413882771505178) (lf 1859683) (lf 1859683)) (node (lf 3293453) (lf 1153025967741452302) (lf 3293453) (lf 3293453))) (node (node (lf 1368103) (lf 1080983766262743130) (lf 8117396146029278461990) (lf 1368103)) (node (lf 15638143177) (lf 1035927978175676470) (lf 15638143177) (lf 15638143177)) (node (lf 1080992019110232232) (lf 1022435875017654328) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3211591) (lf 1153025968144105492) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548883) (lf 3473755) (lf 7010456384819777716246) (lf 548883)) (node (lf 1384489) (lf 125353386246244) (lf 140752387883046) (lf 1384489)) (node (lf 44535388872717) (lf 117655797940282) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958091) (lf 138003609059396) (lf 1958091) (lf 1958091))) (node (node (lf 1812062219) (lf 139647037456389) (lf 7674737329858134196246) (lf 1812062219)) (node (lf 8781505959783715651750) (lf 117653516009516) (lf 1153040264614051902) (lf 8781505959783715651750)) (node (lf 6107586579) (lf 117656066654294) (lf 6107586579) (lf 6107586579)) (node (lf 974965) (lf 6125039685380314759180) (lf 974965) (lf 974965))) (node (node (lf 14161207443) (lf 119852807651335) (lf 1153040262198132762) (lf 14161207443)) (node (lf 66524279136309) (lf 95665833590830) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120901657) (lf 1022424877082640398) (lf 8120901657) (lf 8120901657)) (node (lf 2056411) (lf 7231817309306648477710) (lf 2056411) (lf 2056411))) (node (node (lf 1220749) (lf 9060679738) (lf 8117540257918819696672) (lf 1220749)) (node (lf 97926681079912863791333380) (lf 126452159529012) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003056068993060733092) (lf 1022435873407041568) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3195173) (lf 5903633724897170210836) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7158066364012550996100) (lf 3457383) (lf 7674566193072293806102) (lf 7158066364012550996100)) (node (lf 12416524453) (lf 1144040758115811430) (lf 8117450194722365145136) (lf 12416524453)) (node (lf 130306155323533) (lf 126452159529018) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389501005) (lf 140751447810128) (lf 8389501005) (lf 8389501005))) (node (node (lf 9887797121270128132100) (lf 126452897726508) (lf 1044957169407819798) (lf 9887797121270128132100)) (node (lf 11879702697) (lf 1026938369496236076) (lf 999917877820325958) (lf 11879702697)) (node (lf 14832836805) (lf 1144034160576266330) (lf 14832836805) (lf 14832836805)) (node (lf 2023651) (lf 7674638245168773726220) (lf 2023651) (lf 2023651))) (node (node (lf 118209782161559) (lf 139647037456436) (lf 1153011675298037792) (lf 118209782161559)) (node (lf 34638576148527) (lf 1035923579860729902) (lf 34638576148527) (lf 34638576148527)) (node (lf 9224371956933029675210) (lf 1022424877485293588) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304358887647) (lf 8560009904213916385294) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1288063580436119574) (lf 1080976069681348684) (lf 7010591500505180471332) (lf 1288063580436119574)) (node (lf 98531217821732469624815622) (lf 1144014369366425654) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 1044959919126413348) (lf 1908841) (lf 1908841)) (node (lf 3260721) (lf 6789122476433113088020) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1237127) (lf 3482023) (lf 7674593214670058078230) (lf 1237127)) (node (lf 24741897609229) (lf 139646433460229) (lf 140752387964976) (lf 24741897609229)) (node (lf 16040730767) (lf 981896877006602316) (lf 16040730767) (lf 16040730767)) (node (lf 1974511) (lf 127558584352872) (lf 1974511) (lf 1974511))) (node (node (lf 2214731791) (lf 95666571788334) (lf 999889287564787738) (lf 2214731791)) (node (lf 11363716797751741530148) (lf 126451891093548) (lf 999920078051573848) (lf 11363716797751741530148)) (node (lf 1761367) (lf 131949717815408) (lf 1761367) (lf 1761367)) (node (lf 2007269) (lf 8117540246923703418892) (lf 2007269) (lf 2007269))) (node (node (lf 5972959257) (lf 1080963973643681799) (lf 8560081971703559094304) (lf 5972959257)) (node (lf 1564849) (lf 112155286782004) (lf 1564849) (lf 1564849)) (node (lf 17114587355) (lf 1022425977131155478) (lf 17114587355) (lf 17114587355)) (node (lf 3547567) (lf 1153018271159943182) (lf 3547567) (lf 3547567))) (node (node (lf 29140078370853) (lf 1080981565829988359) (lf 8560226089090658467876) (lf 29140078370853)) (node (lf 5973352521) (lf 8486484158687564480566) (lf 5973352521) (lf 5973352521)) (node (lf 66528037642281) (lf 1022424879364341808) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391803) (lf 7674638249566820237332) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1384583) (lf 3375485) (lf 8117396137233185439766) (lf 1384583)) (node (lf 91277957943850287122169894) (lf 126450682724396) (lf 8560280143281303289912) (lf 91277957943850287122169894)) (node (lf 62127843418129) (lf 8486484176279750525014) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192074449) (lf 5682272791614206427148) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14027071633) (lf 95665565057031) (lf 8117423161029972967450) (lf 14027071633)) (node (lf 101717107859607) (lf 7527091332868290822190) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976631447) (lf 1022431474018287628) (lf 122609976631447) (lf 122609976631447)) (node (lf 16577781943) (lf 6124994650483552600078) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805797013) (lf 117656670355514) (lf 8560145022098342395936) (lf 10805797013)) (node (lf 17248493745) (lf 1080981565829988404) (lf 17248493745) (lf 17248493745)) (node (lf 1892579) (lf 1022425977399590938) (lf 1892579) (lf 1892579)) (node (lf 3244303) (lf 7969885230639977381902) (lf 3244303) (lf 3244303))) (node (node (lf 88858040197222780681601030) (lf 119854821228551) (lf 7674701309857208188966) (lf 88858040197222780681601030)) (node (lf 12175256454401242972170) (lf 9372026953419035902006) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 893003) (lf 140752723574840) (lf 893003) (lf 893003)) (node (lf 3342663) (lf 8560181044298291658772) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 7969687076654419230742) (lf 1335429)) (node (lf 7046766631) (lf 1144039658604183652) (lf 7674674293757002055728) (lf 7046766631)) (node (lf 100344237589254090412032012) (lf 1035947767908483130) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2056395) (lf 1022435875957178438) (lf 2056395) (lf 2056395))) (node (node (lf 11476770955) (lf 100064484048940) (lf 1153030366324899862) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 131948912001068) (lf 140752388079678) (lf 8781505959233624260750)) (node (lf 1728707) (lf 1026940569861783642) (lf 1728707) (lf 1728707)) (node (lf 974931) (lf 7231844329804901122060) (lf 974931) (lf 974931))) (node (node (lf 1220629) (lf 126452763508788) (lf 1044957169676255258) (lf 1220629)) (node (lf 94300641405253634983526424) (lf 8043744282121173909550) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 119311374549144) (lf 1022438071222370318) (lf 119311374549144) (lf 119311374549144)) (node (lf 1711436586065756252) (lf 999883789201260558) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 990879889287708812) (lf 139646432919557) (lf 999920074293477408) (lf 990879889287708812)) (node (lf 13758931139) (lf 1144046255204073524) (lf 13758931139) (lf 13758931139)) (node (lf 108203214782563847118798918) (lf 1044959918857977888) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162407) (lf 7674521155976508391444) (lf 3162407) (lf 3162407)))) (node (node (node (lf 303109) (lf 3309929) (lf 8560009908611962896406) (lf 303109)) (node (lf 15637881001) (lf 1144046255204073477) (lf 8560181059691454447664) (lf 15637881001)) (node (lf 8707854109071898132676) (lf 1144046255204073530) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175177933) (lf 122060287008856) (lf 16175177933) (lf 16175177933))) (node (node (lf 918813498284261508) (lf 8053424135) (lf 6789122479731647971354) (lf 918813498284261508)) (node (lf 16174686353) (lf 1026940568519524396) (lf 1153042464174211142) (lf 16174686353)) (node (lf 14564237461) (lf 1080989262948466788) (lf 14564237461) (lf 14564237461)) (node (lf 2056403) (lf 7674674273965792755724) (lf 2056403) (lf 2056403))) (node (node (lf 7896026202252887867526) (lf 918834388467810358) (lf 7231871362397781671968) (lf 7896026202252887867526)) (node (lf 69823216705583) (lf 1080959576402952238) (lf 69823216705583) (lf 69823216705583)) (node (lf 9224371956382669815962) (lf 1022438071625023508) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445881521099734106334) (lf 7305649321597894688782) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 270353) (lf 112159112495180) (lf 1153022670682914852) (lf 270353)) (node (lf 15503777987) (lf 8486421108292781178934) (lf 15503777987) (lf 15503777987)) (node (lf 57731273498665) (lf 1022418281623388198) (lf 57731273498665) (lf 57731273498665)) (node (lf 3522869) (lf 7969714097152671875092) (lf 3522869) (lf 3522869)))) (node (node (node (lf 204807) (lf 3424627) (lf 1153012774138593302) (lf 204807)) (node (lf 11068532859376786292748) (lf 95661404307500) (lf 999903583229427768) (lf 11068532859376786292748)) (node (lf 16040648847) (lf 8855464088253328293964) (lf 16040648847) (lf 16040648847)) (node (lf 16040911023) (lf 140753059471464) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288473613) (lf 963865986829303854) (lf 6789194537325686030362) (lf 3288473613)) (node (lf 34638441930791) (lf 131949717749804) (lf 140752388292696) (lf 34638441930791)) (node (lf 12618104419557713788950) (lf 1022395190134030348) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8121147479) (lf 1153049057351761932) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416393367) (lf 100063611633671) (lf 7305739403486046912544) (lf 12416393367)) (node (lf 12819308705) (lf 131948912001076) (lf 12819308705) (lf 12819308705)) (node (lf 6241853473) (lf 124809469149206) (lf 6241853473) (lf 6241853473)) (node (lf 3227913) (lf 999900281875922958) (lf 3227913) (lf 3227913))) (node (node (lf 88255274414891845003001860) (lf 117656670666838) (lf 8560280132286187012132) (lf 88255274414891845003001860)) (node (lf 14027399367) (lf 9371927874227233570870) (lf 14027399367) (lf 14027399367)) (node (lf 132506789404873) (lf 124809469362224) (lf 132506789404873) (lf 132506789404873)) (node (lf 3522875) (lf 7674674278363839266836) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1384581) (lf 3473789) (lf 7231979443291280621590) (lf 1384581)) (node (lf 91277957943849737030778894) (lf 139646432870444) (lf 1153049060304551992) (lf 91277957943849737030778894)) (node (lf 14027432137) (lf 9371927891819419615318) (lf 14027432137) (lf 14027432137)) (node (lf 132507057856689) (lf 6789077436038792790028) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1543675923) (lf 1144009971790233646) (lf 7969876230037792391194) (lf 1543675923)) (node (lf 100617327796375) (lf 8486322024702932336686) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116066455) (lf 138003608600588) (lf 135804116066455) (lf 135804116066455)) (node (lf 66527500640313) (lf 7231799294908138962958) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10403094669) (lf 119852807700487) (lf 8560172043696106668064) (lf 10403094669)) (node (lf 4765294659) (lf 1026940568519524404) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 124809469181978) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227925) (lf 8560226076996030562318) (lf 3227925) (lf 3227925))) (node (node (lf 96218610196643) (lf 1144034160575987717) (lf 1153025969352065062) (lf 96218610196643)) (node (lf 13758980235) (lf 963882476215304250) (lf 13758980235) (lf 13758980235)) (node (lf 909355) (lf 972881979761164350) (lf 909355) (lf 909355)) (node (lf 3244369) (lf 8560226080294565445652) (lf 3244369) (lf 3244369)))))))
set_option maxRecDepth 524288 in
private def p38621 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x505e9c387da8ed321d43b440f582ca03d4047541581ee023aa09c4870d2150464f389e5011d503e3cb875ca81b4c1c3e1540b8ec204844268780a8131d7c43187fe8f33218c3cc5407943e288c047540581de023aa01c3570d2150060b3808ea7ff0aec1be53fd857e0af404753fb84920cba26ac32f0fbe14b2266c4cd0d6213529fcc7170cc2100c3a386b90a6d4fde38882c902de4c5c29387df8fbe1f8c40d53f58e2a1bbc32d8740a63f1c4c19d932e902315a498f8810a7a71bb49e95303a6062d82403c86b100d4c0e9818ba0a7e703e404753e78fc61f7a981d30314f54e1e42b8836a6071c4c3139303110e21dc9f3938727b715245b7530384921c4c3ea888527b62e8c1a0930306554dbe389833b26dd4f6e12493db0c1a18249f08b510de60d343a053e18e260b2419c832aa7b72e8453d93e117462d849f993e710ee221c12493db06821ca644287d50e1e1ca4350832aa7b722149f08ba30c9a2e543288aef27b62d8438783410e554fce9f98b9b0c7e2dbc2a48ba0a7e74f849f6c6670e954f869f08b830aae4fb29f8c1ab25114fb69f08b830c1e183424e854d0a6d4fae9928876a7d319cc1508296a7c32d849f08ba127ce21dc44388110faa21f4435885f0e2629ec12493e916de19045c685710da24fac9f6855916f205bc9f7c48f0a4d4fb6389860d0c121d1c2f486d90de22d445bc82c9091e1aa29f5c33525d94fa65b093e117424f9c43b888710220fd49f153e78e26189c39053e5891e14929f1c71302de14a29f0c54517414f7e40f8568a7bb21ec41053db8dca1b9c5bc93b116a14f66371864d0e4d4f5e30d86c10a794f562018624a7a704cc176538d904a4e329e8c4730ad14f3e2408466a79b0fe421f53cb87d2023a9e4c3fd093a152c29e5363a6c601ba3e6c8630f994f1e11c85ee8fa320743e853c5891e137a9e1c63f0d154f063248726a77f196434853bd908e181a9d5c40327554eee32c8296a77304cc85c53b78de21cfa3a9c75310f14dee38883f50c6e4dea3acc75910ee1c729dac3a9087d4ece4438810a71b1c4429485270bfa4e32396c70f0e594ec61e192e8a75f19543a2532f8dce1caa412c70d110a22243ac875310ee204c99747558eaa20929d6c11302854e8631c93a10e4d142624f84a1006d140e28486b90a054eae32b8624a75310142008036a74f1c3c38d87b1274b1c3c371864d0e5116962b985a4a74715dc32e83c30dea16d29d0c7b10e414e7e1a88740a73b08cc1168592a73715dc2bd820ea72f4e5c30348439022210c29286a30c0d4e663ac88430c0d4e5e424852510331d5440c539590f6204a9c9c3ff07f600da9c8c5b90b414e3e41a888aa71b1a7c393538b8af215ec01b53878c822e849c38b8ca71321fc3fdc8570ff54e1e368871ca70b19cc9c1c87910f621428dbc22b044a46da9c0d2eb109d4dfe247813309c94df61fa870f26f722243a98813110a1d6443b85470e361a6429253798c924dde3878728a6eb190431253738182119a3d8d36711091d5e3ab87b0906b21ac41a5371848a0a9413b4845908a181a9b7c2c906554db612582c906651c9e3878726a6d720449b3c88710ed09f6387872f26ce09f23d7c8570f5d4da6387824b067e09fc39793678f5e215c4465365864201bc3e79363909a1d829b0c2cf0d8e045c18541e7808e08b40f34111894614e2087c111021e1b1a9afc13b0df204f2974c6f725d14d7635d86c50a014d6e27384ed0d8d4d669ac91490456455a9acc227045245a29abc5a707c64d120f3c1c903cd4d469a8917f07a2464a9aacd93079636528bdd17b23120f248bf517b879e0f548bd5353839e094a9a8c3d907aa45f2000c01300020e529a7c21b045245129a2c05926894d36114822522494d2e02c8231011d4d26113831ca68f0ff43125345842200d41e2534380b60f8c0475341a35219bc8ca533f9f8a1cec7e0533da2aa1cec8ac533b8aee1c5437786c6a6730fb434185ee8f2f21d43cb5337845a01640e48210a66b016411782128fdb004c003800100de0ecc3ad879190e61fb20dcc33303721f5c43d8790a6671c349988529065a204434d875910ee1c8a998c70d0faa1f743ac875510ee2064997c5270a521a642fb8722a65b198c1a78740a6570fb4047532990be21ac3ec53278cca11b2992c8870fa94c8e10082b705394c8698a8564a63f221c40f531d8e1e0cfc328824b0e5a4c2419752fd8ae21b5431a92fca63715d42c853198df21b1a98bc16f06654c56975881e836f04cc0db53138e2e128c2a984030a6d4c4638b84a30aa6100c29f530f8aea0ea42cc530d8da618e438e4ad5999e2b541a08c3295ab333c619870f199a2b5443b87590faa2214395872d0d4217fc1954ad58e1e2b543698b9295ab1c7431c8ad4a6171c3c98653058e1e4c143ac887726161f5c3a98889261b1cac39686970be61c72985c32d0d364bea984c889260f21ec3eb53058e1e1f54442832d26071a843955301858a0caa97fc57125fb07642c252fb865e17e438e52f987d217ba97bc70f1022204c3ac875310ee222438d85f30e4d4bce0b7824b25e6149a97ac3170e094bce3538332a5e31c3c32882450e52181c444884590f62112977c6cb0c6e1c72976c71102de0cba975c88711094ba62bb865f041616d22f4c6f30e8d179e2f3808d0bd1) (ReplayFast.packedGroup 6 0x1d363a680188b2316444aa8bf304ca147c5f585bb17c615d43b086ff0ebe483a3b0c57523ea1d7e36b939c8b232c040f785b717ea1c345f9859104d62d3c3ea8a8c854f3c346b28d670ef909962f78f5504ca084c0a0808f054e1d843af92588ec3332c5f98b3d28fe32423afc141042617bca47859197d616ec5f1857523d616742c89240854f050410982a719962fcc59e948d19210a9e154814104260a9c580866b23ea1bfc28f920e8cd72fac2e38bcd0452034c2ce826d04d619ac37f88470ebe055409790408ebf255c4a9806f0ebe1d84431884d0f6a1f3c3eb484781d6147c7c347d78e1a0ad418e87d5a61a21dc44387d526022ec2335cf6324d2117493e42a78282084c33587d7054e41f418b8aec8faf07d4644813320fa0c5c5c9466ba0be47d418b813316ed164636b83c5070a1642154c141042617bc1548ccb17e62cf4648813328f90aa60a0870d042617bc36582a917d62f3458086dd21764864136826b1f265224075850d23521c040d0886710f621e43eb92fb17610aa610985ef29050a9e0998b2084cb084c1328847010605143358b0317da256c4af82a724b2170c2e2821323d6492c2ce9241078a00bc01980d102863d5c06d894a854f482c15482a704da2a2c33785c326ca49c2545d2d524fe3e4c9b280d1079600bc1e292c48cd7020c33593ad02ba050c019802b078a0344545915921d2068c7ab4a8ba4164d04a4a866f256a3e042ce826d166d211e13282130282023c069866b16062fb44ad895f108e49642e185c51297489c4a5906e908f0504335895f12b62fb4069920b054e09b4423866f0b8649c4853894b82964d92423c141179e147ca44466b8cd6522ca48466ba416522c93f82e3217509961098265010619aca3d816502c2456483781a703423d5ca4290e88cd7020ca49920b108e19ac9d6815d2902050a423c5c10cde2bfc71d8e3904da3e043bec0d1014a1c7605386248cd7020c31590bb0e3a14340b291a90cd62bfc13681a11f265214891466b8d961c3436e866a8e3b2be4152826d2931099610994930282023c069826528f647ac92c8de3244e41bc02885d70baa17042e5814b12962f2c5f0806f02621b5c3ae859110ea12fc3be81211fb90996a49920b04ca170457f82a5151509960a086cb0c561c341328aff179609b436f94890a1a19ae380886710f621e438e4265a4fe050485d814b25aa19ac72e821b00a2034c365862b0e1a1b74a4b82a504da09947c980e91dbe00eca4c850d0e0221b4433885710f620dc42388790b3e181c38d83cb081a50f2a4cd4891509525e28f8af995f214449705493a906522c0a0816128f619bc93886ff2595522ea45948fa3d6489c171906ea917482c337927105c6429aa41d21924fe0b8c85d93ad028205740a180832903525c8d44f55842617bca4080831eaa333459f8bf5291e07d49d6815d028600ac06890dd228e068c7a44f559eaa2d0c5fc8cd103ea47ac905d2190cde482a7aac083290651ec0b2816129262fbc2e0906d22ae06840d390e71eaa521605180d0a907522ca4280830b82520c9d6815d02864d04a4bc02b01a252567c981a32245521e0fa85c12431520610985ef0282523ca43948129262fbc2e09258a92752442e08c8d026641baa48d1e9244a0b8c836548f999a2cfc5fa948d1925521e0a094871686325c5fc8cd1291b07d4099905ea90f0504a43948b960a0a945485489a1764b847c984db25ce11749625487a906521659c82a515b1520e2e0921903ea2c9409990baa9032d0c64b8bf919a251fe09981f520a151f60fa905ca8f7496492786ff244d0e2e235846907160f12a3cc3c50af20e3436354778d8e0474a395475894a129c01b54738c3a186c056938aa8e319342d0546f80aa016414c546d8e221c4c612546b8c6a076412d54698e221c3c65b546780b6140a397c64f0dc61cbaa10c02f080a5082a32c3e107ce0e3aa31c65707f211a2a30d1331f820b4c8b3545f80ee009c0f4545d80ae01641884f2d9e5a40cc0d690c2a8b7432481d81ad1e65516632b84810d21504e32b94128eb31c343ac5457a5d620a2a2ac33f066e25aaa29c89f11320cdc450544f8ae6193c375944ea8a3092ca26c33f28994f769ee8878a89f07d42d0544d8ca21ca63868728a89705449b254498da218c49b3c70d0e391f16099886b0f8a0baa3d4c8570f5146fe0ec91be90874d9c421471f8e1a1c7a980c24b26011ca638e93670e51511e29881748eb31d643ea544585a21b1aa21c71304960cdc195482f84924dba3dec2d7105e215c3de54418f5e1f6a42fc86b091a217a994d3290d511eb644387aca87f08646e65425a84a01baa1ec06f284a02e2a1dc6550e8150e632b868ca86f194c2d75435808a012426884d30a1a50ce2a08564a863196415d868ca85f0fd42a193e29b77215c4174d059bca36ec12c8d04a85b19342cf542b90c61d7c0375409a81201baa07c06f281e076aa14c82d10d621f2a05c15f011d0a0e141820e8f0f21cc3c3485d90f621743544e2ba81601ba6e8ce491bca1afc35a86210c2a015c02a805900b6359c6938dd1053238ac283826d09b6237aa13c8750ef950963b4875c91a309b4468542382c204ea3e6c7cd0f6950861e2846ca83f0b141648b52a83b21ac3e2541b8daa5066435885f90be1aa23b9c8730ee5)) (q (ReplayFast.packedGroup 6 0x13ac28f483797ee0d2441b53ad8eaa15929d0c48f0a8e4e7e1fa85248ebf3ce40d48f0c84cb09943af939d8de2156499c539b847a17aa9cbc11302754e4636593668ebf1d7c5fa537d88ba3e1a9b8c3f50a514da636b933587524c6a997c75d0f720ad241bc353253d1f5e075808e882318dc2a493a684fb140c28084a7027509965fa82650e9a2fcc3658bcd02822fac580864f0ae609f420885bb17c61f5c30486270c822a345e08245265e0d5c3a247d797d62fcc2dd8be3266a1f5c3a68bf3179a147c28892bb078a4d5c01a93708faf2fcc1d6859d23ea1bfc28f920e88232fcc5e690bb0822136c28f92e088232fac5e686e90fae167a206c24b066509f6365933517d62f3437481411602193c2b98bf706921cbc446888b04fa1ebc9c3881d26d216ec2ce8be3106e0f149ab803526e219043138a8d17824e9c978840d08224a9a9b8c59526db08d40f2483796022fdc1a49285213e20dc1b18f7b034e462a9b4c6e90b3e1c0426d90ba8e9b08f42f7427d86920a848ff827d20be0d8c0d391468187030c3a644658c2e119241bc2a1018220dc13d426592b20992907d20f0b3a4aea9afd27d0dfe4b7a9abc38507894ce6330873ea65f155c5ec8711091e0fd42a19396a65b09c441f53238b761c023a6c74d0ea14c5e01d943c89ab1c4c26a53018e1a4e820dcc71303714bce19e92f2910f0924423477d80aa1df243dc023284121d619c93f684fb194413e48738c564df2435c65126d121a6389931690c715cca38472f8e1e1cba430c715273d216e389930090af15cca16428380b20a0a42ac70f27dd213638993fa90971c449f248498c964dc2420c33726d920f6387932e90630f4c00045a38ae6168a197c713065d16062b885808b3f15cc2cf41dd807e07720efc03f03bd076e01f81da872f01041cb439580820e521ccc041073102de01d80b6816700ec05940b5807602d205cc03b017104d60278134824700f409140c7809a031a0fcc05103f107ee02881fa83ef01440fb4125807a04921cdc0410735078601f81e083fb01440fe4121807a04821dac05307690ede02983b68767014c1d943b980a60ee2395c70f0e5516862b985a0905721ec4154765910e1d92413c8871061200e44388028f83221c3e0478f910e1e3a00cc84d00311fa642687e88f3721343cd476d909a1db23f9c84d10791ede42687b68fe321343f9474f90c61d3a3f3c8630fcd1e8643187a08eff218c3bf47e390c61fc23e4c7e30f911efe3f187be8f571f8c3d547958fc61e52405c82710151e4e4138792907f215c9de482d90ae215240ec86b10d11eee43587ba8fc321ac41643f78fc20fda3f5c7e10fd520063f088408fef1f843fb47f9903a20fa3dcc81d0f711e8e40e87a28f3b20743ce47e590ea1f923a6c8730e991e7e439879e8d532184354476590b61aa2303c84b0c0d1d8e42486068933200424c43f78ff20fda037c76500dd1d763b1806e8eb71d7403747518eb601ba00cc75100311d3e3a78018a61b191c2b9939090270d040b7832d0d4e1c3c19786050d4217fc9bb888910f6204c296432b8e260caa199c71306650cb6389832c86631c4c19847238e1a1c8a390c70d0e414bbe38692eea5f70d2c99145298e2214a2296c7110a59149638885248a4f1c44293452b8e2214aa2c1c5710b0516162b88584a5db15e4a32526980ae508a905c71528753d562bb94369cc31204a314e5d8c7e5162644c715275d2dde2ab93f896431c549db4af980ae4d7a545c5752739257e02b93ac82231c5c088495b84664d5a4a5c23f2671221638a932c841b0164106420f80b2083a108c0590421085602c8214878b016c1e247438e2a1d0a3a0c7150e811d1638a87448e7f1c5439f47478e2a1d1a2f4c7150bd1084e02c82128a771c5c29d45398e2e14e229fc7170a7d14de38b85368a7b1c5c29e438f8af20e3a2dac5770b6904f602b813c827f015c09f414380ae050a0a0c0570281034602a80d0817f010c05f413b80ae04ea2c9c5750b25165e2ba85968b6715dc2d945b18aee16c22d7c5770b5d16b62bb85ac83cb011c0f241ed808e07b20f4c04703d107ae02381ea875701241d548798e1a4c322cac5750b2916662ba859890871c34a3647618e1a51a238dc717279119ae023945e87171c5c9eb42a980b24e6a132cbf517d62c0413286090c1e189c3af82a917e616ec5f1864117822a341228bf30d962c045f5864f0e1a0e2c2ab8bd90a920fd4421871a87172fcc58081410716118c1e2802f006a034410a92170cd6495a154c75f055225540478bf316022f3428f87610a224b8496f823310f2483c13592968553021415485ef24b121e619a855717b2151454682451762211e0b7933125d90aa604282a8906f0914546426597ea0994330875f97d62c045fb8349274a221444388770b231c34546930d169d0a9e0d0856684cb16445f58bcd0dd22c04327857317ea1c344aa814117e6099436580850ebe179c2ba8761054e16843ebc831110e21943eac5110e011d865f98bcd0a3e144492742a797e62fac5e686e91602193c2b9814104d609b4153876117ee1cbc442888d110e215c43288370e02136c2cf476197e62f3438a877d0a3e14447c3475f8dd2193c2b98e611cbe496485d877d1f2609b490c85a1042a20c401a8887078a219496284db0e01) (q (ReplayFast.packedGroup 6 0x221e32e8886aa53180429255278da6548aa92c09b006d53ae33194eaaa4718e439155218dd61b8466554fd859253f2a8fc6ed0dc23242a8ec637106d546e97b938caa330ce461f5517904a1caaa8ac6050a51544e37081332a23123c2889497a92e51c2a87c5b70b5d525ea4b84deaa1b0ce4164816f066618149f1550b84924f82a84c81d0e09541e0d081a5210554163b28876aa070b249e9550183ea47faa7fc6610e8153f61618b5ea9f704cc37693c4a9e70b2419654efa6620cb2a68c16102814fde125887497d7133c2668bcd8dae0eaa5e0d36b0a510a9e1cf84ca84cb0a9ca798265093a53c2132d4f317ea0a9c1328bd90a8a2f045fb835b29a24a625e0cbd917ea0a9c1328bf306b62f345f58bc0979b4edc5e686f129f12fae5fa854529e60a9c132835b25322fcc36594fb0db21bc43778bcd29de2fac28893f70e02159c3aa886ea9f70a9ca7cc6610e8d1f363e682b4a9e71534a7954f78106122aa79cbd917ea2fcc36594f2a9eb1bc43a354f38a8215445e083f527f621dc9d993e3176153c62018536a9df06940d4911912be42c2a76c15d027553ae1a78746a9d3509c3ad54dd849253561628330854f0a9c5fa4b4f89a605941f3851e854f0a9c2ab8bf7169e15245e094d50e352d3e5a782a70aae2fdc2a98bcd0dca2ec41a0872b11121d4ca6e8722a9cf0ff42a7853ca813502423e54e58ea64d9aa70c6db0d96535a153c2a729c1538e09594a6a9c31d2c13254df8c621b4439142a797ea2f642a28bf30d9615645e6848f0dbe1444a6e872310fa21dc440880727661d5426f82a70a4d537631c8a8c910f0f0c231426584ca523444354db8dde196c39f54d7a5ee14942fb85fd0e461ec43934265910e2fcc5fa8553179a14442ab8bf7093a100c36594d70aae2fdc2a98bcd0dca1274201871704ca19742bb94cf0ace153429e895f216a069c0d48f8d0e564a6c4448353051e1d4c31286270e455366984872aa9af150429e94d582d22ec4a10c3412609221e1328bd9110e2fdc5f9942117e9534e0d28566a8431b6ca10872b29a30d045d8488797ea4fd42a283351762221c54654cf9042207c3a992eb299b1c8ca65c5f30e4d532697585250bfa1c9aa63c50d0e0153163d89366a98707340f254bf858a52faa40c54b093a520499a83a907de147c0b184d2a75b4eb444054c18342137aa5fd36727d60cb2a5ec65b0dde16d42d682330be152ee24d84caa973068484554b784424d7a064c25101920a6aa45c13b0a0d520e119820ca8d3220439154598fce0e6a9ebd3950a490996132840328b2522a132d45904ca2fac5ec8bf328d24f645fb93d7179a520c28883ef25bd52c61ca87eb00dd5166a2c8bf4a9471b342c0545997d62fcc36e86cb29622f34288945917ee4f644458889103a1d4c38093fb29455166a588bcd17e609942ab948307de5162a5ac7012967209c43254b197d615642a98bf717b250849ec54af8aa210fa5a7c6d3169d52b63a98804a957217444446a990321aa2a54c0a301a1529e085813aa94b1d4c43353c9822616460af813a84cb16441328bf3294a2fdc9eb8bcd279214440b392dea8d351a45fa549f847e17aa2c8cbeb293e2fdc9ec88890ea616445fa54a597d64f64444875311162074371831317e62fd436593fb0e06528e9fb8bc0a9431b342dd8702a93f155c132949d0ab2520aa4ec23f0bdd526e40e8814a9330a6c14e824f0421525e4038814a927087ca155491906e14a2a47c2c506594cd63209334a8cb46a48ce86ff22d54d7e3ae87b90565254e9af92e684cb0994044895328ca17bca41948d8806522e24e94898a9a14daa42c22b043a218aa32cbeb12a62f343748265010602245f985ef0a22520c2ab8bf727b2222c444881d0ea62fd436594650e024fdc2455483979a2fcc5f58bd917ea4edc2a28bc127ee15449725481893a152c9b4c3a90995254e132814501122fac4a9895709ae2fcc2f7936924fa4b9c9af822b0b8e05940b18161234e402c85c81bf01fe51fe09a87870ea1519636e86cb27f62f042a593f725ca1c042ae92d4a6d32fac132808917e617bc9ce8bf727b2154c5ec8bf511121d4c36585450e464dec313863117824da45f154238dae4c6a9dac64127690ae615c82b7011d09961328beb28462fcc9e4946509362fdc9ec88890ea62fd4365946927f62f645e0947d87fa152c29b54718a860fd4425546d8a96127429b54698a8a4dec9718551178151963318b20a8c7150c9cf545f869e50b63318744a847508c5f9945f0aae2fdc5fa8beb27b222243a986cb285a4fec5e0545f8a3e2f345f98bf528b32f64288854525b62ec40b78189222d50f61628332a8771524a1bc6370e4150b638d816917d64f64444930717620d044268a8ca8472fac2ac855317ee2f649ec8bf528431514412816f17614fee2a493f98c6e1c8a9fbc5b70b762f8c9f7c64126d14f963788884a76f1b2c580c6370a8e4e8441bd36b0e4509961328b0117d64edc9e4883727af198459053c997e62f3428f93bd8a224b7a9dbc46f160211545fa8bf3276e2fdc1a4872f111e1d549de8141179a147c2888f87215e069c2b553bd911e1d545f986cb08222f042a9855117b215144128f8d034615a29dbcbf30ab2155c0a08bcd0a3e2f64288848f0a8a3e1c8578565035a20849ca8526a75f) (ReplayFast.packedGroup 6 0x3e1caea84c109ff3dd427f8eee871b01447a480531ef6015c6938d25071a0c1417f82f71ec6247427984f91f0e1b5c0f396871e8a13247c9491d9ec601447a480531ef64d5c7ba94a70dae079c7a296871f2613242bf8f87123a1304b42568784665a1aa53c0531ef64d5c7b180511e92349ca3c808d07c20f8c7c3967b1f263dd47a2859726890e360288f4900a63dec6938d25294e084401881d12d1213e41c6813ead13014c7bd80511e92529c10880312d063e1c99b8f450dae57cc7b184c91f265a1e1f185ec89931b5c9a286ff1eea249c264968585a63bbab41c16109e604faa53c0511e924cdc7a280531ef6023404494a71f0e13cc1e28033027d529e0288f4904623d8c1198f9301121bfc49382d3294e3bbab3fc15d02c23ce4b3f8f86ab7f014c7bd805f00c6135c27985191f0d4d1637f857f142913fe169857f123913e627c84ff0d8d0e360458089078a4d141c683052b7d5a061188210acff014c7bd85631f02113c7c8567d95f256fc09d567b83920792b3cc22f047a16caacec48f2b3959de2da94830b5959d62cc8239263559ce30c86110bca1a3ab0ec6cd2c3959c607594a8aa1354244455615ac2a2192b37c3fd0a6d4da636b9368acdb134421c84ceacd71b942478694aa3b151ca8e5669a98a1c9a34ac54529ad1a4e34a86090d25599e0ae813caccb1b7c2a285112cc71c8ca528700acc3167c38083ad0a1a1402b2fc3c32ab2594c28585b524d208cc018820cacbb15543a3565bac7e19c2b2cc15f0281595e4138876acab21fc4168670aca70f0c37a8500aca31b94393564f8b961c02b26c3910b01592e40e8700ac8f4bac9ec530f8dae4c3a158c0b32c8e0ac2b24c0df055e02ccb23c7690f655916b0d8700ac874ddc2ff832aac831c0cb1fc81d10a558f62ee86530d1558ee32a8b20ac7308e40f6563785861d92b1ac81911021c82b19c16f0266409ab18c6490c5a11cc338562f84920caab16c5b7054219cab15c5b727dd58a637b86c6ac4f0724106560d8c921b6c2e5960d26ed58961fe84070755585eb0b888cac4720ac4285621ac361c0a99ac55107524cd426684d307de587e24d851eac3b172c2c0561b9056219a439c64910e61c9a42cc7ab10b158662dc8580ac2f20b43395615a5d61c9ab09c6d326cd58462ce92e4ac1f0ea4269560da70219c2b05d44f03ea582641c87c905d9581e24580ef08d9581616981daac07045c08a86c6ac03093c10384498cbe0a5a220c031005a03ac0ae80d1040a04ea0fbc1f70ea110f6224860f088110b621e842d0c4957fe091831d2bfb1f443c155fb87920dfc09095df072957e62ce81f8abef00b405f55f5800e02d2af9c15f04620bdc19441f78f3e07dc13180d0abe3037401d804f01fe38aa418c831016957be1f6848b2bdb19f433b8624ab9f0fa431f95ce8f1b18f42f6446b8fee1e32232c46508d5426e029804f2135235632d8746919f240446a833b119d57ae2b192de8ee30e543f58770abd317bc044851eabcf03e424555e58106147a907d20f25c110d621a848aa8db0ff4a3655e38d561ae426755e18c12185c22255df8fd61e12aeec1650a3d576e33792e6872f16e41cb53858c564e12aecc3cf285510a637b865f041616ba187c429086e1892183c30f0d760c1aaebc23f2aad0c7e0a980ff09b604d20efc1c700ca019c3d187d10f3a07ec18f85bb03bd575625784bd0d8d574e1fc8444aba300bc05f55cf8b0e0eaaae6c0e92b41572e08c86c6ab9303fc09055c78c4a57160e581e48b1b16342f855c380d601a403681db0f3a1e0c3b795c18246003c05955b980d601a400880152b710be617c82f10d8d56fe17f86c6ab7b1e743b755bb8ed602caadcc0b32b6f55bc09055b582020482ad9d427024156c63ce8782ab5f024c06355ad8d861adc18655aba6ee56a6984832aab4f08d40f45385a70a1c8aad2c23703d1545e2a29516a79701249e555a3a6c601bc3c587f7026a005c1d955a1813602faacfc81d0e05567636f851109b9566e36686db0e0621b44328dbb25d616042f99376ab3350a42c046a18d420caaacbc0d901ae453aacac0e501b63c9a7e5c03d008200fc7e5559387ae38d2ac8c2192811563e70f8dc90b3a39123fcc2f50281176e3ae87f90bb556362f98722ab17454c926856324894d5e1ee9356ab1320744455587838e076a9d3c6d1274d56162a884ceab0701240218442ab031cb498a8568aaff18e439047d78fae0a6aabec15d028155ee32e82090b6955e609194270f1155de32e86249e5706b479555758f760b62ab9c22526c555c6365871eaadf1db43c0556d8db61caaab5c6e50e5555a61058310aacf044c09e55658d3e558e2fe8524aac30b0c175555f911e2204396872b0be61a5c391555d82660baaaadc6db2a59552e40d881927ce223caa555598cba1bd41e185acaaaf0fbc2f8555583b21b542c15553868e20f2aa8c6050665553e444930710d155361a4872aaa970d04396872b0bfe1a8419955498692194439648618de6198c4305547867a43d2aa2c6dd2831550e19e824b10d1550619e824b10364f9c434553f81ba02e2a9ec6f3069a53faa9dc16f066154e637994feaa6f0b4c8a4553583b20b5aa99c6310c722b32a98c65b0b6954be23784668e8b19843a253d383ea4f4aa96c7230f621caaa95c6f50d8d)))) (q (q (ReplayFast.packedGroup 6 0x594b8e55a181d25682b92c15b2e49163611c858caf4708fcb9e573b84665ceab0ec6292c390c360b0830cac7b18f4b1e557b8dee55eaad7c0d52b5d565e06d9596ab2b039caca47f982be1fe2a42c6e3290954ce315953290c71b8c43148578dc6215a141c22f050521063898840ab7b03a4ade5627845a589a101c04d0405235637788d49ebf069c7af57a1a7ce220c38f579f8fbe0cc2bcec5f30bf256aaa00c6f70b6908ee11d9400aba357441d5579b89ea04faad1c6d70b2d1e2e37f8320800b1bd42d94003ab460014001878b02695e66027814d28550a4e12882930e395e5e3328466af2b04040a98120af2708acbc8c15928555e3e02087e7285600341ca578d81da52a2bc5c6190c4611b2adcd5b92b855e2633382b4af0f0b4c09254bda97a179ab85c06b00d25c2abc2c77f2b694cae11e932a815702ac0548624af0712042f357818dae5d4abbfc0f709155df62188624aef71a1c3a657798c6e0fd42a3841ca82b0574a0a540d85920bb4a06832aaeef1bc49055775850203b43be55e5a70619d214ec0872bc90a5614e861905295dce325827aaee315cc3239398aedf2244396576d86960c2abb5d4f906ce4ce2bb2c15d2eca04f42558536aed321fc6dd8584aecf4f0498a856aaecb057427bc4f72ace14f2bb1c4a30aaa14dabb0c6b306155d7e31f823d0d0e4f2c21f575d8c56584abadc6cb2cd157260a395c8aeb31d24905575782be0bd409d57558ed25cd2ba9c63d0b25572eb8283c48237046cae5575188325d36049974cae9f179c987c641261d5d161399744ae9b035405a574b80820f449b1574987c2023aba3c29129515d162ce81fcae87025407094252e6d1dc620b87712e6d5d0633e85f0ae7f1f44191562980a638aaad9c791076511ae09a846b076d2036018820d041e0b3cb1445198a3256cc406573d82ce0ca2b9dc5a704215ce61bf83b2ae6f038420b80b4ae6b025405a57338de21564a7c573187960ecab97c54d2e5b127429e572b80920f9c047572982ce4d2ab93c2fd06061b1ab92c10b02795c8e3798742ae43127429c571f8efe0492b8ec3eb0a3d576602995d8ae370074012808eae33073416857178036008c04755c18ed25702afed5fd02495c5600b800f08361dc405a5713883602d2b88c083010e587ab87d6032dd10e1e1c383aaae1b014c1bf94b0ae1701b412c95b903ba1e643cd876b0f0202cc0078120ae1308fc2f65707a6ae5c1632e85aeae07053cada40a1813e0284312570189de5bdab7fc22d2cf55bf604496fb811a147a715c03d1c555be601e815307ae38aa1dac37f0b3a0ed2b7bc1612acd5bd624d850aab4310dcad056f3889a115c31256f187d6122ab77c3c906fe0ecc1ca87e50fdd5afe23283f908c65784adec6652d7d0a2622c845f0c490a0614082890c49561e08095fa816f02dcade9586addb04041698122add7022404585a70bdd16361f4858cadd30584277813cadcf01443aec75d2dcb1f4418e56e380a20f3c2ce875d03f71e8c0fd44f789ee045c09e56e1822649a2b6fc22305c20c72b6ec4030a795b6e10796d9805a0342002c7f126c600141d94107820a041c354852aa65703e4995482b905620cab6bc0a327155b566bd85631af15b4e02b80592b595b4606b8d1aad9f19bc6ca56cd82a6365ab65c79107695b2620b80e10171319e2dc8c66ad8f15d42bb8b89171a17045c556b7823a4e2ab59d6b31c320f4471a543fad6e50fc6db56c582ae053c69e56c38f020482b60c0e92d7f026c06856bd81ba5aee04a80b2ad7315d42bd95a6ad4b5a945ca56b7844a087c6d256b5808200fc6d656b387b20f54707540f838e503ab57d6af0eb55ac6a15875b0ed65706a1395c0ad5f509c09256ad9c6a158c722563fac7e19cab55d6ab1bc2086c6e656ab8452087c6de568587c25a12720ce310ac63902b54cd3d0ac634eab53c26d1a455836314960cad4b16e45cd56a38aea15ecad256a19be21bfc71e569f9ae235ac1698d2aad3b15fc6c8569b80a6013c6ab569981c64cbab4bc6b70d82141c2278504ad2b397c72386ff1bed5a4e1f785ecad231adc36185770af60844107835106155a3eb4785630ac238f2b47ce2f0abe38b2b46c6050a555a2e2ba857b2d1308e40f45687891e149ab42c5770af213ac1e256839c8e38e42b18da0acff10bcadfc3e50755529e1718d4a8fa701143e94a159b6e35141698df4873701bc3f5839a924f0f940798433091524762ba857700f201dc2f5443581e610d2186c6b70d8615dc2bd808902ce083c186480f819e4e2a400cd8d1b0e0b4c69647f39c46390426d8d5e8fa7043404e938a8b5715d42bb808b011217aa27fc17302e200da264c6490db64dda101c04f04063c321c6c6090c220a6a101cd251a4e01447a480531ef60e342d584c92c06169c27f87d31f0e5a0c17f82032baa59ec2cb47d389fe15f40288f492be63d8c6928d2700a63dec1c685ab0992580c2d38f930b36017c03180610dfe176440087f30fa6203cadf967f027e0b7419044ff80a23d24af98f6300a63dec1c685a71f26079c7a284ff1f0e1bfc4938a1503b222fa27fc0511e92079c7a28d251a4e014c7bd838d0b561324b0185a71f265a0c17f86c72baa12c427f44c980a63dec0288f49071a169c7c985ab1a4e349435986d72be6079c7b18f450992) (q (ReplayFast.packedGroup 6 0x20fa97ac51125e963661c8850d0995593e366964eb1af11cc2b2584987ce134a448c24914cd0cee0998c7c83f30e4426941dd90260cec16486e130922074a0e87bb03f256ac53e83170d9e5ea416c82d705d60ba410f81dd0f0657220eec1c703b920be2888564902720bc9f38891263d135640993e7112213523ced3e711221f7440c848f26ee17f429641f98dc21b2cc6441dd8f461e740fc94a103b9632e1e1850ab1930b2419d979d26ce6324c6558d588b61892c69c60f0c2e1a32c68c6530b61633eaac8ca8b19b02ec1ff844482b7056c09f5561862e5582c65d79d2989632643b85ff264a4dbac63c24b318162ce2bb98b2afff0b24199568d85921c440b797f32ffe5a3221dc557080610ecbf758c5822a050ac60d8c10655630ea8598c1a7d61c8ac44c653311162fe3a4939cac47172cb1157ed8cb61bbcbf658bd8f760b5ab1dc7492c755f5ebeb85b4b17718ac39158b981060b02c5bc3bd071d62d60248043088d55d6aba887cb167128ca9558b183ea1f64a0e82e8aa5321f443b9419276654a2c57d60302855f16be28808ac5b093cb1658ad8b82505e4209417289d62ae32c943131530a541199498b11318f4c4458a78aae517ab46d68d06655b8637a83c32ca65b8428558a58466084ac51c1f5302962863028601265221a2c4fc31724f15fce19c82c902de5fcac4ec5c10b3d626e36d93c0b1330aec72e5897867a216ac4ac5770bce397ac12c6f73049624e16282dab1230d04b1753bf85764efaad5c33f0ca2092cad5588f866262369928828b11705bc38995432fe61f64bfe852cb11317743465887864e07041be588585760a52c41d31302fa4c42c40c54f262561fe328975ab0fb18f498d587b840a0c221d0c3a1071d10260b984090a7d61e62dd8862b0ef16ecaaa58758c9a1692a26c2490c725132a82c2c52a0a584ac39c6392f5561c619e97aab0df08bc160586daa661c8ac35c34d2e6561a6379834d2eb1602e166980ab0cf03bca54563b8aaa58eac32c6f10d8d618e0ea82d6b0c30924bdd585f8aae53e2b2ec6f12cb961761e186f50cba59dac2dd14b20c6069c7a65859875a11b2c2bc5dd2ab161560b7954b0a4d614e0fa85a4b0a3195c240868eb09f1bdc7aa584da33a42bc0d09116b097192431594c4b0931f644459642b08f12249a557a1af42216ac22c63f0092010cc1e58438aae5fc2c07d19d1f0e069c85757ef8aae4ce2590c5551641539e2ee868e8957153cc2085572fde3982254c3fd0a9e539c1c584a90956603c31258418c7e1204ae9583f9ed242140d39172b07b12041fc8442a4871584921583b8376067ab1bc6e12c6d60e632d85acb06f11bc23258358092011c2cc58338de21402c18c5b72ab160be0398036b05b0ff422244a78272129c08e582b8dee0c22c14c5dd085155162b99544b04f1efc44158258cba16b2c11c66f253958b6103962cb0431f943fe555d8dda5572c0fc5b70851607602c805b0b695f8e32397e2b0370fd4210581983ea2122c0bc1c9041d605632385c10dba1682c09c5c10dba1c0a2cac6410b296046585955916215fee2b997fab01f09441278036b01b5dc4427580b859e00dac04c52b300f181419753d58cca4f52c02c20b0611600e179829ab003022c04485f0ac475874b118670afff1f6429597fd8c025062bfdc6e9283158fe31485cb2c7e5ebabfcc7af105a09dc33981ef2a1d5fde0f7831306115fd632d86ef0b5d5fce3898815103650649f3860306655fc633183510bd15fbe05e80bb01a15fb60f785ae881f103c33a57eb806605d2bf4c11b02e95f9e05e843ca68f18fc9a357e581e202fa83cc1132ead3d7e8b38f5f20f1434686881a31e7952ce0fa94b2afc717043394cc199ae33042dd8cccafc3172c668443b8d7214fa215c42b087618923e0c7c110c95f7e3b28828afbb182430b843eafb7192c33957d98b965f4abebc05b078200da413c827109d5f560b0813c8893082c22455698dee55a2be9c5c119795f46b7f8598af9f4d74934850aaf9b59d42f7931aaf972a2c10754b38dba191c2e085a129661c0abe4c59325f21662be3c5992cea0792be2d3870b494f5eb28848f27ae22229ccd399109d1f1e12582c903ea0ba413b87af0f8d5f0e0af813caf83082c37b8429061216dc1898702ac5b197c14b962d0b5d5efe2db8672af7b18c436885828a7714dc27f85390a7612ac20480368a6f12a4203853697830fd42a38bc129bd5eee9b393eb27c15ee69838332ac2f192431484c90b96585abdbc24528d55ed62dd944ea7d3197c214820b0b6e4fa226ac16f0e5a1cac2ff85fd0d3e1352bd9d3670f62554abd8c8790f625522bd7c6d50b965ea2a48c3f50a8e5242b20d6410ce55eb612282a510f251ac3d5c7ab11055316a629376af57584c9f5885aac5f0b14b1757a9862e1b843814107892e041a001c04f00055b9611196e48a33054c28c570d87925c3205bc219016d5b8e10f96e2abff0544aff53358dae4cd2a3cc05b28f14bce38992f28f1705643c5579387b65e4ab6fc1492dbd5d1610f9744901b0aa4406575b8db65d6aaf8c1492be157a61f795e8ac171bacb0554818dae5202bc3c1512f0d505602b9414addb0544b7643b587aa0ed2bd3c14f024157e610f95f8ac0b088cb0254a18dba5282bcdc1612f355dee1f6977aaf4b) (ReplayFast.packedGroup 6 0x30d24c4c3a5183e30dc2a68989131a4e3460285491bca2ddc1a7834b18722ebc373992f092230d29c6c6590a9a127438d83fd0c7e05c40b9938b268e093c27f839f088e05fc2694de5874a307c61b8c350d961d2461c86db057619642a6849d325e124460283fd327618fc43f887d153a36ec40e863931ce30a4240964c89231b2c36d83a5183e262c4c3863725de54b443e8807103a4c4c60985110ace15943808705037a06fc0d484710456138c26f875109225b2a5bbc3a5183e30dc15d854d313230142a48c3525de22043aa8de516ee30e26f2c3a5183e153494d849d068e4b8c5d798870aa6100c609853d0a22559c2b381a921690e964c58987074a30142a19513187230d436d8c3726f64bbc36593b729c221ccaa995490e4e1cac43e94cf25ee304c2468c33175e2c443228335103a4e3437c82bb034a06bc2b4856708de11d42388517327e6504a9b988720de4efc6f28de32c061844b3e8296b283261c4c58c352a2630e436d8c370d960e94602887326f65524977887d103a150ca67872b25ee4e340d2856908ea11c42b38517327e21fc3d487270bfe1b5c6148b5d28d62a72a9bca9d130e262c61a951318721b6c61b86cb074a3014439937b2a924bbc43e881d0a86533c39592f7271a06942b4847508e2159c28b993f18662c4415d887f0f521c9c2ff863706e654dac9fd35f044e08a43815537a2a6096c0cd836d1f6a54dc5ae57e98996063c26848378c6e150c34f8697106e518aaafc54326f6557c39588190d3e518aa89cc352a260e9460297e928e2304cc96c35b2e655fa640c888125de30daa89cc35074a30149ce8c132a2654f45d75469a7ba15a297dc0ab2fd14466ab795c8874b154461b854522324b8c1d291a325f615646099469216a5d7c94d9539034a257c88e575f98260d340a08161186a545e28892daa8d306a4099929b069a2eba97dd119186e15142a883a523464b8c20585211872156c97d975f1f1a068c412c825271a545c39688190d2e17cca34575f89ae117422a92bf25a20f2cb77856307724aa496d87ef09de12fca1390b52b92402297dc54525c614842ad8c39034a06a40d58349068e209485a8f8d16222ebc22a80cd026e5d7a1d2d1190aa230dc2a292e30a4207040e1992d1f1a64fc61c9941253606c40d98349068e447485a8b11175e05dcb8081130cca4bec2668175074a5c5aca0c33506c6397461a8c330d961b6c315952cb27f07042a8993f069a2ebc9ce8c13028204cc85a593f8aa24a6c0d881b3223a42d42ac9566b25b070c0e091190aa230dc2a292e306b24a6c22a993f104a4474baf94a9325a5ccc43090b5182604cc5d7593fa232154461b854525c6070c0e08335035e42d422a8a9d325a5d7c444875310f22d72c96d92d01a25ccc015813caebf116c4c68c3908c25d7c619989b186964b644288610de2050288cc5210aa230dc2a2992d06e60d6c8cf9299035206ac0d290b11f124464c9ec1133263028c0ba592db25a15442a2993b10fa207443b93b3327a4bac43f8dbb327e30a4c988c330c7e1d2461c95490cae12041fc8b1105765932c98c5510a8a64ec43e881d10ee4eccc9e86670e96156461a8c1332625992c9fc545327622043aa8551131226349f7864107524c3c11c83f9087e11bc241847f0aca023c286812b099964f62a285f70c621494614848d0d321a7cc738c34b27764b4a918a9ca5ff0e441d492ff185164e631b85470e4164de1a69722b26b3e440d390b8b26316dc2e59930b06f15941d69836b2671b949e05931a7de30a2c97d4cf325b1b2c61a592b8aa2639ac94c6d70b25649e3a49338b24b18f41fc83a9090252bac91c54529bd4f5612793d4a81f0864a07592187ce012402a80ed0475647e1fc8481087d1aa63889471091e1aa2c5ed52703b262f443e53c38902195c9e1591daf7a50a4a6f591b8f720abac8cd4252d79645e07f8e2ab22b0fd441f44d586821352c3bc63530ed62562ba9894a68f1c5c9a3478b84561e2aa73c63d29cd62ce38b98b2b0eb1b8cc3a583d8c7e60f2aaac6352aa9644e1f7949c83ef01440fb56e7807e5b9ac88c0850be1643e1fa854308411ef631a955503b21ef2b0dc63f0d19528631a85bb2aaa586ca50590d8b76330ac54d8a928bd62c616498b1288562a632a8885069e0aeca1893bf0dde1154c54590b8d52212ac1cc6ef3071180e40a881b28324f9c3018330aebf18fc345975f0d21630e31c98c2b1af1d54c6b59098aae53c2c83c74919112e2e2e085bb171564169ca884a89c3014c02784e0b20720842b259018c8e19c2bcfc2492f3d5ed68b881a71ecd595ea6f96572f6963fe1a797328eaf1d5c13f535d8e2a1bc4363850b26ba0584b01813aad1b0ce4b4654438592510ac7ec24b0655632e37a98cab1f750a43914385870a0eaaaa8d307272a5542c7cc77f2b9163de32b8466b1eb1a8ca3158f388e618b433a58f18c9219c2c77c62d156163b61fc8446a9cf194ca7357eb805e5faac75c5450a922aa2b26c68f087e16dcb2658e9a626147ac73c6d727de0ea42db94c7099514fe201853eb1cb1534b9053d58e2e4f52b06c4c911162074b06855d2c9d2cce1528b32aaa3554429658e38592092443458e18c2e111ac6fc6cd05920c5c0ec962f31bb62f43ec57a98d9e5ea2291c6a30a46636e38982490c5e))) (q (ReplayFast.packedGroup 6 0x525633083f908d94e869d089730a8a01c402d80550a1a11941fc846f08da1594330865d103e547c4d253a180e2016c02a84650a1a11bc4c4c5452ac6640a038c50d133a54844c08545292a25cc41b80710cc226244d240718a1a2674a908981292a25cc02c8025004601c4013937b2c8e21dc9d993a112f6156427697d7134a59769ec83a4ac8f4bbc4cb5563a72a1d4ca31869932fd52562a2805b00aa0fe49e789930c56591c233846f0aca208c410882d272a1d4c39186992ac65252b23c3f90a8a1824330865d08a626941d293d911121d4ca6f8985075252baa90c07500f2154c28f5495a79e264c02d805900aa119c23786710b6e4fbc2d894951309547eb2383a49313191432b87271312264a9e7c65700b601541fc93cea6471b7499154958b720e929bbc65b0dde607297fd495235133661f083eb08c5335e02b805b0a15332e35d97ce997f0a043be4cad86825534984840c9923136c85c4c6b80b65d2261dc6230c2262d25f9c3f9073e62da0dcc1b918752cf6113969883732b7465681b90b4b153498941b999ae06e4444875315ba32b4cbc94490a9232fca408c6a837306e466c834126ed06e60dc8169331106e656e8cad0aae06e213fc2c925fd06e6cc4965d167a19840dc9733066a662c56e8cad0806092c16e88410fb61ebc9c382ed1996548413f42ed89465b8213fc64f03ea09fc2d280c130b106e66488661331206e42f4998517e506e6648965d167a0cf4cc3998904960d341b28bf312be0b24a8f813305da06e4136906ab3136624cc6565d95ba32b4b2e8557331b2b74c728cacb3132b742ab8cacacbb198c56e8cad0aae5fc45f9834f2cba3244cc2c33902666612cc3cadd195a661c59e8557285a661c1a78b3cb30f4e74cc387d9283a2b746568c9133125fbacc5c34d17e5662637986ef17e6332c0fa9502b30f2b74656998717e61bccbf7598795ba32b4420980782d210ea9b7c15f2acd2e6e444930711161eec44687a91b7618d412482c50daa0764aaa936f04b60b5cc0282db0b0a0f54114944a95bb2b745cd8cd70a8a549c43b9325276630ec124994ca667601c999598592be421ab04d6090b4909de3278276b307092419f99818ca21ca2cbfc54727f165e6cbc871eaa070ce4a81531f83463daa176c34302660b74131824b05920bb43e1941d260e222c434931f195a65c466c597daafa0df2cbdc66108d965e63698b9aa6ef1cb441e872b274a19445f986e519962cf49d88c908f3b123c3ce9551066622242ff937690c74e949c78862b2ef0f7c1e253ff869e4ffacbac2c50da66302cb9c69b26cd5036099940cb2e31534cb7c49d321165b635c85330e7d618631c9860b2d70824a0047598176111a212c7590661107e21285f7083d606e2bb85750bd956a631b854730351ca6394996b0d3656a2cb5d3770d2e1ca2cb4c62b26cd590e1629642a8831a6c1984277866e510c0fa944104ed6376162885b0da66372cb3c23f065165961d184d2b2c70e8cbe3532d84ea4cb2cb0c09d006d4e9e31893a6b2bf0f0ca00595da5d2082c22e8294b2b74facc7e59598e924f0acabcf31036640e2caac34d17e91d3e3bf874f00be048aca9d73306b64e72ca8cf6320fa069c8b5479984420abc3da87992856002c0ed594f8e7642baca6c16f2a761a9c293594b891e05bc2965949909a4faca245947887e113c1c7594590ee51223eac6df0fa9650e0de81bf0eb965060e58252b2771b74b30592f8c4610fa9c8d4a527215f16be283a4b1b30d04a6258c9984a07745ee57bdaf7a0c72c02c26101be096abdec5d304465ef2bfbd7f70ad2038c06e825eafef039c070825eaf8b07745f754c9a7665322bafcbf503ba30f21dec3bd08c55b2e36d989b2b12593ab3ed55907494c7e98f95491605597e3d8872caaf30924a9bc341065d544ec6583c3110e55ec09c93a88d431cb439585ff0d4153c607f81472af15396be284e4a71b192439652ff826606e26f2c5b932011b9e37398c88a7f155c29f4c39869a617a61bd3b3264a4bca61ac87d103a21fc9c386dd0d921acc35585a12fee1c0a619c34f2eb130a632e965e983f1acc3559804982719fc3124c058ace15940aa80e50eb92ebe307846296ef196415d868e96bb1b7431585c12cc52c4607580d0953b0d1c5d9498d8b8216e4662498bb13626262399320930f06ac7c6453d8cc2118a255c46309230f841e243a5874a307c2a6898b130e12ac36486d718522d7461a8c370c62124461c86db2626304c2888a9d03b221e4bd8887f10fa5d6c6dd87a9103a17fc324955504c21c1412d85d101be0c6cc9f4491874a307c2a684ab09223014a368c37186a1b5c614863116ba1b242aa8c130a221b7c29e94e510cd14f6382964f062e30ccc348bae892330dc61a83a5183e12742a492ef11021d542488c3929e20e942ab8c1e89572a7461b84ab1866262460284730c5e0e9460f8b5d0a92153443c898d030222043aa887f0ff6127429e83f10aca636420e498d91021d5424e84cf0a1a15924c4c4ab186618bc1d28c1f0a9a127438d8c3703022d7426986d310f250a497f44ab986e12ac61c898916222a74bd88b5c89570e9460f854d186e26244c684ab18092636588898d18721954c348baf06861d242a483a5183e2c84609813325365d7c85a498d96225524444875325de) (q (ReplayFast.packedGroup 6 0x1b4c31c82c5049258bcc6087db1b76555421741098da61c34b6986b70d8615bc2ba8577061207bc43c887f10fa21dc6dd9387103a4ecc9929555330e32f461887d50dba0b14124842f0b4650642d0870106620e0c08485fd0a2a0ecc9f187f109315a663e593fd338e0c342ba8cc9339655546c38829264a671462247cb974a4ff418687caab6737746da825919f550ce11182271b4d0af62bb857b05791f2e36186b728660c240f7857517221b442bb8b990c720b74a2487cb174550ce5b282490aee2e6431c96d30fae184c305835706b60d2c3488af30c9e50cc2408b72a86715d45c886d112661c342b785490e4621fc41f83f5170e1534cd153fda7fa29fa3e5c87f10fa1b746dd9387103a1c0438185810b461f5428a81592f7a0dfcad987caa7fb2b9c369830d27f90af615e82bb041d4ff62ba8ad30c6215dc56d86c10d5e5124572887f10fa1b746dd881d0e02160428699ae990f36ac6f382d31a69318e309860b0d1a294e1ad8e04944308cc2f64a1d844e038c15a45c9840209022e3c433075516fe71085611c3912262bb857909e60f12217c575143e670a186d9d70b6e1f5c35b86130d8615d430585bf14a61a3c217848907d6121ca03830d02c25db2244c5b70c161f5c3098a530d1e121421785b70c161f5c3098a530d1e15d42df8cc733ae674c2448511190e5a5c09b8487280d12263eb85b70c16184c34685750d1e287cb698ddb0b8e501c24499d918c5171e2ba8577197a17242e38a21143a1f5c33386b70d8605149fe8d9701c64d7c1ad826305520c229fec6b70d860d9c0ae830a98c711bc07b8c631b2d10be52985bf33ae10bcce94c638aea1f5c3658577197a17242e38a21143a199c0de9699275a548a217c5750fae16dc305861301120234347846f198e1b2c217850d0a3e318c2a0943310421d4ca918ad298c715d4237848118c64c4c4c48ca2885f15d43eb85b70c16184c046868f143e5b4c2bc93fd075610bcce096a0a7fb1f5c2db860b0c261a3436086af099615442ba86cb18c64fec43f86370aee32f438686b70d8615bc569835b0612080459a864f048a20fc1fa854d1945294e2ba85bf198e287cceb85b70fae1adc36182bd0576294c15499b12d2916feceb85bf0fae1adc36182bd05760aa41ab830894a756b40b096d30d6e184c361860b057a0aec9fe82a907d60c241b2868a8b7f675cce985b70fae184c305868f08de664c28685bf0a826772527ca370b7629422dfc6c10d5e16fc024804509a516fe28685b70c161f5c309868f08de5b4c16e99b70b7616fc2de8a4f14a6677ca6f8df11bba22043aa99bf0ad966de23799b733bb4eb4a6f59938fae16dc30586130d1e5b4c16e85750af2664c02483e5075610bc21999dd0b765a84cdbc577334666daceec57719a6293c52985bf0b7a6774cefc545334632d2ceecdf119f638f46ee815901be4d92cc9c6af0d82664acedcae50b762b6acecc541334666e2cebc3690b6e182c3eb861333ab0db434659d38aea33242bb8cd50b763372ad6c6b70d8615dc2bd830b050656b2b4ed69d1b0d67460c5817728e5673e37486a8b39b150c65b59cb9992076457359c9abfa0c72ce3c5750af607aacd9c5750aee66cace2c2c52c5e09240d28330b3871504ce0c5453346328acdfc15501c64d92cdec2d32bfd66c61b283088faf1f5ccd859bb878a118acdcc5450a92316a3acc61b0c161d62cdbc54519551f5ebe987d6b36b08e4aab59a38af615e4cd159b3972216e45cc58fbb1f61602cd8c74b312966be1c89992b35b03a404759ab858a0b5acd4cdb91bc6096468159a784660aa2cd2c5750aee021c04285eaafa715dcbe959a389fe0e2acd0c1810252065ca3957d3afa6172c2dc8cd2afa715d42bb97d3198d667e3378de2b33b1adc3618287050a0c22b67cd9f2d9e362accdc1d91b7166666da857f1c25665e36086af332b0f9c26759199b2233cc6ba80dd029e6462cc9c4cb03361342cc5c00f2f4d52d62dd98948faf15dc2ba85e70aea330c2bb8ccf0fae06e4b518b9f0b7636dc0ec8ae08faf15d46618577199e52d43eb8575198629145208577199e1adc361830b037216ec6cf8e05035606946918d832daf044cb6b54b586b606e42dd8e5e947f1b7436685bb296a16823ebc575198629145208577199e1adc36181bb33160d641b9836f06160c240ae998f037216ecb4a8df51c0a28fc3eb820133232d0419e8c3e8faf184c30e87d7055128fe1b78577199e15d466185bb1bc2089c51f8a43011a0f1c1f582a91c6a098c073935f06362e7acc7c5750aee179acc6c3ef0bd5662e2ba8cc30aee333c2f381b90b760dac6cf56a7ad4e3732cafc65d32bd66261a5837cb30f2e8c5729555198d66161f6981ab2f72e8c5c885bb173161d630886190d1950161f59404ab3f567c43e538fa7b24e3cc3a5131a262454c12c8ea4b2f344dc755825922b1640e8d192db0ac64b42c5bd24b23b2096476a58b58ac2157c9655319b0164c62c2cc48f29c15f3e31b86cb0b8259549fc566f8d561ac466b4b5d8d962d72a90c5b730f901c6038899ca743128cb37407180e2016c02c805500ae14349d089812a422694ba484a30a161bd437c83a5132e24f4365946d12e615242088b5d066a0d144c9988511ad5d2603a964780f2147aa90c07100b60154a8fc40332f5) (ReplayFast.packedGroup 6 0x52d46e187b329d2375c10d8c631c1e039c159964b8aea15dc333866f0bce3862631ce1b1b8653a46eb821b00a200f42bb894b1c32318cb4c875b01c6592ab4cc14f2c970de46c854e986ee386aa5ace1b04d60ddc6eb54a78432086c9c8cdad2d72375a6e6cc632e1238626b9c051043e1d6a6b5c37b1c35318e1e399af079e2fc62448e0c8d0b08f434285ea92d30114ce842bd8c26182c15e8969334e1a32529c045334125a63059431277e08cccc247a78b7616e40dc4581b3aa06840d18d088213160408483391ae62d922dec673270665a22d1c2e71aa104260848b55021216f458385a315260914150857717e215d45f4946b0f4e1f84c3b8bfa8b7b168c15d83712721168e52985bd021215dc5f8896912da15d45f48d6b0af62ff43688c6317f616ec36e8df51bc237340f7821504c60dcca248d9f10fe21f40aa80e3270e2074c9f85a3079a1c02631c10917fa15dc5f8857517d216e46e68c630dba2fea6e6ca531bc2160419a81090c26187414b8dcd04d62c1a631c1090aee2fc4323857517d216e40f785a127fa20ca529c10917fa04242ba8be90da2184c2c083350c3a670414b8b070aee2fc432785b70b7a0dcca24887f10fa4e1c40e998f0d062fec36e87010b4209ac6ec85631b1516f60848581066a15dc2bd85bd042a5ef458345bd8b020cd408486130c3a182c14b99c10d1a4e422c0c1090aea16f45f48bfd0da216042bb8bf117f616ec36e8a530bce1a0c1ad83732892363c6fe887d0ac6592a529c1090aee16f45f8857517d216ec5298581821215dc2de8bf10aea2fa45fd85bb312a38241ac81090aea16f45f48bfb0aee2fc42dd94a70c26182c3338c630d226704cc28217047252d4084857517d21b342bb8bf10b7625a44b68d6b1bc637dc6dc8dcf1b42391c071815517fa18c4a24887f1b7616041e996e703b24cbaa5ac1090aee16f45f886dd0aea2fa436685bb0a1a1c04433875328922ff2a53c3571c114e46084857717e215d45f494b517f516f62de835706e238228dbc5770af608bc1084d49a94e3632667c12500a60f3ca7445bd8c3a184cbb681090b7a0a6c14c835b33a6670472f45bda7225db4b4c8d6b021267646a48de71baa66dc6d591b7199e00fc1b98d8f02aa038c2ba857717322e4449a85bc9a935db49c899d70c3a184ca378d6b02121b042ba86af33a62d9453f8b9112660b2431c82490da2542cc6087db0a8236eccd18581170e0e440b784d329c63522cecc1090c2618742bb9337052e0d6cce986130aea182c2bd96890d1a6252cebd391174967566a581ad1a194e469c88d739ad615d42bd8c3103d62a940ec8da9062e310a6a4c10d1ae60a446a4410d808a15ec2bc80a3021a00dace9c35b199d672e3158631198566de309861d052e67047025391aeda5a646b585750af607ac9c88ccf06b637546438dab236e065c0c08cf11ae60964cd9c0952c914e46bb693911c0a0d6ccd953918aea672c2bd81eb05861874309976d28de0424ce0829706b253bcce999b700fe0124cc29390b36f668c0ce857b0af213fccd1819b336d53be0b7854529dd66de2ba857b03d635acb4f819f02de1534ce959b39ad666dccd959d39592560c65159cb9992560c5734ccf8c1616dca188cceb3870924c60576db38e5a645348575166a184c3058b1915e65db4ac18dab0b6e670c1ad868caedb5db459a59c18aee15ec1198210b36715d430594311886331c5728ccf2b0516f6cd985bd26bd66de18b8df4ada7061c2694d719a9e358c2ce8d569a9335b46a482e31ae1529ea538d88ad3366dcb4c85770af6042413182152da6373acdbc5770af604241318215336e07d4ce559b7ad3215dc1d25699ad320b242bb857531fa1f6c9f393871106513c65e944919a95a662bb857b0212098c10a99b71b9e5a6413181090aea15dc0fa99c1197a637ccbd59b78aee15ec0848263042a66dcce5c35b1b8166de2ba857703ea32f466a86312f562e626b5c36d1ad55b4e1d281f5163135aeb698e5f0212666ccdb835506d25b4c6b599c32f7b373cbde8e08b38715d42bb8b3b168216e459a59c199a62fec0fa8b44b36f184c30e836906aa0a5acd8cd9b1a8233f4af88d5eb21b66dc70e57d3b362364a667d7d30aea15dc0dc990d199d564eac983db07b238b2ac9d5931c8966fe1e783cd1c8959fe2ba85792cfd66de71a859d1b8d66c66c4859d1b3d5da631886d12ed2537acd7c3d507b63842ccdc5770af65a02cc9c96f147207d448159879cbe386c2bf8db8b05f5a746cf57bd84d6378abb6c1d914d15b4e2bb8109047e15d42f6808b0651560eaaa988d2c5d4e4630d85750c16010c50f88c51266560c0ec9391138d5a861f7823d30355a662ba857733b62b4a9c8cdb119d2105c6d647d799e61064707410982124e4411f87d7330a184c305836906da1a429fec75328914e4608487d71ad7184c305836933a928862ba8577047e2882685d66d075528861f485ec8fe3339c6c582591b0d1f2e2bd857900f660ba2b7d3910e0512666a48d0b034e35a2217c233041d0ece6b58d6f04b233921c1c3ef30350c360438085303504263eb86b70d8604241c1837306b20c3418443838d6e1b0c15e836306110c3630985750c1615dc348868d07da2882084d9c7061a4ff43e596992da615d4084833506b60e0cccd8c308707))))) (q (q (q (ReplayFast.packedGroup 6 0x2d43b587670ee6031c13183b9334e36241368d8b0f431a1c9cd43b98efe1f8c0268d9f079e1e846cb84bf1a5a57246a583b91b1a0544115942a87730ee4706c2f733350ee66cf83cf075a5f4c6c483b904e6135c3fc8d8e8f430f3c3d0804d0d821abc2869793099e3634b518d87044a5e646a5810b29c65d5c16e82f71b1e5d146c44df9875a0304309861b2a5d37a62ba857907d2375e2a883aa9b8738f426d8d5c9b5b1b042ba85790d5e66541d54d918c3615d43058579088a0eac03c99971aeb04a44b44d558182184c30d857726ae11a427d85809a6f397cccf8e389a2f59fc02486130c361b04361857700b64d5ca398469098a13ec08e45c78aea15e41f285c698c71b4431898fa977f0574ab3479780ae044c3cb491d8d8215d42bc86af07d2342a468c3e109110c7e62c816f181500460088d3703360c7c9a4480f8d6e1b041c5c05700b6141a18fc0111a6e0e2c18f47d7b1d62ac21c5c38b1c2a13bc3eb8d54871738540088d370d6e1b0cb928d55101e4e440b1838b062223447088c630ab523469c880111a6e058cb23438b802234dcb928d551b2223441c581771ae9234670a96851c1a203c6e180111a6e5c946aa8d911c26184c30d861d0aee2efc02a8d1708ce33cc2ce8e192d3224746f4868705c6375ca3788d099e727b42a28a32977f38542ad96851c1a203c6e180111a6e5c946aa8d911c2601142bb812927161d6467997a31c3216745df8e1b05ce1cec6fc4bbf97ae150c5df4cf39bd2004469b97251aaa203c6e182e302960114094938b1c2a5a1470686130c3615d42bd96fb03d236b4b5a81c70fde147c707846707de026c70c8cf301c25b8a407c0111a6e5c946aa8e1500b238449c88163101d4e460088d372e4a35546c893498d821abc2654d918022364469b4e11802234dc02299a31b23063c6bac7d71b21203eb4280592e4a0114309861b0ab635d411882a90fde119c094880e9aeb5becb484bf180aa549244ec6892bcd1fbe0b1971c8faf004469b81a1034e35d40868d168f0f042cb74435d8d06179a18fc18d1b21043602a810c83b715dc2bc99768023004418f8de9044e088c9c8401180220c7c6f4815103b6355407f835d024651e407f804f1c1e0c7c6f48151007a15dc2bc877b0f021e1c9b183c72d660f2c70683c509ae04d416e82e33382370a0edc0111c1e0c7c6f48151007a015c44e8bf10f021fbc0ed8d17009a1d6c3b499c71b5a0b4cb7681231aea03f43cb8cf32e9a1f5ca5a47978af615e4021996083b715d42bd94e917e21e047088dd70022383c3f7889d00ae0c7c6f48151007a0b4cb7681231aea002400a96d70eb6010c3cb8cf304b2076a708c057063e37a40a896b91b5a0b4cb7681231aea03f4b6b807d2f1a667409d4bf1802251e45f84d6b845e0a141544bf1807a0044707889d063e37a40a89363009a345c0298e0d08ba385244ec3c707ae0f2c5f88e10802300446ba889d1b22068ca53489d9ad64d246d680111aea040418f8de902a20d7409187810eda375c0c88cf304b222729a4c0111aea040418f8de902a20d7409187830fa215d4b5c81e71bae370c9a482df1bf20d9c70d489d812a037c059435d863e37a42ba857b2b490046008835d1b21004600880d7294d004618f8de9113a15d42bd80112b4b0b4ca74c1eb1b5922762ba8577042e08ac1138e191bae1a1c1f685ea802353a46fc95a50ed6671c00883651c35004618f811f0d5e36b46f481510d82375c00896d319e5004601e82590166570444e80112b861d6aad2c31f1bd20544b8f478990ce1c0218fc789063e364470d83611bf253a60d594a79c2a115468b431f863e0d7608f86c10d5e0d723d9c28729510c7e3d98d91063e1da46ba94a719e653a41ba8dd6a9d3037ca7496baa94f06446c887b39aea0c7ca1397028f1300f43c48dc300a251e41b48dd70436529c6c8814f2b4a098c1368d172d82592ca5387891b860da46eb821b00a21ecc01e8cf329d26462b25c3691bae1e246e1803d00a20c7ca3c821b294e36440a795a504da345c02a8263284e15ec2bc94a9014601ec01b80fd2f4d5696707964b0f664d7aa74c5750af60964ad28daca96b062470954a7832233cc18f94790ed205ec0ca8d751c261f5cb9a54799c1e1fbe07080e519e606446c847b3878e52d23c4d99b05ee35541798df9035236441bc8e1a863f047c36086af063e666c17b82f31aaa37e40d481af1b2235d41aec17d09a50c7e01e8dc300a21ecc6aa8147294e5b9c3ad831f0f12383a18fcdc30f6635540a394a7007a0144b73875b0fde0c7c67980df01ba0d723f7c7ef07d60f7c1f68e111c1a386426d859d07711e2607380e506bb375c1ba8d90863f010c6e187b31aaa051ca53803d00a21e24b73875b023e1adc36086c30d7a15dc35794e91c225a5ca3c8e0d063e0b9c6fc835d1bae038c06c8d911a2e015404d81792d6d53a66e187b31aaa051ca53803d00a21e24b73875b02ce53a426b851ea9d303fc0a3813505ce37e41ae94e91bad5b9e1e394b52d3238641e78e0d089e3852b4cc23f330952d62ba857729693736068802b02751ece3d98df91b9a0d746eb4dcd8f6637e46e694e981c653a26e6cdc304361ecc6fc8dc300a200f42ba85772d321d6c1e38dccad33053ca74c35f1b2152d6b8496b298c71cec70d47b39b86) (ReplayFast.packedGroup 6 0x15d42bb8684824700440c980971a1a049c1af83e9303636346c582271b2a039c6968151007a15e42ba83e907560154024861b0c1615ec11982391b12361c400805103ee365c25b8445013600dc07e81230f021e0c9b196e526aa0b8c2448d4a83ef01446c580e71a5a00f428683d7123a08c4a0741278aea15e41af83e907560154024861b0c1615ec25f84c51b2e0ee46ca844507ae03a404d80370216049c6a593cb2d16053410b823f046608f46c38d8d1b12362c01f82e3038e039c0fb43b98af215d41af84bf1b2e0fa41d5840b0aee171c341845112961e8467385eb1b2636346c58231042e014c1e6815907710d7e1af8777097e365c6ca84c50aba36623bbcd9f1b2a0f64696877719ce03843bc87a302a2054c6c699211b2d1e8ece38d871ad636240e380511b3e089401f80490eb6509c3d195b51ad11e8e6b58d8901da015405196d71a9607dc17387b31b1d1de66ca877719ce03846968d9f07b2671c6c38225007e015402486130c165b3c34787f111761de4b6b82371a951de645d8ce71a5a35a4b5d876b033e50ac25b96cc8eef34b43bb8145028e054c6a58d9707ce147c2778d9a8eef01542bc857b0092026c01b80fd1a5a36546cf99c71b0e1b04357877701ce362c6b58d89038e5b0413187790f46048c3bd879f2bf2364c1ee84892cda57323d1c37710011de636086c3030a04723bbcd9f338e361c1128d9507b21ddc02a85790af6012404d803701fa38ac69647778d8215d42bc86af00a6013c6c98d4b07ba1224685446380aa012430d85750c1615e41f384b702ce0eaccd684448773037c98b435f88aa366a0c9c09703263682137c5c707ca1e841188ce71b16037c2ba85790756102c25f96991a5a36340a880b90ed61dfc092968b100108c62ba857b2d121fc20c9c011032609bc1f384b7097e36b4024861b0c161114309861b0d821b0c2bd85792bba349402a809b006e05e408e848909de118a0c9c011032608c42bc857507d20eac2bb978284630fa4118419384de34940c98e58857b15dcb5296c68327117415e817d031e064c7148e391c8e397c6818d851a8e014c07081012df208ac1148df706ea378a15ece471c72157472942318c361b042ba860b0af21abc1d595850aa208c2137cd2508aa3962118c18b0889031e3149622812f004404b80c71b2608c42278d9a846315d42bc83dd075615dc9ab805b0182184c30d86c10d5e11a4b4284fb1a9608c4b3687d31aaa35a2118c40b0c36182c67384452e9a13143b598f91a59031e00885750af208c41f2967f0b8e0eac205826f19ea0354049974d0ece1dcc06380c10d821abc15e8d5700ae35d4267877706b237ea15ed74d0ed61dfc0d695c91aee05dc69c426f87ca171cb3f80c1009205ec02d86b70d821b0c35e86af28e604a4267848928ed08c600880c104620304309861b08ce184c30d86c10aea15e435783dd08d20eacb429584812f00446fc8097077108c60c5818f1b21025e15e80970c360eb43099372812f1b042ba85790d5e0f94b3f83ab0816025cba6876b0ece1dfc3b995af046209bc267877706be1de41b183671bc51de66ea8d351bce5ae4bc38daa8eef0cd41a481092e665e92137c231012e15d42bc83e50756102cba687670ee656bc35b861304de0cd41a481b102121d040bb837b1add09be118826f0eee0d7e1ba835f1ba91dde6e983631bcd09be25f99bf012e15d42bc83e50756102cba687670ee656bc13187690ed6035401d804d009215ec1379415055207a4a1f875b0fc6052c6ad426f809a030403b82170eb61f8c0a58d5b021625a2118c0970aea15e41f283ab08165d343b387732b5e098c3b5877f0ed2035401d804d018215dc2bd826f04da1ddcb53820f046208b410b8df51b6e1f8cbc38e45097e35123bbc3cf04521d6c3bb815106b20dac6f347778b8e01242bb857b0eee1de402b9473021634bc69a830104291de62e380490ef212fc094947300b237240a68d4e8eef05143bb81770ef315dc2bd8d2f1a52083c118814b1a651dde089813b02ee34bc1808d34812f171c680877719da05ec04b4237828e645a04bc3e50b8e01246728097035a338a04bcce5012e08a406c83cf01ee01340608057282a0574a3980fd02163384715815119de4d2c11b8ceb19d209b40e380c72bf21e8c3bc4d3183620d8c67847778b8e1dd61bd8d02857b0eb41f482bd01aa036469885c70f4233b215ec5750af20fa41d5840b075a0af43b587772e9a34c42e387a119da36f406380970ee936f6131826d334e33aa698c0c11c1d0af61d680c1057a024c04b8e0f0b8e1dd60bd8ce4857b03041d68dbd1a6215d42bc83e90756102c02680c70ef21dd43dc8769016a383c2e38ced1c221a0c33382b3057a086c6754e118efe15d41f485770bd6527c10b823919de33a401f97870fc6338425f8cf89c1f184c30d84669b7b0fa4309861b0f42119a698c263334e34c46e3826d04e637641b18dfc9a63098ccd383e90b8e1e84698803b19d609b467647a18aea15dc3d04d319a62098ccd3877f009a36f41378dc106be36fc11387e31b9212fc69797872d163692698c04d04da09cccc786871baa34c41af8dd29a631dfc2ba857b043a1f8c6ed84bf1a625e1cb448da68fc70f34bc843b98aea15dc2bc8d9507ca59fc2e383ab19ce102c01d809301aa)) (q (ReplayFast.packedGroup 6 0x3442141c26f012e035c0a7803d0022003c1f3860b096e12fc6d6861b019211143d0840b0aee15ec0d381ab19c6049c6b18d532e9a0a0c3b48d731a9d09be3058011001e12dc25f8dad0c36032422280971a82115468381a7034608f669497011a550326008800f096e12fc04b85c7019207de69f85611a7503260c28011001e12dc04b80c903ee158468f81a31af907de04b80110b8e0324137814f030a15ec2ba95a7001e12dc1f38db11a3635e40268e311c725a140fb85bf1c6a08941e7876e8193025c0a7818501e200442e3800f096e0f9c25f80490d821b0c02a809b1ad64e2c07e811d02c2122404787790b7e085c11e80c91c560f2c1e78e348193025c0a78011001e0154024809b271603f409087830fa264842bd85752b4e171c07280c91b620b4c6f6428787964d8a0afc3cf26c5032607880110b8e025c03380e504de37b404d8d6b063a371c16f80d1050e37f2007c0c9002237a400740178aea15ecb5595a7287d003e0078017043e0aa404b815f001e005c11282a9042e383415e42f3ad46369a15ed99b05e6025c1dc8dab035235320afc15f2d56353c0d08d6d034e06a4688810d1b81057e70696a3287d005e00782a92d46005a086c0ed0f65005e04b943f33360bcc17b8e050352358a007c15f00220324b3f9593012e15dc72082bd19f2003c9ab84fb098a356caf896a8801f0aa418982bd021a057c67c809700220324b3f8e2d01ca564c1af8e1f002e102c00880c92cfe025c26296c52d521d6c3b480b5001e38aa00bc09700220324b3f8e2d01ca15d42bc83ab098a022cb6296a900de57c43b787f71c56356cb6a80172ace135cb9842bd812e0044064967f02be38b407282a92b2615d42bc84c508725b14b5483ab07ba0d7c3b781872da9057e1548011019259fc04b81bb2d06158c0af80e306ee37620afc0970ac60aa400880c92cfe564c15e835f02ae1e8c01e875b00de509c3fb815f0ede5b543f1818719ed1f8e70e97a72be2005c6ac83b72be664323dcd98b01691e8e04b8011019259fc26296a88b475d543ad410d807e00ec086435f8ef23834b4d415f89ae025c0ab80112cfe387402984db1ab2057cab38d790ede131469d42bd80220af406442a98192004426285a30552025c1af967f2b261e8c3dc8e2d1a7a33e407281871c5604046bd47b98ac6067467b47a3802215d42bc86c10d5e0324262958507560f74b3f809700a6387c2b18e1c8edf040471545a38aea15ec10b85a3045608940f48da88b47085c2ba857b1bea088c0f48db6857b15d42bc83dd1bad0aa604b835f00220324b3f95930aee3904b5682a92d520af46f7822b0b46387c9ab84fb2be2356a2d1c22b012e037401d85750af6014c3ad94272f0e07ac6d942bd812e0044064967f2d5a0aa4b548e4101ba00ec1af95930092158c6f6822b057a168c70e80530eb6509c309861b2b92356402b96d708cd168e04b80110aee4d5c27d95f11ab10af604b8011019259fc72080dd015e5b5415e8e1d08ba345a15ec1012c510aa600884c50191064e1148221044e36dcb518df4821b33a4b518cee8193025c00880490d8215d42bb85790d5e03241f483ab099e04ac205968b021a171c0bf80bd0b46064c2f5934300ae015402580590cce247413782a91c5a36cc70f8dc9079600fcac842a98ac635e40d08d58821b03242bc80110aea0fa41d580970c36182c22287a1021a376c2af8ddc821b043404b80c900220fa430585750af20eac30d84450f422e4c360968b0d5e133c094840b025601242bd82bd0552015c01b8091016a1dbc3dc968b331e1e8c34182591b711e8ebc4998e8d0b199c2f342a98022012406483e90aea15e41d586c10d5e133c095968b0c16186c22282bd021a025c3d08b93081615dcb4b891d26ae0aa46ad8db304b202e43b787b90d0a37bc50e82af0cce069c0d08263334a3474a548d7a8d0b15dc4a58e46857b1e842ba8577042e50cc110821b0bd636a4c238da485530aa412c855f1b690aa6b4d9317079a157c710410d8552025a064c6850d821abc267812901920af404b87e3021a1e8a3f1c0110092015c36086af099e171c35b947308a25c9422a8500857b1b0435784cf0192015c0608a5281931a1436086af099e04a409585750af61f8c0f580970aee0044b4b935712d22474b4d85c701920aa667c855f19f5032600885c7057a025c06b85750af20f941d5840b0092184c2bb857b2e9a1daca158217287e0aa402c8211006e023c07c80c9034e50cc1798d508fc71a1436086af099e04a40958181012e00442e386c10d5e133c2bb969726ae25a43f187a3012e037401d857700220f94b4b93572d3615d42bc83ab0816171c024857b00aa03bc01b808f0122085c40047e399be338c08687e29727038c06e8cec900324744004969b37e387c1ed8e26923b055c0a48d5a90031d6c3b480b519c61f8e0d08ce48f4734742af8d1e8ef3014c0288dc48eef370c7104685ad1e025a2d1c08d00ee064a1dcc5750af607a21afc15702aa37ba15ec03f007633a2154c217055250fa137c0e52da108c66df85a31bcd064e02486c10aea182c2bc86af0756133cc6681292715049e6b183cf1aad048e2bb96c7057a1e9c2e58b92812f025c1b98192812f064c04b80110d821abc686835f07d2049c0fb8a21024659fc13784ce83ef) (q (ReplayFast.packedGroup 6 0x14482d804d1e120a1483582312136169c85b823d0c7e18f40f395cd20963a1412c88ad0afe0a26848828387ba0e1211ed09b00a2416c2d390b7009a3c2414888d5210e0a14835823d0cde09be22890a2847b255c1a38a42846301347848231019a0134784823101de428c0748e8501da41ac042805120b6426c11e82132c4e16a42d3904b216e1a3c12c81fb117508f60268f09213635846af8289009a3c2411880ed00a2416c11e80ef2146021484d8619039e083c2d390b70d1e07ec478834d1322290c1e1886b0dca275a11ec23d009a3c2484d8d611abe0a2211ec04d1e1208c4076908701de428c042805120b6426c30c81cf0bd2083c2d390b70d1e07ec4788a43067e2642118c04d1e12426c6b08d5f0462117c3be41fb83f608ee337906a84630134784805120b6426c6b08d5f051a0a220fdc667009a3c24028905b03ef03b411782850581076eb0295b12dd9049e31c98d881eb12c426086c681931924318975a802300440cb8011033a025e00783910d821abc2694065801e0e4436086af09a10056021857b0af22fc2008c1bf001e0e4436086af0192037c04b80112fd2362a008c0f5012e5a5c0ed81bf001e0e442ba8577002207dc00a82dd236e0dd46a58d971b3e5f4c6c984db024d00560fb80c901aa06fc00a8d6b06ea343200ac1f701ea004404b969703b606fc032806900ce003c11883751b2e3624be98d9306fe136c1db846b0fea00540fd423183ee06fc1ba8d4a83ef03d400880972d2e076c06480d5037e15dcad691b703ee08f41188d5b1ac635446b8823a847b36342bb8d971b3e5f4c11dc6ff17d908c6ad691b700225a5c0ed857706f65a545f68bcf2b1e136c3f984551a3107dead691b71a9207dc1bd8d6505c6373a0fbd5ad236e0d8c11840f58192037c07081bf1b2a37641bd8e38812f032407080971c7203840df8d9501be0dec6ec4097812e032406f80d51a2611546ef409783ee032406a80d3012e11441bd8d24812f0dd404b80112b5a46dc11d8d231a321674688409780220fac04b837501ea08ee1f586b70d82577422a850a81eb56b400785750aee34246918d111a2a0b8c4a88be1129a15fc07a82351a1d025e00785750aee35ac04b8d23008e28242bf8d0e83ef032406a81bf1a1a11540df8d9a824f3204b5c969c8193032467a81bf19ce003c1c886c10d5e049c0c784cb2d0a33f2093c6c1001e0e4435780c919ea33f4b4284d08193049c67e80c908aa337a064c0c919c2003c1bf8ce300d2036c06c8cf719da004468081f70afe5ae467441f7801e0e643f587852b910326064812799ee039c67681bf0eea339a064c1bf19ce032466f80d919da05dc6988ce48193115467e409780b246dc11d95ac80230fb43d0400f8022025c064800f1726171c11e400f812e004400784bf096e0a0c3058dad0c3611140fb814f0192102c2ba857b04de049c10b83b906be0bcc231876b0efe0494ae484fb03d20d74a1f8a151c1a358a179c229045608941798dd28773182c008800f096e12fc6d6861b088a03246768229087109be14181f70022003c25b84bf1b5a102c04b826f06be33f4b428cf484df025c008800f097e12dc141860b1b5a186c222826f034e004400783e70772388c2448d5e87735a146ab97011aed049e04b8011001e12fc25b82830772182c6d6861b088a07dc0a7803d0816014c1d6875b079e10e41af84630ed61dfcae484fb06ba360c72b9701024d13ee72c8d652e023612231c0970022003c25b84bf1b5a102c305861b088a10e406485750af65d34a9f846306ba5a24cd444639a46115472b435d8aea15dc1ae44398aea15dc681835d1a010a0e04b8011001e0f9c2e3828302c210e42b08e3109de147a21cc011001e07dc04b85c705061e5c21c97030f0212dc1f384890b7e014c0b08057029e00f40248e2f0796068c9b18d1f042e66b2141c0110b8e025c0fb814f007a032400784b708c61e041418e2f1bba35740278e4b2d0a16fc1e593630452089c7278a211be10a0e00885c708c61e0c3e88781012e07dc0a780c9001e12dc2b08dd91ab238c402796850b7e0a0c6f6822709f60c740d381a903420b8c68d8dfd0872371c07497468507025c0fb814f007a00445108e350506057a27dc5750af60b4c0f58db088c707dc04b84630ac257246ac446383ee004400784b72b9235721dcc011001e07dc04b94272e0612dc25f8dad08160aa4ae483b90b8e10e43cb8d590ac2357221cc011001e12dc04b8d790ac235f21dcc00f19ca338cb808cfc85531da4a1387b88507032400780110c2618742bb857b042e5aac23182113006083a11ec0c9012e03940718dd883ef004400784b7097e025c0fb8011001e12fc11e8d0708aa350211ec0970022003c25f81a7034608f46a0426f801e09bc68c96851a4109be22884551c450326008800f07ce182c25b84bf1b5a186c06484450f42025c0dd804904de01542288d6b2d7250fc15484552dae395c71183cf336109be137828305510d7e06e9703057b55bcb9a42a98022003c25b84bf019260ec04b426f84de004400784b7097e36b430d80c908160f9c3098d2119fa5d343b5846d0efe1224ae48d5e850709bc008800f07ce182c25b84bf1b5a186c06484450f4203e404b80492d0a5c041418cdf1a46346468483cf2be208ac10f8d152e52) (ReplayFast.packedGroup 6 0x42412b84390fd6150c36686db0ae21c3c01c88bb28c6532440a8819103e21944039419111e4f645188429115614449e2959d0faa1c142b284e105ca0f2c2e98939058a301245dc1090872095c24788ab117622fc9ec8a30917f2234456cdbb115922ee21c82570b7628c245ac8110212095c21c87eb0db61cac44688891b764e54a3888ad0b6e16ec4558a30915b555449648ab8212556421488a592ee07744a1481191821fae12b810908721b349bd854316020fd43f584d502124f641d293b12aa624e23f5c10908721b6c12b86cd25ee4f8c4bb443984ae0ee408489bf1492152436894df10ee4bac3f189f516024f644ed8a292762554c4ae42578fd60ee408487250e1e01ec02180470092020421c8a13137e1b5c2cc87f30e96189c0dc848b04ae22f221cc1090fd60ee4392807b008e012404084390dae16643f9874b0cfe189c24585411022270c45189b70d96548c43b886ba5d6626a408c70f0086011c024881110d628ec12bc64908e63b548ec92a71c6e19c42098257273121ae36d804500921b2c977887d10ee20749d987010faa1434268848d093a126ca3189ca9023230445c92ef0c922006239965488731fac1dc807f010226ac21c85ed1432042436d807d003a1b2c977887d103a1c043ea850d139e126c37a83c32762522a3f5c5b70873012402395a314260ee44d58a1925de21dc975810927b22824214955312910ee60848725008601241dc983d0e950ee60848047261e0ee42db8439100228642e587eb14752006084856f07711fae31f94308adf10e42db8047261e1c940218049307a15bc3f5854530b220044e78a0d2ab2170450448018b6e172c2dd89d52ab22b523f5c9ef0b9627922b7c54b0f7110e62db8047261e01f40228043009202045098a490da260f43d38a292ab2276c28f966b099a152c4fa43b980860124c1e807f0102011c98785f100fa011402483b91492154426692e50a3e151498989f48773011c03f8081261e17c48f28045201a042436d83b914762834318823d12450ee60238045261e042402483b914321544266850d2d950ee608486490c565d6c084423d8d960b4c2b74109808a011c03f8081077229440848a410fd608f44e3930f143e17c4366843914b224cc3a5900d23ca0b4cacf94488cff01f402280490102204221cc3b914a21b743708439146d08f61dc8933077204245208a5114b21b2c3f5807f010219fc50083f50a8e65fc43e8877103a4eccbd4823d12d61b5c2f88429146e191c1a58c348fd701f403d8047009201fc04085b70b96568ca03423d87722944365804500921494246869f047919fe1dc81091482294452c86cb093a1524c5d88810eaa1fac36b867e8fd72944520840b00f601fc0408a1f0be2172c245874b08e64b52084c3b90cb224cc52c88010212271c3f185471401042608487eb0a8a2802408c4cd2c3e134a400c3b914a21fcc50f86cd118a549c43f8dbb2aaa16dc527842912d60b0c18b98bc8fe7011c02486d70c7a16623f5c54b18764d1a3f1c54d0f7301f40228049010263a426647b38ae2506a340c07d008a012404086ab0d011e8e28886df0e091e8640894708f2f16dcad147858a3e13323bac62b0e411a0635c86f10b8f147c26843b98772011402484cd00fa02042e343b98d0215442a685410771171ec7f851e87730ee44be89a70c6e27d445589150d964bbcc618249058a21dc440894731824c943aa9869066227bc0d293d087730ee40b78971132a1b2c58085c687734cc43ba8819110250dc1dc89be8eeb14a42df83f512e11a062a8854d0a8227ec4e183f5118224b44cc82c502de5e7c9f1467f88e650d22e3d8ff12ed16fe9f1860532990ee636583b88b5318dca4845a7835a40f227dc6c509a5122635586b909a511ae8608f2b2061118e11283d52be110e6214896a87bb05547f043b9a5de548c45143858d9659921bac947122a0c5c4fa42b192ca24b418b8a48851318e4ce1426f871a4efa11ed4c709a108c602c80550c46185c14f41fb80a2013484d905b1e1208c411e83751d0a09bc31f864103ce0ee482590b7051241ac12c88bb115a07ec2bf90a308624242144c0ed30dd09be118909b04de18f414482b12146014482d823104de18f40f3904b06ea3a1420b88a5135a09642bf906b0cfe42da158c05120b608c4137863d03ce412c1ba8e8521360f7c340867d070a41ac85b909104b215fc456426f809a3c2484d826f056242dc0fd83dc85630ac41ba8e85047a08c40268f0900a2416c11985870b1242448258417114a096483580ed05810f761ba8e851372105c20c9091216212dc8558563032a40f2158c3751d0a014482d909b03ce0ee482590b703f6283c4dc857f05620e1484843b984660f8c2d385ea847b08f41ba8e84847b08f40268f0900a2416c142906b04b25bfc8254375809a3c2411895a1033a064485190b10ac240f2158c3df07ba428c20b9090847b014482d823d04165fc402988c7271e22d211ec05120b608f499b904b009a3c241489087050a41ac15882591d0a06140c89023034a40f2158c2b1047a0134784805120b60a441188609213622d445d8375118e1d1c37888bf12b6170485b437580a2014c9c742b180a2416c11e933720960134784828520d6098c118800700ba0184333863f2b9a3a1412c82b0847b)))) (q (q (ReplayFast.packedGroup 6 0x1f409e830b0d661b1403e8045009202042e342b1816201f400e801b010223ec2b787852e66277c52482b10de6617c28f89fb02ea2664288816f2a8d1e161a682b08adf0c5451d80c9003602c403d80d111f6192c330856f0aae15644fd89df091e292436785110dbe1c14436886710ca21bc3d7882d272a200c3aa94632b3a137c4e183ad07f2119c23786750ad617e40d381a92ee519fe1a181332116418c1bb90708adf006c058807b01a223ec325866100fa00742b78335069a259409d89990cfe28c437794db2ed60d847af467f8dd61f1a2b7c6810e8d095e1699124819303241ad856e819300e4499892d1156249418a89230c5601f400e80812e66244428f813d0a2219fc377985f122a4edcb32890d0b6e032412b467f803602c403d80d1124a0c54491807f0102247c2f785c1252a3e140d990ac8adf19fc488856f0162232c496803912661984bf78741122a0d342a2848f120a4fdc485467f80724e74499456f862a248c05888cb007224cc00f807f01021bbc379820f123e24942f7948712090c5601c83150ade61a43f98a1e8adf0c5442f856f007201f403d807f01021fcc3c294068adf19fc2b782c301621fcc473898313ca0cdca77467f8fe6252218ac85f062a2264c34867f12ca225449c478580fa011402480810a9a58ec3c24899862a19fc42f803914b2268444ac63130e119fe01c80b111fe61a4466431590be1b54058801f00fe0b74161820d062a23d418b867f0f7a226233fc039016223fc2db85bb2fea23aa18ac07f00fa0b74194885f05861b542be88a1112a29244ca86310496510c19b9975117a1f6c3ec867f03b236ec3d487bb0b0a0b6cc6e8261300a0f540a883152e2a38aa450c2dd0072228452c89a10c625154bd548a19142266419b98df118122863a48317008e46fc318889b81620b74a2997ab1141217e44d8039126661a449688ab124a241405888cb0c72091445a885f121522a617091fc90bf1b84496870d0162232c022804928860b2419b87d9318222a42a0857110be134a45cc549318522d63648039016224cc49688cb113661a431c8245120a5eec48548b38de60d343a04277849609da449c6d52a692046058824b0492226233fca13132a560c45e4595854a2302264c6d7008e0124c1a85970c4e5efa133c419246900e61338039125a292436d84c9133115be3f98a1889930b14ad54267807202c447d40c9808e01242ca4043867e204201cc0b1008600e443b92eb116a15440644039808603242a0803931761b4c2a8890c808703242a080390c56010c43f8720808701ec04080390cce102c245804308e61c943a58ed500924a9c209804723b238dc32480c90a8215bc315870f016220b441f86710cea16dc2bf95a31426239c13384c88adf18ac2b78888819300e4333872500f60204064840b09161d2c2a4847325a115be3a98720819315bc01c867f137e1b5c06489aa8adf020401c86670092010c21e8047261e0114266872500fa01fc3a5851f0be2135c2b792e7255a113cb7792c48fd7113c2d640398072248c36987eb27f621dc97580b111de22cc0dc40398fe622ec3f586370072514445089830ae2194431b870f048a4d9ca26887f121636ec3d4883f03b24bf4209826080731fac31b80b10072224c465889911ce234c45c887903b2092437382c510fe21f46dd87a90f76207497e955504b66014cd582db072608ac0a8993f26c922ee36886d3115122e605886db11e9228e37296688fd71fac45c9845114522e63f588b89023092ccc047eb915620443f5887910ee4bac0589845116b26fc46c88b38db655323f5c04300921faa455c6cb0da62492454c7f31235227e19f885a902302c4477944d131d1faec1e890c8f7302c400f89d530ba289a3d8d3c10f6262ea2e9d32525d60d0435045d19f823ff42b190028873192433943b9aa4e50a497e4237809e08da172c6d127f5095e48d85cb124504261fa854727ad02c6022804900fe02041dc82570afa10e405885d10b6e17b445189c3021213342a0991d03b22432084c10900fa020428f93b105c917461dc80b104ae10e408486db0ba210a44d985bb27b21fac4e145d1877202c421c810905cb24fc0ee897081630b9440885b704ae10e42dd85d1115602c42a689148ba301f40228049010213343dc851f2ab227aa058c43904ae20442dd85b705ca042436d80b1085215344f540b1a5de21f43dd85bb0b6e1b340589559116625340ec82c7862e0b0c16b40b180fe01f419492ef10fa20742e985d10d9a007409f82c7016215341ba42c7913e4bd445440b183b24bbc43e881d0a921b3402280430072011cc5e8ead1f921c1482282c3058e02c40a38511115b013ca3f48ab85ca1f8c4fd481190220b9421c81090fc6251c0ee897c914b0764c8e481185ca042421c86db04ae20449ec872b066a229424e87b90a8222ac51888b3323a076448f48ab80fa011400e804901024ec428f84d10d6604f4ab448a582120d044be48118fd622fc46047eb8d9a0114024888b111220743a9870129be1434270c54109990b96172833511690b9640887eb04ae10e436681090db615f4022804900fe020417285b70bda138445587010e06143418988a509a2307c15848a582121b6c362849b2f822292455c257115a21b2270d47129361f52172c8b51022) (q (ReplayFast.packedGroup 6 0x41e38881068f7b1bd4614472f8daa1ef22b7c6d32f411116367963687fb0104b864045882e5e3c3b580b5000e004c022431185ee1642143c0e5050d097620b856e824f469c94f81ab1f21030e3a99307058a584c2fc832a80e30c4418481172f85000e02a805b08ca030c001855b0806119cbcb86570cba01c44798ad506921cbc4448753147a512450883fd287626ea038c05500b6228406184650006156c201979708ce1914038825d27b222346dd88890ea6049c371972d02d211144ce47c58302133a222c8fd195a0b1449741278c564fec09388db12e661c448741278c561b8c21f83912c320ff445781271309097606180710006016c02a84650ab6100c233865d0c8a274c3728a33116e049c1d240718186000c02d805508ca156c20184670cba1a5c03893c1111e1d5451986d1088a282c1fe89b480e3016c02a84650186000c2ad84032f2e01c434b93c1111e1d5412e86d3121e111623985491131097647e869b0d2e5cb40b48cad133901c634b805b00aa119406193c1111a20b43d486c90006156c20184670c8a5e5c4508445015e01c447e88c30c5e0914152825d0ce607542db85b90b26286a038c6d12e5a05a49da869b0d2e23a465689848007000c98980c300e226a44fc87c50a9227f23e2c9fd0db618dc365952d068226021d8d3d92aa62542038c00300e2030a1b3d0b51f1a069c8d141f3a16a06b47c6413183463c1a038c05b0936015c09881f307ea0d9c03889970a0e1b6c37c88950e564dec4ce436782de552c9f141f392e607c60b798552a9654543e241318a8615144e240c58dea6072001c3f9276a031402d805508ce197432288a1087e0e44bcb93cf2626030c26b8003026223e4474989b28ae5872098c07900ee17b4aa4888d1b7604c4505961d145904c6aa48889260e4e54446882d270e36ec02a86e303e2279c50b92f3026107c631485b9261a19cc1368f8a826358744c2400380f201dc2f6805b00b2015402b89f111e62b545088add069216ec95e8f8b259e484c859959b0796036c0fa81f10296000a062c05b00aa0fe4233865d2f2e4f3c98980c319e61b8c9da807500e601dc03c81310a8a27c44729411018a27e2098c8fd143628f452680c586925832061c0c326262814062812f8a8a296a062c8b50cae2914332890300aa01cc02b807711920b041528f5120d249540d981a724560d9c8a940c3916a015402d80c31392199448184650ab6296c1fe871b1192288c0b489a5067a6522061c8b50cba28e432b8a450cca240c44b847311764c4c4f180c30a92296a061c05b00b2012c02a8057214248149588f7d025e04c40f981f1075e0ec406280c2917722d432b8a450c5a11cc32e8a390cca240c322805500b6016450287110a860fd490292b11efa1674138980d0ce122d602a805b08ce0fc41fc8403139228142a18a5b14aa4bbc43b93b327c62692455c49b0a0d2286304860f08cd22760d581b3206d226e35586b10a0d226602a805721423df40d38568912b0d1c1a0893c87fb0ff49da486f835606a4784485f80b2015402b834b060e0ddc14a485b8aba4642408c24928824d9a0edc2fd0d8d071e0e381da8fe71184c6a47e389de53423e3c00f19e2105c6fe47c586821a7c353954f0e55168e01d85a28f7318a43158be68f2f0dfc1e483988f0b00ec06a87508d0303740728ed48cff021c04285ee8b2b0fac44e456f81ba5cd2264c3d107b24a8a1bac03d007639ba18ac6df0a22593a174c81d283a1b8418b97a905d216dcbf642b1814621ea09fc47328e24ecc40f882e819318bc12282a504b502c612482c503b21b5431a887f10fa21dc6dd87a90f764c9497e825b300a66ac16d833107aa020611381510edd01fe1618317112501f601f957280f7094406780ac80931f749f38819110614ac2fb8720808f006c02b940a808b010420b83d1296100e60d38e64803f1b4cc63401d8da662ea00dc0c9062a00e400d8a5914825d7401c801b01920c5452080b111fe231415289a10496192c43f87a9105a51ac2648a1e803702c400f88f5003e007400d80c9054a23043159871132900863159870803f007400d80b1003e165447d401f8cc2007c00e862b01921b3c00d80b10042011446988112f7501163158021054a226a010c0b1119a61c449c401d803a0c540dc80b111de0324010895505860c5c370898f10b662c43ec87c50f710086330801f8de60d343a097330add007618a80b111de0cf44c7401b81920c54058801b066a0074477834d12aa263ca7e885b04ee1f643dc941d02661bb4175831703710076158862b00360cd406480b1003a007c1a688cd11a60b0ca7787e311c1007e31583350da65eac32580b1003e01fc1a6820d12720c5c37094b32c820e942db97f4803b0cd405888f52f56265200dc6810cc2006c058807b01a2617c3c2973301920ac4369831500fa011c02480810a3e00744ea89db11ba250c325963f008a4e143cb89ce803b01f4040851f003a04fc03f80b1003e083406486d306ea123c01080c9062a02c40dc88ef12aa0c5c33f4021808a0084040862b0f8e21fc43b882d276614941f885fd270a19d42db846f09c3572c2334375816223841ba867f128d0116022804909c11f1e022804909c262ea3c2d7330cc21bcc3a0856f86da15ba2e3c1ab036640b22b7c6f3003a) (ReplayFast.packedGroup 6 0x2adc376937e92ef54f45448a9b0592092c32d86ef068616d40f797ef157e25dc43449858a8a127455f4895a9b62b2c54d889532e22afa4c1d5510f8526060b4972c92fb15a49ee8720912b22543a48ad1159e2b342a295330d961b7432385c131760e1443f887d156e4e1c40e86f10936598244ad45f14c222541a68a8903ea0b24aa189778fb25074a81939d156d22562cd972319122a2456685e7159e0cdc2e092a090e705f48ac48358d8e132c1c8800e8b3f16e4aaa44d98dbe20d440e95450b3e13643804855acb61f523d9c64f30a51d8618b86e10e0917ee11b904e8beb0fd42a185288b5f022ca7b45ad9d56460420b9194896722843484109912a16b4084854d0ec212cc35c848d0d6215442a089770bea316c6138637170e1b4c162872310fe21f441687b32ff650646518cab0bf6215465884730ce216dc98d95a30c1216ba2fac977112a16b4084854d0ec212342a885410bea2dcca38881911024bbc5d145f58da625f46068873058a17d42fb990a92fb1b4c580497782122e9444a81090a9a32dc2a88c7528e2205462285ad0ec212cc24686b1058a1ecc6648cdd027e1b3caa28cdb10aa33524b8c62d08e664024b5c6372c6a51c244ac1090a9a126c2468551189e31fc64d8b7d0da65474a3148738da60b1444c87228b5f5bfc2d745ad8212126c2a8854d0b5a313c63f88371935007e19b801e8b5b04242a8854d0dbe32d4639883719b9042624d85510a9a22544b881090dca2d9c41b8b74821325c444a85ad0966126c24686b10aa215342a08b7917062dbc4b5810910e61b4432681b9171a21545ca4971912a16b42a68761093612342a885410da625c44b58c5727f621f443b92eb0e4e17eca0c82c5184525c634b86e518f625aea6b966b106e312a4b4d81d1459227e16287b2912b16b42a68cb3091a1504c2a8c4090ab1774c3e45ad8a9a227c2a8848d093625a436d84b30d7215044b5888b1112223c403881d272a1d54288856709be16b444a81a110a9225628886b118b2262c65788950faa16dc2dd987d194122563678b848b5b1b6c288856709ba0eb444a8c591952262c32e85ad195e16dc2ee87010d9a328244ac89510a925ae36d85410e5625ac1a08c2492d71b6c39385fd0e561444a648525103e20542b388070352137a4b4c54118fa615460c489f8a9a1d8424d86c5091a15444b4889f0966123435885510a9a15044b886cb0db625aa4b8c6cb1116222440e875329be4fe4c5d8c5118aa54843ea496b92d61c9c43b958c92d7200c36586db0a22137ca67872b0352159a44fc6cb0db62dd462392ef10fa21dc40e92eb264a303c0ee889f058a590c5e38b1f2a8a0cd4be08c7692d3150424694e092cb6124267495d8df21bdc9ab495b84b25af23a7c1013379002e006800b0012001c3a795ba881f18b4416840f107d255e070973492ab1b6c39342ed89464c442a9891505d92546b99813c929b17cc395872d103255922f9c88f2ada17cc9d28cd112a225343968651128517ce447956d110215142f9494b8d4e0cb22f9c72b0dca4e94395872d107a1a5c2f986510e46252a4a8c88f2ad52536447883c9297250c6684947928e2c4a4a4cc2d16c25554550494797624ec460a4943992e2d0c9d88bf8927f4ba410582bb06964efc2288294927b5f2c1834939845a605a499c0a1017d24b61f6848a924b1bdc32e981d32be0f0caac82090466245435f8905080a221c23683ed01de02943be95ef0c825d0248ad55932be08cc10483c30dee1974c0e89150a02632c09c816111f6006c23649238cc217a2458c2a52fb5204638899148b0b1b4c01f803d312509861308a2e884720743ea42618b0a26c431b8041007600fc2a4881110fe1fec3d484230c0a098445848118b0a50ec4d84585924a2044512892313d2120431f83f90a8210fc1d4849d140e64243188585146a0e942e9882892472044512848107f222c431c89250a824ed450385850fc221f44914925902224945124585807e01043688584924b00fc02099252ed2281a408c925102215244d84925902226c4315803b00821c8443f87fb08e6107a408c62b0cce0fe41d2892513d222c401d803f049209843d287a9264a21fc408872102d21504b964925944a18ac01d803f1162092413087a910fe248e2a287208037006ca02491f8036668a48ec01b18d5246e00d9318922b006ca89491180365f5a486c01b301512a600d84a88a77006c29d44ff803613fa485c01b2655241600d94748573006c15c48ff803651da47dc01b275123d600d93928a13006c28448f380364e2a478c01b268500de00d8036811f006c047426791e2099c9228417246d099e20d826691e33ae475b84151d6923be10d822723d923ae10d82271e8d23a60a583fc83f31b040fc800e888b111443248e78e2a6192470c29d2de1237636086b90d7e1ac4c5748d9acbe65a2469c01b07d64fca3afc75f036606ac820427f867209fa3a7c03d0e9d0a1e0298286919b0d0c9e948118c722042154c0dd0551007e162801e8f3b1b943ce48cb8d8a332a462c6d3317922d63a488b4827f150c09f48c18da666aa176c55305d922fe1e4973880f7101403d44a5894a2fca45ec5572a3d129e16784a683f7013c0fd48bb8c7e593245bc33d311522d643098a8915f1b6cb0648998e2254a244ac6e52981))) (q (ReplayFast.packedGroup 6 0x22748b74dfd8356069c8428e812ea242026fccfff0ac2401a6f7cf9f0ac23e826f4c1a71ea5379e7c081a7214d376e0aa81491f3537669288561248d375e02a80e9011d37562d38a1c9ba71c540a0813d1ac21bcc9b04dc9a53615849474d1b9a363f126e2d5972b2a3d3a6e1cfd91fae15847da4dc19b82490c9264dc18ac6157c9224dbf8b8e069c8314dbd81ba035c7344db5a7125de26d9cacf143936c61f7851e9b5b158492545bd8c561b2c2de4dab9eae45640d3906e9b533aac7e28abf2081369e2a292e29b4b63b42454d97a8921b44acc4d2da3723afc12c8d2c9b273ef47cf81a71dd53646171875c9a5b3f7c75f8f5d1a5a41ca6b4d1131ad246526c7c5870c850c8e0a895fd064535ee7718fa9034e3e526bbcfbd1f5a06947f3471d84a21c7414c4d758cc224ca6b8c0d91e5d285611b9037203a053c50a4d6f8bde4ddc0474d6d8c8624ca6b5c3cb257135a60d090a69ac31c5409e87352c05357e85281a92519356e741904712b640726accfad03423e7a667c03d0452038c0a78cce9aab35542b0856325b13556967855f2591354e7f381a91f3d353607180e72325340e7e18d031f4934d67448d351d9902e612c80b89a93038c7d28fcf1fe23fdc0a4822107f9350e0268f009a773aa406f8d3a9a7f036406f8e66826b03fc09a4d3d83523fa269dd135207e3aa411082592b7208da69ac3cf046d34760718d1c9a63156428f4d2fa176069c7c94d2d81262afa695c1a7216d342e6958d0b1dc134ae0d381ab1f3934a60d48f0a9a4b069c0d590889a433e940d38eec9a3b036479c4d1b9f4e069c777415f80a6057a68cc0e301be3a6a68bce791d3e34561ea82369a2703bc5304d119f2a06947ce4d0f9f3e3e740d58fa308aa3b82686c125046e1e0c2ea973e9a1706a47744d0981e6122a683d03f213a0a1c49390a49a0706a47f64cff82a2672267ccfc3046e40fa67ac63f323d33b6a1882bb071900360a797030ede1e0400687e90729097612e8ced1c66350c2b185611c8612ec726425d99da053c71985630ac2390c726819d031233fc6c081012b6e097425b8e1699db33b46ce4cf387c213cc678c1610a3d33b61b98e5a99970f44ba14c818e2a1c5c2ad4c779db64aa488e809506fe1dc2635c10b18ee31aca7144438c16186c2214c7786065e6a635c2fd01e93146028804d1e49312e61d9221044246ea61dc223044e46c261acc35187608a410d91f2987730d48f3821f244930d610e822b044e47a2614d1f50436489a60fc21f045644ea602d145043a45a25f9ce97043a3a6a5f8d5df0f2d2fb635586b909a12e4e0158142971b0a14117820c95bb488c936866f24f52b4e28894fa86330c64175814d0e092b4680b90c1034e3c52567cacf036206940d78ef2959f11ac0d181a11df9076e27481da8b4f2b342d381a11e112b3686585a71e692b2e10d822720a52afe88c80b2956f05447154aab95562adc76d84151d952ade20b841925512aae9538ed508364b4254dc3d100892a261cf803694eb0e8c2cb4a6187ca122a52cc0552b9a026c47a838f006d2946124863932e60caa527c6ed091e151cb464a498b8264ea208c6d308211ca61248728816321fc6dd80b12aa9290e31c99829483126c28d84d094771c4423983f50cea21449ca98f51089006e02a801a946f08ac01e81512bb128d60a9815702b23eda518c02b01a128be05180a9053528a601e96b0944f580cb334a2589b603fc28c4a218e1a54122d3c1a30b4d287e04498b8943b3c4485e81a72025167e2b882c50e261ba4bef859e93cb00b44f24a19825a516c0d081a71e3928568339097211e3e7c071805307921dba509d0eb1f5e0b4c86b4a11858a0b245aa4a0f84b2071a506c5632225282687890f3082e3a3a503c2a504ed28062b1900093f703b404749f5a2d649d42b1927093df03ac076837c93d70fe432e846693d3015c02c830693cf074c12989e580560b424efc0590466023a4edd3212719275e0e681ea93ab0924bff49cf8c1e182402a805b08d9272eaf592d28d531bb435449c7810e023416049c3a1d2444c3379122937f11cc61f49b9808200fc01d8eae936f0d0c19e8349176d26ce58c834715e926c6b7f81ed056e0a5a4d6c2ed074926ae8ad912905a63ee24d3d023034e3c7a4d0cb5b05862eaa4cccbb705862d92226c28f089a18924cac33d15e51c662fb86990e3214924c8c169131715344c2c4032e59260e38d897782d25082401ca9b15a2200c569834112ee55b456749779112030c53a4825868205bc41248958ba621da404c95f2115200e401874915a22b3c3658a9b112a61b443b93b3264a20241a7834d0e762984544950d10822afc0b498e490132024401874915a22b3c365889530da21f440e8807159a14443ea8b5d0b6e2b2cc1c86ef075a5674c2f8abe912b2b442a08545130a642455f4809ae662ada401c8030de225dc4428a609007225455b88030aae2afa401d53d15121bb44bb8a61110a0d3c3778acf15961444a7d8809100a200c9c3939510ca51c4555898331322b342f3981525420b7c38449838b6e17049e18acc92ef54f4544834312ee2b2c0fa898b157e4e7455b848f15360b24a81816f1305263eabe908a9317155c44a49778dde2a6c4bb83ad13165fbc55f498baa7a2a24164824b068621a43ec8807273a) (q (ReplayFast.packedGroup 6 0x10cc05e80f111aa4d5cb5f428b9a1a38347da40d381a63712078c36526b20e4400787150cce1ce439a842b0d8e074c129828b006e0a3c0ef8c5101fa3d6473f95951c5502860d081a921f1019e050806701e257343338927017e1e6c04e835b15a135d60a78dda95a335d46c78acf03562b426c7cf030cde3c2a6bac1a103522b423cdc391001e0f9c38a95d10b0e35d2078c79b01e257340c28dd48f37573405f809d06b60dc46d9450ba05e3e5c818902920560b7c1698cfe83c308dcae483cb0f02457c896879b05a60782033c7150722003c33380671b1e198449980a1b25a0a72033c067014208a4110934f2dfe44d2050c667124e019cae6850b06da0282285c391001e12f425784bf010a0a7428586f111ce13ac1418e8d2986164a746c6091cfb0d6c3a340a180ce199c49395cd01a60e4400783e7097e1c5405f95d1013a0d6c68696ff0b1e0c1c05089e50e625752686ce7d206e3ef48c99161225e052c1698d0c9cfb0a843378f591e5e40fc89a90cd22ee33e6170874e8a170a7437880d30a161cec702866f19f135c6b8c86c681a7039c6b840678cce034c10b8391001e12f41f384af097e1c54493837100ce16342f892f9224a0e8c2c393770cb64cec11180a1121a5e8c8a4406780ce455c74996ff2699034e06984bf0cce249c1b88fb5205a453c23c823681a7199c06996f106e257346e24e67af1e3ea40094e63845208841138f99237939067208e629c8b013404940b3a6b2199c059814b1e5e4584b7880ef1e523d7c0d9873b22b502ce11b804f0cce011400980b32de203bc0498ee509763cca059cfbd0976463a009c04128561dac20d9713002652c2049c093007650ac3c2876b054a02ca2e7c0e301ce036406f8e671d42115475340078b46013c0038e7d20ce41b42e790648b473e54722426782aa099c2d180412f1e52c43b580131d1a02d475b4e8d82aa01147718e8c8b473ad42d190e29cd33a648a6902d26a239a48a74fa98ed657d27d2cfa524720f2491f4fa587aa0f3c9194fa388de3e5471b82371f4639f27c2cf991f093e8e11b804520c933e667c83cb23112b762378adc9f4302ac01b4f9f88de03847064f9d93ae07ac2bd86c69f37424c0d091009f33085cb3d8c349f2b0f441ec92389f0b088c11591b29ab306146ac4f61844246f27aed26320e649bc1ea8229046d345682391d71a2a47226b9c0e507b235cc11b94272e06404a7accfb50cde3f0a7a7c46f19f219bc7064adda0c22b740d4873b24353d0e7a381851e853d1e7e8866f1fc53d0e7978c1f1e7a19bc83d81a121d93cf60729061235a489486f804f044a0f643b74f2fa29219bc8b44f2b8ac2494a191c22306453c969ac8fbd225e0c8e16983229d7f19bc1ec822b1f8e08dc8214eb181ca19bc1ec8eb10ac241a2758c223046e3a12231d0731fbe49bc93191b908c63afa71ec1551c7915fe4f2817486a30d44183439b807e15fc1ea839a9c7b411c7e68eb12392475c02780ff01ba0f541158e2a8f0b38f43c24f1da6a208dc81b41dfae0e249c8c190371f7a45848c9912f22820f3cae4823705a60b8c0ef87829e2b014c02890549def01440268ef69e1346ec11292768073068401c4efd9cf201148194ef3844608ac89a4ec9809e3b22778c2d3205139fe237935107b20f2cb83918880fb01f41ec8e7f05a641ec0d38f6080fb39ec0308ef100fa41ec112904480fb57243c081a71ec201f479e4ef1844608ac73fd04d034e3d0a73dc03d046e39ec16990771df639fcba8804d284939ee11b803d1cf63bd48248419009a0aa43ad4eed9eb206a477d4eeb807a4d8c11b804d1e0d3ba68a790e50342419a771ce99034239f2770c1012df13b4e7ab90e9035a41ba766d159034241ba765cecb1b7f36fc77c8de903521cec7a64ecb9e4e4cf42e3914a9c734e5c3afc75f1ede45e40d3908a8b9f105cb9b80450ed6173ca2c4d7b9c7235ea764c04d1de53ae6112821f23553abe0268f029d5b05440a992749d3f00f4b5743dd946a0f7274bd01f035243d2749cfb52272455c10f8e0c9d0b3ed47cc81a11f553a0e1f78d6f0e9539ceb99851e876b464c8be9183076a45025f9c02d0ebb00c40ba43759f2206c494f41258cc24bea000ce1506ea31440008f971f7a3edc7dd8fb302960b8c1e8821d0eb9000660f81250f0239cc0009141206e2fcc8b04e73a066457489f8bf381fe0b8c10e95fe80031fa43b683d12e9600045f94c1f82a2053c0a3902e980b307c6024e6bae2e05d26eacdb30e763752721cfd7249248d490f8e4320cd39a60a580449ccb175c2e785c5197136a679c8eab012636a2726ced31d92390c74149fb80aa27ea000c41700025cda723d717017d38de7eb8fdb1ce63f4471b8fd49ae700f41ec82371ae64142722d24907aa48d2721c22b1a2939060d58e850e763a0271ec7732b5d38e671c81a303423b8271ccf97035a3b9271bc15504560f540224e33959e2b440d581a91de138b619c8b069c3f387c96a83cf2569387e1ec83cb2589386e7638e89035e3a4a70cc0d501c23d3a70bce1701ba039475b4e179d3203848a74dbd9b7a3c9c06a8e989c2b385470c8e169c0b38147974e1981c2036c7334e179d4203547974e1581ba039406b8e6a9c271424269811d151138468678f39035a4102706d14f22ae40b41ec82369c0b) (ReplayFast.packedGroup 6 0x26e468181210f0215840fc81de801708a433784631aa638f4726832305a6096400585d51d3d29666b98c511c86376c7d1822b15b901f61b88067097e296462884b7033e08ec39984bd0e2a0e44007811b095e1b1c39d9971326215fc16e8dbf00fa357c2b08d251f1501f6114866f1a5a354c67f82d300fa06a48234def844e3d826edd22f035241b26ebc3ef0be252f404485cc824b65c438a8097024a067a11dc23b1cfe0d8411d41d3975e4d440e988e69b8b199c2f38dc49ab335cc6288d591bad376610b8213186937167318e651b6648926b9cd731b89375e90e80451d6536ce7318f849ae705240aa90610cde41ea6accc51000e099a6a6c6670aee179cb674d498836399a69ed5c92f0e411a687c11b326131460718e16987708dc715805120552ebe70b80e701be3a8252cca5926b2239c68a866f1d42458481b80df1e4a175411b4a159cca0a2ca15423b942a0d6c11d818906b6285411d81811b1e28541ad823b0cce019c62883710302025c1f5846f11aa1c542579733175e0a749ab88e10a3e525421881450cc20ac4b7985e91a1e30ea69dc03d007e00ec7384d0f8cce179c0ba80d101fa0a3461a80d31a1e346694e81a9216d343e14581bf1c56343c0d48fea9877199c2f38d1502ea034407e828d01a630ea68ad13522d2455c7e182d31a7530ee33385e726b20a2c8aa850b187638ac7e04c3b81be34641568e951cde3a7417082d314d502ce9a88c3b1a9a19bc8be8ea1206e037c0594c5186b6285411d81811b1e0d6c50a88d5047612bc1f39733175e0a749ab97eb2d7e0eaa11dc0670cce35242a884b706e208ecb9988e08477199c46a85e71a2a3144050823b1a793526033819f1c1a2354033819f097e10f433385e706e234546ec8d4918a135369ac8e171cd245220e8c1d105f60b426a4c66f1a7b447c0d090b69a2b30ec8aa866f232130ee9a8915722fe3aa481f8d4d016503c623283e101e12ebeb129488935760bc3f8880280fb307c70a89ab00fa470250ac66706b62ebc25f84b714292ebe46a86d72b461664af4860929e92856333835b11aa1b5c50a8baf2b46134c24d95e8975f199c46a930f0dae15d438a95d52e661cc447093572bd22ebc2c94a59a6b2239c8a78f9f1d31285646a86d70d765ccc74695e90b25019e1b6806689933cdc264903e8b9b0f849d745c387f2119a264c1b322ed11a62ba86d72b464d6c6d84067830a019a18ec3cb09910a2e2e685d50b8632e20ffcf971f7206cc77241f99e12088c11591de80d33bac2b0806880db38ac6f785611a7901a63ad82371d5d019e6d9873b00ce5b0423540679b661cec1b8819d032e1cdc03387151d6207e40458089028a115439d95cd033a1cdc3338ddb052e5bfc98785f108ba57349878197051601b403493511f4a11e42348d591a1a34543c1832305a61f442ea831d214a0b8494641f99b661cec1b886670e2a019c39b8197033a3ac4ae680e909f639cc99a8ddb13620a5c0fc86b1023a07fc48e8dd7078e3a0c145d5cd0816065c0ce9839051507fe04681ff0a3e13ac52c41f986e236cc39b873b00ce067438a81971d6257347398ddb052e4cd44d8840b01d2026c02a84fb03f2384c9ad81ff040e147c6d8891d078e0a2e1458eb51cca3ba461d80e3142a356261dcfbd22fa43148c18c1f2b0d0a2e23d8f43051605542b08c3b1ae619bc6a48237216535ce6b98d309d6b49249598fff2222464c0718e6300a6307c3b74eb189f60a541c6829b00b21874311809f049e142408e8037071e13ac14e994712653a4e749925b21020b8c8fb4e939d2641cc16f90569d270b8417391ec9d0b0b8417391ee9c670b84173913a88d738cc23544fb8d6613ea3aec75d04a539ce1f58e729cff248c0b38329011a39ca706d7330fdd376e308992e9bab199c2f38ef31cca45a26e2c14902aa41ca10dc227043644ea4e3c9c7143e147a6d9c067032e06741ad8d8f891253e26b9ce4315ba3ac475f4d31a47248fc7ed958721cd3436b8195c92039341e60f840098a3443c0d090a2959f45747db89d787a208da44ec04f1ded1e6e78b81a7203111a67a18f5d1fbd100671582370202403a0e9cf4f1e39057e781889d210103c6330846908ca10041e240d3809e3c52033c3e701e2019c0b38d3080cf019c05d8391001e1c540788737085612f425787330d8e074c25f84b704a60ea439d80d3073e10cc1f386671aea0dc40c2879b00aa0a3401b80fd08ba52f461a89d702be35dc3378d0293af30d46ba8ee91d0a35cc795479b8e7638ca0afc1bf0cce00f4090878103be0a1c0af8d0703424442143d097034244120efc5610cde0a1c95e40f180ce0e7c05d8433097a12bc25b80f103be23549ab80bd2d7d1ce69ab949483bf0e4400787150e721cd41a6834f0856279c36340f18722003c38a879a81a70db403380bb0e2a0e4400784bd095e03c439986c70e6e10ac0e982530752275c39d839f08660f9c69881d307ce12fc333808900ea14742f8803702320dc49ac828b01a60a3423d81de85174d64145446b88d62b3c78781b3201d239e7ac8fbc81e3019c1cf80bb0722003c25e84af0e2a03c43cdc6f111ce5ccc66b890d0e7210ac1a789e681e3019c1d484bd07ce12bc25b84bf0cce147c04481670be203c21b2c2df205503c61d4808903da051403a839f0176)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23ae17f829e82b7042c0ad48e7a66e0a7a133c04f04cd2276029804f2069217650c90208a6f14dcbf547e99b66398c8d6822524491cc60b087308f1f0044b4d800f26c60ff43c787cf1bf636bc6f58d5705a65b7a3cbc22707f91e3e0078d391a6605541fe42d18cc20b423c4d03b22e606bc864476f834a06a48124735ad0a383a398c715027a5344379960288c71424231470b8d9e21743c447098b96170462e421b9aea086a2e7cd5b206d1736aea843c8b931c2434b870a8b47090414b8555839607aa285c9e90b92023a234c6d732c9118e36b9965006d1006b8d8e6a83a7074c2398bc483a7074c2399871174d00061b9800083bf2dc42a28b6883a711cc57b41b58cce2e2c2e58b8880030db40004067806e14241c740018002019c27784010002058403384ef1b625c04399873703a61cec09687150cce568c2e6851f053a60e41e383eb06e22544b9287e301fa0b742e786c90972142c20583f908ce06d42d18e650aaa35dc0df81bd1c56014c8e791050e9e49920dac0c11f9606d423184691a6237bc6fc81df2d8506d623d8e65017219bccb48dc310ee1e3c0da84690ac238ac029923c836b06d4892874f229111a60a7846888c7375423145cf8fc60b7427797252e02199cb878dc51a9a173c0918643ad3e069464345cf9b6e35146c1874f1be9168e8eb8fff24de492488882210e9d1556473912f218a1d3c8b0446391ce118c797450b812e35b40cf44af8a8a152462b446982aa3d1a231d1350e9e4332200c1610a3e02340f280310279019e1ad806685a3581c29e4067ae66000403381292fa9019e033800109720584a7c97330d6e374a033c0671b1d095e169926a84773ed412b914880cf000403397330002074e1f38cf0839b18ac31798ee824b2ccc40140b9931a5f8465d40678722003c25e81610e2a1cd46b0960303b649a2003c14f0edd00061b680010e2a02e439d8733000e130425881292dfe3e7418385751ae1001e05c8667024a154400384ad09721c5403380010e761ccc200873703120dc4b7f8f9d00fa0c1c2ba86c7039a530c4f297c7010a085c11c861103a60a5c6ba80d115a20b42092c71500ce000405c873b0e6610040cf96ff04761b5c2318589024908ee11d81eb0aaa2fca231c4fb012e1cdc39987150cce1b5c98d93ef09a6046c9ad860f000e127c24e993108ce0f84ae54401872212fc25b84af097a003c0cf86c702365c64b7f830685a33e8c72140b986b6000405c9733047708ec04681ec8173199c05c800106b6235418e93ef05a10c761f793c685a3199c46a86d72636182430787470de2238466c851f0112079401a99ba850f00f4020803b1ce902e600083e706b65ccc05c823b8a3e02240f640b9897e019c00084b706e20d6c46a9733033e02e437993370e620f9c14e851f011208ec0f281cb052e52a211dc35b2e66199c46a93570752238423240b98b1e23541c8800f097a1c543a395d50236198c0e6893d05a100061b6800080fb31445d740698352069c7b2400184761cec0008e0d00d2199c11d8001000e4c3c6eb844f3072154420583710e6e1ccc39d80671a76115403e84fb061602ac2e78d751a1602e410b8c352932084a05cd839017206a40d3823705163db205cd83904ce02e41458d251e15099e0298d4281731d6c1548e40815734ec6ea8d1504363b2469f8a150ed602ac05c974d1e4502ae68b8e6e80fb154425e8431024901a611d800106e21cec22a8eca801b11546de40078ab22382000c37104761cec0338667000e375c2be8001097612dc0c480ab0b9e0034034807d1aee0a1c68687810eda1fa46ad8797035202ce0d090f080fb3ef48b79161225e40dc8628045844e33e2006c07d00d235d41338d11008a02cc006404587960f44846400d88e601140d2800d20fd011680c80451ced099e0d481a11d1e434c8788221153502ce1138221208901f623c821b0166013c1338227080201f47dc4267a24e0884567421b983e3e5c0a58fb680fb01f40d780b3a05e089c77e40ab9dd2385c0059149224a40b48a68fb50446275a000c23b000e00040b185591b6101f674590bf2186089c022400b801606940d09062801743840d490128003199c11d80071bae1b5c2ba857d06e21cdc399873b00ce1c540cf811b0016166427d84d30c1e11a4185849d3262385403e80010156364c0ba802d08ce5cec74988ef1a5a34f467f878105a61db46fe8f408157051433384672dd6227468580ab11d6069c56540ab88f239ec74f40019c2a00047509161225e40dc7de970b044e08da000ce15028a199c23396eb0002086c2858acf015639bc54d8fba815708dc16983d1225501f639d8eca8017375c36b85870249001e1b8823b0e76019c03e80070aa212ec0c480b318a235cc0058ddb1abe398c133806988ba11aa005cd730016390c71b8fa304563cf2003c07d2b46019c4dc837104761cec21e80b318a235cc034816303021734c1c8dc5000e02ac133911103424292133c31d1f36011474381a11d2102ae337828b015650ac3b58d5b0352068487940ab80a6013c84b40079ae6314400385a304ce356490f406986e2019c11d807d087a02cc6b98c510cce568c32189b90e6e1cec38a8097033e02ac52c800b1abe65c40ba80fd08c6117469081210f02509c23c856103f201a2231c00b1abe) (ReplayFast.packedGroup 6 0x1ce4006945f053a1a0239cc001001a0b44a6d86610e7e1ce424444ab80020034a2f94db09551cd6c9b94d085a3199c47082d08d0352a40cf42d1801a0004a6d945f26721adc333829d05a112ae33097a501e203ac068802f080a12aa2c7ca1523491136226877c89c303f407f810102ea409a256c0df01c2492a248c237156e41f223dc0df1c31110e992832c82fb05f48aa42c19a2236f20becde920d504660a781491f4d02ae1ea83cf2549027e1f5843c80db0e9453b8a632f562b62006c00d0302027a006c00d030a027a006c09f0cce0464006806d0aa21154055406d8232154404f800d08aa046421e8391001e1c5425e855700da1cf4687406d8002027c00680a3053a03442ab811908aa10f49f796fd03da0f9c28f8167028a577422e98392e020df4142817501fa034c70f817d0d0201b46af8e65143105f67e28dd5232a11ec61d400d8232027c3338551001a2b4432d86ef0156113c6eb85b52dfe4c3a055cad10dde196c2bb87151bae10f4320858b305a4bea006c1190aa2102c04f970100021c5433382c102fa0facbd2844f053a5bf428f9839012e05140b386610aae1d7c39e8bf3041e07a41cf8add001a30d4c1c82671b5602ac6978d2b07360ff48e9439f886212f497d417d823210f41c8800f013e0f9caf0871507f212f41cf817d0e7a110c08d81d109c105f608c8001013e05f4b80875e82fb57740be83e708790b069f78118841f0844430820e83f334bc8d441d3ab8a163c3124119853a199c470809f0e2a07e439e834f069a52a42ab87350232074c25684b90d8d074e14e809f03f20d3ca54866711c21cd439e8715069a155c08c95d505825bf4b9e9701000207341b38aab03be654469081d3062e12bc63842c182f6027a0fcd6fd053a199c470809f2e02000438a93f52bd234fc33085570e825faca9c86ab0d721adc248973d06fa0624244896505820eac473845b32620a0414280fd0b1e034c10d8e1f1a721a0403692d51d722862036c06d0ac207e2473c4671142188c47397c89a7f000404f95dd02fa0f9c69ec48929fd34e68d191a918ee3aac8d18419232934ce2e68d2f1b5619bc69040d781ae03747364d318a92150c5954d2da4aa106c75e4d2b9eea069c84a4119823215fa690cde723292e2e8b5904105c6451a568c3ef0bde08e4ba745fb839e08321f0c14702a241f2129cb8b23d5027e04f840b00021c54333866107f2154456880bb017a5bf4a9e94d12e7a0f843f797a5089e11544938437012e086c13384890c4a53fc44282532b8a2b740e7930f0b6a375c61a8d7b18a2287470892ff01c60a2c1cd85fa87c3027c000953d29a22b442a883e10e7a203435c86ab2bba062c4b243e18cce027c2a88a591bae0004a9e94d12dfa2b4405e83f90cc253fc4428add2d820ed423383e12bb92b4604f85510cc200046908ad1033d34863f78d17897e10f257bd9511c2205541fe8af70342427a2c0c6af0d861b0447f44998b02126268ac0391d1100360068d1181c634fa686d0bb20de19bc8534d078c126382681c2e705c6498267cd08b20be0b7c83e4ccb808200fc8e44c87835e4a3a63bcc7718e217046344c77895e15144a84c1f938a150c4fe4baf8a862b1a56ec34f058127967c09113035a429a45bc48f116d07ce0f9911c876b17344e181a11ad2217433790ba813f027cb9283b5000206341ab880d98ba433c82081af22f11cc663b92be89633af476f866f1da90ed6000866711c2027c0b18db12dfa307c25884c1053a1c54b9283b5031a27921dac09f2e4a000433388e102c636c44e1818d15ba173204fc09f175e065425b84ad09725bf433388e100021cc40ce866108ba2034af4835706d254f40fb94d1076a317662e90fd0352409a62ec1a529710ed6069821b26a23aac8678fc5180a56d4683877b01c21e441da4731813e2ebc0ca84b90cce238439a873106ae11aa5d7c001013e5bf433388e1183e12b425c829d0e2a06546438baf0cc2117440695e913cb317439e86c72a7a0d3c4f280d0901b1c549fa86ef267616d4148880d03a1321e04f81950cce238425c96fd053a00045d78b88938f332c7ee409f8cce0004643836f2dfa067cbf295cd138e00b404f835710c2198c14f93f5042132fe22d8cbe99b357345c44ad1abba0f9c2448ad098bb31742e64c87990e1aac35c89652bba1cf4000851f02ce0df2665d00d0cde400265dc1a31edd321e00094ff06b2067c442834d2d8253445c44c5d9386002c3b781a50cde4a3a629d2d124aa19bc9724c519e5a1e6e3cd81a303423bfa565c28703422b2c7448ccb2129307e33385770aea663469b4baf80025ba40b087312e360fbc69b4b8b80a20a1c75e923b244e43a410e8cca84af475412b8ffa97133844599cadd15ef3c840d3902695bb068c0d08f0c943b287456e81a303423be256ecf27035a40b2568c3590e81286685390011c3e08da42ececd21d104c642e8a190262516a2e6d34122b1110e2e684b9095a12dc22186c68b9b025c2e64acf8c8e0e92168c6610e2a03c43be80d10c1e00bc66c849105a125ae2a2896a953740ec0d98f328edf1dbc87d81a121112a268b79037035e431252cc3f9276928566958f8e93af0ffc056498d93be0a4407d49518b82314a49ec04f213110fe305861b087d23d6305861b088d23be47a8a8900cd)) (q (ReplayFast.packedGroup 6 0x13bc2738d930dae134c2c68587048239546c742418482368c2b08e3a8483046c97d99310cca34846d582a90fae1584cbc4203abc24cd42f885e7046616d20e8c4eb09de067c25f8aab0406135c0e88d3284074b4495f83cb0e6107462b08d68823313b427784e7022a331c3338d9308aa1b5c08c818109a6161c989845319a64bea08ccd930dae115427584ed09de067c39c812902325bc433f84530b6a5bfc235859903a218349ad41198dae4c3c688823929864d6a08ac1150322045428e851b198e046402b84ef19e606140cb8d810cce135c07989271a12023c20582171a5e34ca08cc115198e06143408115030a331c1da84eb022a065c0c2851b198e199c26b89271a121154989955908164fbc05d82031a6628743af81f91af6038c1aa828b045213842484115823213bc663824106b20dac0bd81c3142a147402b851b011e13bc27a8743037633cc33384d708de5dfcaac840b27de02fc24484570b46396c08a813b0a16010c9734115822a33cc28696032baa1b2469680b932d222043aa856a891312941fc84ef09ea015c24d978b08da187c4eb8d07097a5754b01891b1195090608c84ef0936331c120818129c613042448e5b18d512261be82f91a7e368a120c11909de331c50a81190a3a067c9cb811319e613bc27a80570a36331c333931317e664c4093835506960c0417e85b304825bc430f8db7010a575436b81ed25c6122421687d71a864962244c2a90e6909069f781eb1a4d0466663811906b20dac1208c53031a05ec4e18d0d14ee321a120c11906d60d6428e851b198e199c07b977f07f255640c6817b08164fbc13383e11c3612c492b809308ae114400d85a32dea090435a84890e125df2049c0df040615fc114828b0126163e11b8f0c8963135c275845504063b4c258857fa1763e4c0d691228963037c114828b0129099e7f78fb1035e3e9a08cccc702322854663811909d6314c25885cd1c3e34341da8181138e57c42b092d5045236b208cccc704ce4c4c340818117e6199c08c96f101de05f6c9a91a6823314749f781eb1a7605f4077845708a2006caac96f5042e1ad424484312de6113438480d3023234648d441199a76469c76e80dd023105f616082030b1e05f48d382292ab204621cfd1e305a6402a08cc11905164d8c3c08c3a84cf1e6c0c0845509da331c1b3875f03f236ac1aa8cd304ce4c4caac8c7705520d2c2bf86d70a9202e2154cd310a861524695426788aa334c0fc8dab09d6099c16084ed27de4c4c205821b04522fcc0f58d3b073e02ac44e87970eb60aa469a439f88a60e7a3cdc66708aa13ac663873906ce2bdc989955925fe38443cd8c770836345257bc2c10816287497f846b1c221e6c114835515ed296652c8d929b6f044c0b084ef09ea64c430f8db383b6049a6cbc2d113be4e8a6c9c5e72aae08cc9d14d8f823664c41b34d81876a13bc50a4d75921a0c2a6b8d10f034a4a2a0edd60303b604ea6b6d93d08c9236632488d880e31b140384d61922a5b823dec9150f790f760a783dc8b4f05a42d34d5f8c62365a4ccca11133120962a288249ab70ce4c7148b18c5e22c2384c0a50e1104d60a3813488d3127c2344a758dae29d21d0c3fb0741356632597f88f3300fc3cc4d578c8e5f3a254c7170951244637a89109aa738046bf81a51b35168e11681eb0b465b626a6cedd04b2478a6a2d279201244743a791e08fdb3e348d181a32239025601d942b0ed602d4ba680950fda3c626a1d1e504b23b7a69fce03034a360269cd12704b23a6a2e3d85b0b8e3be40d48f269a530d241a089b28aff067c9ad811b0afd13262648d251a5134be697900a9a67462cb7791809a5f053c92b92c32556038c1fe4d2da58a5bbc9564c35a2d63f140a88c34927b014c49e461f8c2a187c2364d2b854a2b1a693c2410906023a688c60d0c3e111a687c6cb32d1334e6d18d67034e349a663c66700021d2a3f4cf990fd132f67788f9698cf39e412c902898c30b8416f90589877402cae490b88f2f3f947f987971ff130d67e290cf2316561c8c04adda2360f3c8834ad19ee60f3c7b848e99dce3d2c1698f3a913b45ac8ac90412316460411388e8810322748c58fc522d6465486783cb01010116804927924aa42d494d911d008a478253bc9c7138612c41f095b50832298e07082bc9433448494f81af2171285696995db24ad26164c2855a8bb30f642ec49658dae583a384c28d26a5010e05c87090b9616e46698b3700860e92384c7090b822cbc1d2804319791c266638c2d00862cc2216c7090859239e0ee8bd490f74de49c084388e7f4a2cc11922c8e7312fc493819e8c531824308829689572434c1542b18c565d6a078c03d289502fe314862f1005003605f8001001a12eca6d996f025212ac330993102ea03c41f582b0895702fc000800d09565c9434047359a5a48ea340d1a7086744840d090b8885b319c63042d187de5f342f3428f82fe2e2205fc0bf001a000439a418787de1d3205fc0bf001a00041ab8744817f12ac16880bf0002003438a81872b7a5b0499c8745051e1adc21695cc830f00040c38b88817f0b4400680010e724ce4219800d00020b443408739001a000433083eb05a20a74a6d887b017d1ce6000800d05a212aca6d86672bd234cc340d45f2d8110ce219848885a30b442a880010956) (q (ReplayFast.packedGroup 6 0x18fcc28411585920b145a541118c62200a07dc349162503e661e833f167d00e66778ce519c233a40e38cea8017002c1b8835706de0da401c866701f601544f781f72746146c28e8187057227ec11a81152b9a52a407c819f098212fc2cb8aab085a4b9496a8561235103e6005837101f6146c02a851d05720da41ab89ef29520344015836f0cce07dc9d1818713f608d40cd80f909de044207cc68124d20b7407c41158aa252a4b608d17033d04460c4880c81f700e4005836f06ae0dc407d84ef0ebd03ee23284f302f903e689080d322d63f14602874f226d034e0d2929e81570cf4a774093a33e42c40d38f88808718acaf287748073147404980430072002c1b8835706de02ac22a875e81570fac98980f908020adcbc6817c8127010c01c866700160facaf384ef27420d5c1b78371327a049a021c04300160d5c1b783710d02011622a846a8087002c27983eb0072199c1b8836f06d2579c20584d70086011425f8d32808b102c333819f124e30d2021c00b02c2015c469823509ea13ccb3c821712160fac15c80390cce0dc49ce835706de0da4af3840b008a065c25f93ef137202fc0218edf24fe4b1495680dd02aa5c32022c4ef033e5b0409340398cce002c1f585512bcd002e0228189007202ac04983730cce1abc2bb860b008a12dc16896cf037e5acc1ad836d001e010435b86130d821af42ba80d309de13acb4d8d73033a1fa47ce942b0ed61dbc00581110cde173a069c7470e9502ae0228189015502b619c8345136502ae05680390d86199c1f58045086a1b040cd811d0aa202aa056c03901260d6c1b984ef1aa502ae1f5861b0c3a122c15480ad0f95024e0228039032a024c0c48d851b4206846b240938072024c69b8045032a199c1f5800f008212dc309861b09ae13bc468819b2c0e102c6f18e5f1b42351c71480e305e602ac0a781d0812701140c48092819711442c040938cce011401c85770b560fbccd289df0aea66d4c89819b033a37dc6e78db91b0a351ccd481c6807301140ca80388103020404981af03623c32049cf210366409a040cf6f211606b487e4039808a06246638045033a046402284b70a3a00e41f784bb0cce0204c8997a3094e0f0c9d1957b00b2277c47d8067019603ea040c0930232011425b851d007212ec08a821b00fa0a1c1f786670cfe17bc4ef82171ad2094c34084eb010211cc069411586fa024c08c8045096e147424d84b900720fbc0ed939d2746632c08a935b0c1a5f420edc0390cce364a08cc1db0cce01142a882a90231076e33380390a3a126c02284b907de13d42778cf30406122c154867f2f1619743de861f03b60a6a101c6671b2612dc32084830405024e27a8045097233cc277851d0936396c04942a981de5bc2145c791076d0466599811884cf099c78c81a72035099e0d181a11e0109062d389a7159904564c682fb06a5034e069885d04362b2c885970d220500e602281950071024eb0181db0d8e232c178837c8073199c120828b2ab2331cb7880ef008a12dc28e84b907d612ec21a81890552099c50e846b1af604641aa83e1012600e408a42a9ade2021424d83eb2846568c304860d0c1e530c9ad86c709e2581a145c5510089099e27784f51cb636ca120ccc7008a06240ca8d8083a3014c3ad806f0fca1fdc1bf8397076d046634084551c21045681381a308661154786411180161dbc0d081a90cde43ca053cd3f1b3902561528aa4808b199c66380450aee15d404a85e71a6d0256022800f0722331c33383eb012a064447a977e812b003c2ba85770cce378c7298da1312a08a40df80b9037a152472c83fd09d638a2022c11902f6199c08a8119012a331c0b2819106d60d64022818d038629646c983ef13be044424d86670dae11a4269858d0b0e286467981d109ea029a0e8d2551db6402488e91e124f2283c90a40a799ae495c72d96030276246c23280a5014e18946a687d70cca0aa204ac18d03a101163338cc7022a0fbc08c8165093606441b5835909de13b4275818d0386277c0e8939d0006023c11c8d930dae134c2c380451c36099c25683e101a60c1c26b8003011e085c04a8461048203443be80911ace341455f4241895a098c14b82410c42093c07e9444848304843c0876d0f6e38ac120841912ae0f2c8854241a4960786c5b82ae812b034c23d89e5083211e404a41d187de126c0e8977e823304640c2824103c2046408a8cc70cce065c3408cf305165734232428b99e613d428e83ef017a4cd44ef85e72bae16d41be86152fba12f40ed4241823204541f7866701e6249c68484371b26080e1f7851d0dae365a0f0c119022a331c33384ef030a078452c8cd883c304640cb84e7022a0fbc3338d0903a325946c94119822a331c333811903a2126c28e82030a6e078402b8cf3272e35b438b9489081214ec30b891b32d61b5c2f341e18cce331c08a811903a2080c0c093130cce364c0be99311cb6126c1f786670afa1b5c269858d31964be4a4e8217023613c4971807d25a615847e2904132f20782101c51d0936067c26086811cb613d4a7181db05f20df20e8cd93093614740e88181266a5bc46b0867e83a3126c6c9819f0e720744b78867f31962454a7141d18dae126c9878d11063a08e4a61952a82334c4c333811507de13b42758119198e14740e881810406) (ReplayFast.packedGroup 6 0x52c0aa904093d71d2432a8c3491e33204678476f8bce1dbc2f888f107da27aa628c63d0c7e573cadf869289fb13f40ad426798a20f4c1e48267230910d62778434985314242674a89951230a24e1c9c3035606947904d338c7a5f1a678d3ab0ab510d621a8cf09a63195c312844b0d2110de21b8d311e5206b48174d318346068477d4d2f9a5e456a506ca0d222d34be171913c9a0747fc681908a9a4b3db469291769a5b022c046832897d708cc2fd478d8d261e343484a41948249fa4fdc9fb252d22765f583e90999185e1ec83d71ad5055e0ab889d0c2e458a695c5770e2e100cabb4d2780160032215c09708553466ae2937503d9290616991e487cb0b9c8fa40d781ae29dc75543df89360f7c1f285010d56290268bc6d709a1025604a8b189a2b194413d4277951e2a84532827715ad1cd639a8ed89a133b0c9148259238534167e9921b05a646ba630c49b09a528d67428c6120ed232e3628506809b014c0268d051eee3cfc7b893451ef10f761ee8a351a11055e0ab88ca9a13458c0a881551f7d24962bb892486cb0d948174d0784720792597c5c10b962cba682c053009a3d6a67ec49d099d33ceb1c82390c82571a215c42b09991e8623987a099df4f6456a47618a221d82675c7d5070a219c2fb990499d31594380846f0b6e2dda672d8633251338619f823531f93366152804299af10a42db87d499a7510c9f59570940f310457181b916862fe45038cd0987716dc61d4899891e22625aec51116b933062e08970990f1b3c3b047b18db61b2c3d84c7787965022635c5c109b2214c4b842fb80aa016c17d4c538ae6193c40841db8dee6094b8283bf03b530ee9f78b4a986b18f43484c058d962e8c3698cdc975f18bc152824504bd081e1278206969702e466043bb8bbe0eea473c8e7193d2cce5a981dd17411c2e162870a95ef1b5cc3e42e985860ba24a5c94b30112b363208acc904f209c33846038fb6196c6ac452d8c0614b2568c6d30b512b361d486d72f8d215e2e595548f3b0b143ce46038e26180a3aec6b70eb90e3e36b83a3071e61f41d685b710ad2b2ea2493670c72200a2dec5c10b7928863698a2087770eecc1247f782c6147a3c2c04d0f0902863fb80a122e92afe5ac816f16e92a6e4f48d749513087411391ea94ef035c06a8f38906b44340d292868ebb1abc36186c1106902a6054875c937326e454449a7934e431c8b881af2071296652c8a77210606b47b34a77835e06c47824a0d941a433a39aceab0ac63b522c4c6652b8a16243f987349397272c8d345e58bca178c04749a1934229dc8b840d381a6469a53bc9a1218e06c47984a599e3643d40d9901e943b46640d292929433026cb608205006d1cd6b7f87348fef02843fb4a0f899a0f945f549fba51e157494d461d8c3a655a4f7c3d507924ae24d9c9b3034a4c7a4d9d0f903563c7a050c9b30141275e15d978c8143028481149c3a19e3ce40d89178937326e40d281a1210126e687981a9203926ce0d281a1210d269ea838e969343268487a81a31ecd26860d281ab1e35263694f81a921710a9e28482a7006d24567b59087034e45d23cbc3870f2d045608a89a087c30f8454d983e92170fb468448d38da60b1421248cb829a232a1c4c3892b7d232e0ac902e913f010401f912a913b05540a4907490b74b6c85a84db257d1fde86581af20791fa6332829a8faf63ac5d787d68f971ae4265479b867e10323cbc28305f51e262af92e08e8f3704ac58789229d19fe33f87468f1315748a8476f810e64423b6ca9306722a923a3d51904c91d0e1a08aa28e7317041d2460984160c1a07dc0fb332116ae30485ab0aba157c8b74735ab8a0a622b7c56f1d491cc61e792ae8e333b3c75185611dad1ad66aa9193234215748cd467f868e099230ec1a903563c1230dce2d1365185e0a590388c2b0f941ef838e822318e408846098b564a1c2b09170840f081c14c45cf86820d1c5da45b3864e0c9404745aba5224a242b191728b4f1b2caad45a386820d2458b45998db658543814539889e6092276c4ed0a711606389889e8aff45d4949855f253113c6278990289cf139c971457da60e1d4c52845398a72467a2b7c5631da114e6966856325ad14de24e89850a71142e94b855f22f113c6c5a919d0aba4652276c4ed10b64662276c55f0ac24b1a273d1a70abe4b7a270d471103217ca260cfeb24be0b4c8e244bd9e6a06cc81e44b18ac24a621fec60f0c2e1a421cdc00f07360ff46d740fb868203ea253c00f0836105467b44a5868258bc984956c892311545c4448995a20f541e48f7888f7427c85d859d20bd11e696192e70b3a485a234cbf32fd6044c7d04437a02a3c4c0d390be881318e4204443587de0fac34744338c720b14204c24908490e5e1cb878887c30f840d481a71ed10f8684281ab1e0d0e5e1cb81a9034243da1cbd021034a42121afcf0d04da417a17dc65708d9037607180dd1d750be665998c9196d0bce1f783eb0d25027e1f3809e85e34aa4b7792be85a3003c1ea83c91c4d0ae60078cfd1b3635046bf8e31082e0d7a15bc33d0add0abe162941f30d22e72154c6db0d9e554c18b950884a708041834235a7ce5dba101c05500b611920edc209006d074695f96112429071e12488c8830f3084593944317b1053e2e983a4823b1c8438c871e8233)))) (q (q (ReplayFast.packedGroup 6 0x20423bbc49b30651dc6a54817c8ebb089c3e683208eb3239c60e4007800e304a3a7c0072bd90f9600383e48e53001c68c471d800e23c2385c0071a611b1e0038cf28b13001c2c446c3800e5c9a360c00727a911a60038468889b001c22646bd800e32fa0e9c00703a51ade003871c8d5f001c5134643800e24ca312c0070fe503d600380f48c27001c48d460b800e4bea2cfc00726b90a4e00382928503001c140411b800e046a27cc00709f116760039602861f001c1874595800e1df2087c007021d15ee00393608af3001c9ad4577800e18922bac0070d8d155631c8637156512ae125943c876f0dfc1db44a78686606224cc313302510fe0d59070886b050c5c4442d86820d2458a43df857666221e8c82b30ed0ece4af875e873707746034395af8a33521c1c6492cbe1dd2168c6dd05a10d7652483a48637430c86284171d150c6673c9037082e40ca186d019082e39da168c64731390ae62b985c10e150a2e21483a484db2d1419e8c42843f1c946944207840e26cc86581b11e69081e4d9917483d30cd44e141e78a861e820cbc65119c1064e02a8a1882c739843cb40ad85ba02b20a4c3eb07bd048e0578a7680e31ae403840cb8cbe081a05bc3d313dd02d63708318812f18b451d4093844e33fa048c5551361010636a859e802f1ba4a72401593d212aa009c6390e5100461e68a24801f088c3a74007801e001c6b3400f801e0e442ba85770af6004c03b805900b634d400897d31b3e282c0f4969c8023004c02b80111a6a016c02c804b00ee15ec02080150816005c0f281bd0735005600a80130082015402b800f0246106c0488ce3034e337a048c01300ea01cc03b80791c8d005600981e7002a01ae26b97488083004c69a80571ac601540d38d22802b34d402d82d100ae004402c804b000e003c0208d5d1b9638847278149043e0dfc2ce828b0ea1004e003800f0722004c3ac88f30252025a009c007123e024c009806b002a1d7400380970fde135c0078a5308aa1144b778e2280d715d42bb85490a8632cc15c8ca8802b024c00985b70c26182c00a84a701961a2c1b8868e802b001c0cb80968027024c3ae8007001e15ec2bc8097016e1fbc0b18d9f037e04a401b8091002a340420d80b50ed61f9c0358e5f1cae1654b4284ef1bc20b44b4d8193002501ae007806b02920e546b1837f11a2389a00ac7d3002a360c0d18d2282c71d740038097016e1fbc04996a107060d7411c9313032e350205bc75d000e025c0b18093001e15d42bb857b0af209b46cf8d952d420c341f7838313be0f4420a8d532e12085c11c8d891b1a361c0288129006e02440cb8ce70fe2004c05b831b155d09b613685611c6909b60df8007012e058c00785750aee0c341f7838313be5c2410b81970ac238c46e38ded19ee5a1402881551aca004a049c75d000e003c1c88d99012e024c205843f11ea1fbc3e98d7d04da06846ae426d89ae001c00788d12dde3882049c0070eba025c13683b3032e024a1d9c0070b2a394a049c0070eba025c0b180931c9e15d42bd81eb000e003c1c899991a3d09b600780070eba025c0b180931c9e0f542bd85791c5e04a401b80911c965a14710837f0ee233ec00a8e0e8127001c6cc81bf001e0e442ba85772d42179c18683ef0706199cb8489df042e08e46f88155012633d41364093800e003c1e483d11c4238bcb42845111a2024a136c0071b9601446ee800f00824cbc9af95b32b9a09b215cc5bb1941079e4078d3500b6016402b80070aee393c6e58e210eee350a091c5750aee27044da85bb135d032e2bb8575085a317c3d38c6480cb60841ca4007832a001a01cc5511aa1001e00381890931001e0cd81950312001c1b88038800f079c0918007001e0e4430985750c160ae4347819d03120eccce389ab06b601940658643199d032e35b86bd11a2032a1d9c36d02450ae635b86131cfa1d2a0f3c12306ba001c0ce81890571048e72c8007832a001c1b88007031200e61ab8da11b0a06947044007833606542ba857b03d600e4032800706da06740c4800f07221adc30986c10d861af42ba860b0d5e26ac091868f086a115447f412386b61d2c2a88d2703120674286800f0a9a190c0918b6d17022e7468084171311001e0ce8d6103125a1416885751a7e079cb558779000d00e60329685001e010435b86130d821b0c35e85750c1615dc35783ef0bce606cb848435042e08e4119801119f2353c0ce818911fe11543488d650eb60d6c3b480390fe20ecc3c781a50f8d00e66aa8038983f307c2a285491351359e0c680969a3f15d4ad9880284db37746e5826d1a3d359600783c907a238726a0d9a90fad333e72b8d9b1bbe388c6678d409a8f15442454d3f801e0e442ba8d3e800f36846a380071b09126602b805509311d7635e875d033601926b0c1bf1b16037c6734d55801e5aecb648d789aa706fc6ca80e71b15353e028804f1a9d354603c80730915353636598c29a970bcc28f4d438b3a274a3ccc2590f3134fecc399a9100534de2a99724886b184c30584349a6b01e403b981a99f333e46c6814b1a9533e60a481551aa133c61c698aa99973b1c8e3825924612d3e24e8b4f19f920f6975883c9827116c32b84552eea1a4244fd28f0ac64a5a33cc041007e332c44f856323950f9633c8c1285c333e417083e4986b) (q (ReplayFast.packedGroup 6 0x37cc22248ad94160e9244cc51128e2150c40a93b3100e207cc1b959c90e7202c44046a18c9e1a82415c2c510551b1e1fc86c690bb1b3c3668b8e9013015402d8203292a3542363d3ef0d8e4c3a3fcc54511311a8637581f52c1112a6b0994a5190d10ee39d92ca881b2e840afc40d15de12a40dc87f917062d840af8ba30c920d040098a7a82bf057cc53440d8ff22e0c21d8b6f081a65c45d1440d8ff22e0c5b0833f2a922224983875327f61a6c2a6840d0806260221dca7b0ff22e0c2a78b6102be290c21d8ba289531fe45c1880917462d84981892906821a84577865914f64c142e9816910ee12a49ed957e8d432d843fc8b8310121a845d1480982be1954c348b2116a22de442e8aef300e202242ed303116920265b083390592057c20687d9283a5fbc46686ef17291fe63fc8ba316c2057c42e8aef10c24f941a78b5116f205bc19c8133101243f242ec7f917462d840af833d0bee54f45a847f989aa2d82350ca4314f5057e5b0815f17410c0e3ed888d0d41057e0af8b8309aa05bc5d1830302be2e0c2a286670eea1d2c43b93b3264a5a1c4a58b79066a5cca0afcba12606057c5b785490c6e52342a685570aa62e8c3a5898516f21c740b486e516c2090c1a0872b2a5a222434d97b886071d240dc415fa8da2d840af85570e95057e5d0874913062e8a082c303020901a6702806902bd1f460b7942f0fbe27523e5c54d2e5a05dc266478382522be21c5c6f90716184a10fc21f0c35197e44f91788b3b45e465d90fc8a0f1f7ca1744f58aba26e21cdc39b18dd12ee8a58f4d034643821e4c59d09ea53421e0d95b26cd0d8e9d8892485fb1be49f4820b25d2197cb1682510782244448681392ad10a9e2a882a6851f1b5c01b83a31a65048e35587ca80d701ac0918f62826b2fc4090412386d63ce40358f6300ae3c341aa81a91edd01ae02c80571e1a289403582fd024604d4777412385fa01ac02c8057144a3d2410e8f0d02960c4c02d8f7b1212244c18386f90936141c25f84bb1eea3e341e4828f1cda352406f812306c603fa147c05703160a3a17ec02700ee0bf402b82d31dde063428cc181171112b6013807703c90bf60f28f4480d7015c786805b1ef6136c0358f86826b53c409a415d843a0b8c456410b80a2524a07fc10b22b2057483780ff21d206bc55340ffa4ae042c8ac815d20de0bf492080ff0a3249543c18f5700aa03ac0bc84551d7a492c2568177079610647ee81472bf608dc2ae923b042e493c0b2972a8f07042c8ac815d20de06cc55340ff821603fc8ac42fd8216456428c80ff05f91466085887285fb042c8ac87f924aa042c8ac845d1eae05dc7ee810b22b20574837814710ba113c925410585fa03d207fc15d20de041407f8a5321d105760bd818d1fba05740a8851882bb057428cc36b244d0ede28c85bb076d05760c68fdd21d204044ab924b06262a2c3c187d102ba0f1c1f583ed249e4964a3d878b0a320b7426b957c82bb057402b8957249603dc04790e915161e0c3e8818d1fba2a7492789df02820b74007878b236a08e492c49dfa4ae43a454e84d7249e057402b8957249603dc0478313031a3f740808a490a3251ec11c89df236a47ac00782df154f0d649184a9d82ba015c4ab924b01ee023c92b84ef2df92a2e0c695b51fb9255e0c68fdd02f643a4080836b244e05440c881951d7a495420c95b712ad29de1f689de94a705dc7ee485dab6e5d423fcc1791d79042e0dd810b10ba36ac92b84551b5a294a085d2570ff2492c22a810b249e3d5c0d190e90abe294e0c4925494930f3422792408ff3042c2b1924e821729243fc92572462489cb8096e90fc643a407e810b0602068c7ee91eb15123d5c0288a5308aa1174925924107962ada529c0e508aa492a3fcca4924621fe4277925694930694874970124ad1aa62b886a8940328048024a3b8ac649ca513c245054a3562413c64b0b82209cc5145fb8cba4e8c2bb8a8b0bf51d063318740944b3d241718f0c943314440dc46fdaaa22012175c2eb0dfa137a43ac1330f4d10ee330843b32da64222fbc5450592092c43a86990a8a05bc61b840d10ee1f7439188190bee4f8a2cec59d24d1282e2e085b918591eae31c88f10f56096a4f7c05728cd270e2ce814293674e7400649b187521544a5d49ab8bba3d54b7f97528743126c36b8965075219049f79675025652ec1f7808f09d602f41d08d11088e0ffc30945bd8c8e16f20edd82500b6076a499c6cb0db6612a429cb67189a214c6278bff123f0d0448dc5d3018621dc444930a90a7214c5b38c4d30d21bcc1a68c4917fe5d7443b93b3264a16fcc2f8c468b7f15142df4853977231345b386d317fe618455344d989b2214a47fc24b0dd207d4a06472f8b761cba15cc6dd0571202e40c875510165a1c2b381a1278923d66ff873b1c7d23ce369957510f123c631c936691d71bdcb8248e7b03e0e92468c8792852215a356c6ad0d7e133a415c2c915d1203e36188ea884f10c421385768fe71b2cb3140d381a644823f8c2bb277e0d2c10586288ee31dc434047e78da2630a30dc9b70c351f4e35983088d1718f42f2868a877b23ec1de80368f9b0d0454e47c782d2234a2cac3c3110e09f4232860f010616523d3c6e12ac11e863258cd88f2f06848b5478f8b6e1704b3e477d8c96092caa187798d4a) (ReplayFast.packedGroup 6 0x27f460f9471216a4ecc0d393de805317ac2dc804a804f4e74013802926ee274c02d805500ee01e445e93cf139a17bc466854525c900a601388530a9218dc0324027800600a426b80752e3a009a034c56510424e540d696868053135c00180752e3a151402d805700d2427c8578c910a2200a2034c54500d2136c96f93770e2a016c02c807700f219842ab8c1f13da4f3c90786c70bd501a602d92bb0a224b0c014c55713f1009e02d805710b500160138a0514b615140348e55000611bc03a80230052031436b80d513c6126c0028a5501b614341c5896f126e659cc4f40db8a8a016c4c489c907520bc206ac003004e281452d8069018a151402d92bf00ae42d472a846f09b64b8c4c489c908a61b1a062c54500ea01e452a80c513c6147ca8b40c580ee01e400285f10bda19dc062400580b6016400281d1147101a649b800300e601e46a38a5b0da601a40138a0501aa000c237855115ee27241c88db527f503560138a0514b61b4c03480d5147215140018023005216dc3438a550dba154408486d7139218dc9fd83850fe621f44f1850d103a37441c597a912dd035602d805900721774c6840398072000a034c027140a296c2a2800308de01d402d805900aa01dc511863129be21fc416806913924f3c5228de5147219743b785b080d3296c50285451446537c43b93b310fa207443f87fb0ae2225c02a806b08de016c02c805700ee01e41fa97792b5251c41c980d513c64e8c52a8a390bda1b742dd870308f6041c90c814b02b9009e52d8003004e12044e485490c6e1534032c05500d6000c2378057216a069c4be40278006100c03980790916291452d8027038e2692013c54f0c565cb449b87c71349000e03480270006080c03281950005019602a805710be2e22013c02700d2016c02a846500ca01d4039805900aa015c03b80790cc2155c2ac88b303ce100404089e506ae0d3c07f847310a6250446d813306bd019603a807300ae01dc03c8993040619842ab8559116627c44ec84012c662562025c05b00b2015c962920f09b611ea013c0690966009c0258c890aae0094011817500aa015c040404b80aa016cc7b8231009626941a488d68097015402d98f70462170a013c069096609c401388c900ca482c379866700ea016c02c804b00aa015c035908b251e47fc94280db079605fc23e8fef0ffe00f40a3810b28564a8410e996724c10196bbb807500f201944e689f90a3e144494b4065a4161bcc9bb805903320a7c03286cb145a23e4a8089608333016c02a862331ed019690586f32eee4ddc14f805923fe2c044a288df03ea274a013c2710e1a12cc034805b00b2015401393cf31ee27241f88403046218dc502890314aa1b2ccbf806b1c0e47fc996887e804f12cc034928f00b64a1402a806b01b601648ff8057211609c4333804b004e01dc032963d03323fbc01e814704e631dc10c81e5238d09ce02b908b00aa01ac94f81ad21fa1524aaf929b0a6227b42088918833312cc034928f00b64a141e5805500d6015c845866702fe066494084bf098a27ea0bfc0db08fa1ff43b481ad2e9a43f40bf8ec680cb016c94283cb00aa01ac06d805923fe015c845804b005201e433591c7007e086403292810756102c63b8237029a3fbc25f929680cb01648ff821900b64a141e5805500d6036c02b908b06fe09cc7f7819900ca11f20ccc415082e4a6c0cc8ec684e70f2c06d823684e312cc034805500d6016c02c805731ee08c447e827104e606cc82f427180aa016cc7b840313fa1c4411888fd07e24f3c4e2806b00ea01cc02c805700ee01e4845928f1c0e47fc13a82711186391c31d8ec70ec6106440c81ad0a51170e1a0833d120514be1228c528967015402d80690cae0d5c259446793f227049bd93d90e561b644b442e7a9be50420f3c05b00aa170a034c20300b6015402b852f05ce06e4417873b0e6e23244fc855908ce27741fc89c108e6079c0dd80689193016c02a88bc905f1d2c173c52f05ce1d2452a805b00aa4f3cc7b89c1080627e49bd88372abe1c9c19a86510f6623e2297c2e7040614bc3a587370d96016c02a85570ab2119c1fc8c1f119262ec440875526ee20bc4da8b5d10a520be2398d57105e274a464c9bb13e24edc4ec452f85ce080c1ad93cf0f661d24001885f0a5d1ece02c8055310914be365805500ae11ac1bc89e9043e1ecc297485f804a008ca2347b38d961b6c39588890ea61ecc0ee93fb12811ece9fd89728a5f2694481896f11920b2431c83c085cf080c526852f00ea01cc02c805500ae01dc03c8a3d0e964ddc39d87371ade28cc49285c11efe4824852928d05ce09cc484452f933a1d2402d805514b607744b387b310be28cc47e93d911124c1c46580030a5e63da465c24b067e27f449782c510d10a7e02c80550cb20a7a35dc05b00ae1aec465492580b6015423985c3138924264b3885f11f923364ec85c113b922a69d1855a8f67016c02c86532801187e2e0805900ae07d4a5988a920b917ee9d6872087931bac3d9401baab20fbc9d182330dea1974c0e849b31960584047801b08ca03343de401b8936632c0b095590dea1974c0e83ef274608cc0478363090e006caab861f0dae0f22146c6bf0d6255649d1865d300216bc1fc864108da15dc14685fa916b2c2c58693b716111116288848f190e))) (q (ReplayFast.packedGroup 6 0x1f541738866823b151408e42f185e22c5a146c65b0e2a1bd42ac83c300360d8c3de827d051a1652178c2f1162618ac58a86cb09360bec58685450e4621fc43e8877270e2074975989b1632156417e87bd159d0bf637885590f7a0d7217dc2fb31022c2217dcb1505e22c4c2a484731aae26b2178c2f1317e2c62178cb150d961b6c1788b0d0d2a123417e8b0f05f6222c9bd881d32562c2217ecaeb05e22c3426b992310fe21dc6dd92eb27b260442db955514bd0beec2b965c85e30bc4176965c85e32224173c75315d621e452f42a78d565d8214fc51125b906d60da840c85330d049c6428f80d2185213ad28b096245d2023c23f008d015602a916684e703bc2264271818a0f7a118d083329e42aa10cc2490f55080e3ea958927b1079e2e9994480370f0c00d40dd81ba455406f8ea683a30f5c1ed92b280eb4ba4be083bf00e9071e1d1803683330b24195417f8a8a1b2c675400380060bf20aec0030741051e00182a6825f000c147410b80060ef2083c0030d15036e0018c2881ab000c2f240c5800616ca061c00308d1019e0018066811f000c2314079800623ba03bc0030c2501d6001890c80e7000c29d406b800613fa034c0031209019600188fa80b7000c2844037800600da02cc003011d015e02b8e331a5d015e1b2903080ab28ec936404ba526158c945403994024cfa014d6870a520fd442940258c5e289a011cdc922f10016392993319dd000e011800500062784489891f12f5000e0018024804f1b4c0af4025800a10344cb891f1499000e00286e5004601d4001971d0e4a01cc02d805900ee01e42888029291a15342298039004e122c01294810e9617c42d8920f1242247c1d24027800a000c2408027009655b4444930700aa24bcc4888c280ab1524061890e80970d040024039800a000c237805500ae15947c190a9103e4bac0d9872a8053144400286e5000611bc01485650072208440f85fd0ca219249ca92eb10961cac47289f1066a1eca014c0290a220014011807500065c74392807300ee01e460f93cf0e9627c472493bd2d96114c36394108053000c2a28c1f090200962888005004601d4001971d0e4a1d2c51e8e49277a5b2c22986c71435008e012805b00ae008c00296f50df2012a012c023291a016c02b80230a0614340028725000611bc039805900aa01e4012848b07f24e8c23693270c8a00a4371803900ca5d9c3a5993480530014392800308de2b544f688ed0a8a0d244ed402580b6015c01185030a1a000c237805927464f3c60f8565262a0014001846f00d5008e0028725000611bc02c80230376009401480690a1a154c45493cf183e15a440f92eb00d74f644f68989136901a62a98059000a1c94011805b00ae226c35d8069004a06ec001846f279e307c2b4881f25d64f64aa483b111da1be41a5945c8053008c01281bb000611bc014888f0eaa15a42a993cf183d01a6c5988a880530014aa993d912ce00a4519402580aa008c03b807500f2000c039848b3102100402b802506b20202032c9f10a8a28f2012c0050e4a1d2a011c065004a008c2a9817480cb000c2a9845300ca015402b846b066a0014392800317121d2c2408467183e169c31c8637114d019600287250aa60164454805500ae11ac19a800308de27f45198a4d0be619343718b8910321d2c1b08683090210dc4e28c1f07ea14a401c95810dfe068c0d08f0a8097259c4ce81dd149900e699087268053016c02c865d2801009e4ce854912e500160138003007200140148d5113920bec2a18403140900a60028027005204bc5024029807251b2002c003000a1204014400580b600e402a978b139e009c52a80050006016402b8d5113921a2433d868300960bec14c8a390806240c502864f1132278c4f7966f0a1a5bd437c9993147e288c98d84b72421012e02d80590d06634201cc02714aa000c237802914b61b2c9e789c927f6152443b888127661d542b2851113c6154c502942f134900a6013874b0009009e002807500b60164012802300aa015c03b807926ee1d2440485ef117a1cec2ac81750a3e11ac52c837906f6012c4f48295004e258447c899713f20cdc2fb40278d9614444e989d9128a187c46f4005800a019401480030902016c02a88bd273a009c2a0846f00f24ddc03b85ed01aa01d428f805b00b200e44f689f90a22483a01cc07926ee01dc2f680d500aa01ac02d805900ae00e4034847b009614444e080c5142d03569bb805500d6016c02c805713c2274c4e889cd10a611ec062c1ad178101a603a807300ee01e4034856510424e543a980c528e20b9c4fe40c5938a537c4d7406993c227344c4885280cb000c9ce80752e3a00a4013805b00aa22f400184810c7a4ddc9ce85410e2a01ac23780652ef616dc07f80c50e1600e4121806913c2273442989dd131218dcab188370d961454977851710ce21fc38187fb18a6089c3c295a880d31ba403489fd13f226a431b85110fe501a602a806b00ae03544e0851100d242ba06ad4712766207c2b2896b00950316013805500ae06540be40658c7a12b4c94404b93c21444526403993da26d451989d3276e28b2014c039004f4ddc38a800300e601dc03c80270cc24e74025848b146628f44f0800d0d8e00a450d404b80b6015445e939d004e000c237848100aa01ac02b89c513c2) (q (ReplayFast.packedGroup 6 0x5665428a8f152205fc2db9958813329745488527150101be40e882d270e18e412484250e1a191c36e85c10b7a5dc4aa282d130261c044b882ab055a0e0404c8523079a05641fb806e8f0b1904a57476f860204ea0a5c04f029636423b1d6ff2c723d523abd471102e14be31d83a50a5e17da388c9bf18191b5631d852e8d8b555414f44e580a6013c272410f821e5c642ba417782ee2d3a35ec545108d03c607895828a4f15140b78c3710ee62ec34c869b2a82149a207c2450f52103c5d746bb8ae6673a196c2c506820cb2078c1d90c6a1b5412482c50fb61f646dd87a90f764bf4a35980511260b6c1ea822701e119de2b9864d10210a2e2db85bb051506ce16282490cee58ba0d3c1a7205e3ca40d9915a8d6f1b3cb2295548bcf1c442f346af87d252f2356c08301e61a5229dc53b15311a96247852c8d2b559cb92819e8d17520417683a28d130d0433dc16f0f3919de0d783308cd71b7c24797fd3295193e36f86308c874ca4a9d46318d9e0b1445b461f831a0654267461b97f62b9466e986118851866baf8cda8c2b26348d340498e3e1c8434c869b0bf2012419845098b961422309c427099917de01482a88bd74ecc247994b0c021d922f3c2c90672123cc50994b091e5fca24fc249093d17960c095e28b8706ac0d28f10887f48b47a981ab22a9069e77681a7087d16ce0b38db08b630dcc89045af90d6213a2cec1dd053d165619c88748a9f0b1442b8249311d11ee1fa847a8a770774543426f852a33b453b826e87570eac9da429f97ce14ec2ca859d17d2153c5e4829f317e2f8a2cec8251759153e5f3854f0a7714ec5f4454f97ce0a7c5f18be50d961d24088859d0a9e15cc3528be10dde4fd4619833515fa0f045d6459d891e1656cb88bd48a9f2f9436f8be7175a04445108b4c853f165414f854f17d2003437894eb0b5d0a7e2a78be917ca199c2ce8afd069e1654a7588d50de22f842f38bc90b820a7a2cac54f17d2165439d8be517ce1b2c3dc97330aae2f245ea86df0a22151443987228b5f2bf42cec59d175916562a78be91366153c5f48595069e2bf41ab80ff054a200a2cecbe70f7261c45a645958a9e2fa433393f517c22f942f385c125c214449ce8bc88a9f2f9c4018649046a2eb229dcbad0a9e2ef429d86d31699153e4128bd5068262045e486e50e562224983875314a2200a29dc89527f514c66b891908a5718ec978452981be0aca290c1e90b391426b1094a2853721f444594cc8527094435b82930535140e166987a89ff22cc69644b792a628540dc44b3970a2f7418b8cb2821b42d48d183670352043494d42e3b372673463a405780ae3a4c2b082e28097012c8ba40b3a2da02cc83f44b1af6a420a256c2912db5127e31c88d288fb220436f8511101511ee9f187df2a7511b6124816f266216fc19888190d362204a91446982de55c40fad33110ee4ecc2df41ad8592092c32781f5289e505cb058839035a1d5a233c05300a2480a232c3390fa1118e1a188fe885b118421643d7811a0f5a1c2c61107090b1e36782c688af1b3499141d1879a074200dc01b2ca509f6aac93a304660f0c00d8503060219742368291041a1bd413e80832db1036606c8e44889b60043b7442b8d5a10aa1c7c49f071d10b607686bc83a7074c0f64419976a0cf45824415932a2d92208c34106920aa2170c2e11a050e561ca8cd0815b0b74056861a88030d1c19c8b6487e30ce41a182a885c728d417143dfa4c24a5c37f92a087af0e9c0f295a286171ac435f86c50d72126c357830a87971aac3e9426d885a09b21dec34d0bd109ce22b827285c747e451a908505c6497208dc11b02e90ec653195b487570fb424180588747190436b83a92cea4fbc2a89925279a0fb42f743a18ed220ea1c9c6670b5d0e2e4ae9706870b1864321437f8452038c11b437b819221644584379afc6239a1b0ce891cda069c75542fd8892094403a42358682004a081c103020214aa00cc0192d8501eec488341046900a617e80290e9215241b0863706f211ccc7f834f182e1b2c9778d5710fe21f443b8881074a1feca0e881d27661d5446a85690aae303c5ac83f5106e643c29480af02d206940d0807b0f4e01d45d4437986c263fc60a436186f2135ccb8815f06c10de60148749276e65c461082e78a224bbc2a482e68053629c1bc8c41184625ac014437985fa0de49db802886f300a44308c2517561444977887d103a321c5ad4029a7ca306401493e5182d00a6365834f27ca2214a2f86d90a924bbc43e8877110220749d9875506f21524430840b06ca00a42ab8c0e86f325e44ba82630ace15a428b851508e611d4c9f8c15057603fa1b2c1690376068c62e81a51ede534422a865e82bf1b4c365815e86c3305c1afcb0118450d76b9294d10286050446e84cf099a00cc0458bcc85fb65c46128c4131fe3064288813f28e230f440a880729f661a45da42fb8e924ffa173d8d711010aa61738b0d055265c458c42f18de630e2173c2f116162c5428886df0a422c5c0bf88b50b6e0b9c9f78b0e85cf1514439992285532c5457586cf05e22c2c1548b0d2cd62c5a154cb1515d61b3c1788b0b0a220bec1d282e705522bd217dcb1705e22c2c58a93d9040622242dd8753161e4bbca408b0885cf2c5c1788b0b162a2bac36784032e5e05c40b981db0b6e) (ReplayFast.packedGroup 6 0x13bc56a84fb201649f423c80930b1a0e7a04fd5dd07ce0fac34e836f02ca10943a58195032205ec4c28aab013e141c11e442586e6109234ed5dd07ce0d640c68373032a34f230bc55b1429180e03e845505810dfe1ed837e8bb35fac50744938926601411545c38936006a224d6012f82112410582cf04a224422cbd0112052068c77a4537a892200a283c54d0a6d047640d88830239077e2a481de894f13c425381891419129e4e5919d03464df222bcf870ac63e02117c0ed050a08bc1b196da881f10c468943d788fa55c2101c6cd0b76080a1eac0b10e450e8626b8133131d0deea2494a508ad0b6e40093fa845707643f087bb2aaa4bf444982db04560f5455b42798fba1e4c40c87d9100e53ecb43855f036d0826283886883af009c5718a651542008453d40c9943e03240eb414b843a052a0ebce390a41064e1b985c281930dc450f978d01da3734406409786ae0d6c07f4027804a009c317809719ba1034c388c42812f192c04b8c4100f6103204bc349081a1c3c122864b054a18bc43c86d32f5a21fca6287ab0f521ebc416869d0dc6075c5d78d15116219d42078192804f0aa40128b450e222d0a012c027004a1bcc04b8b43081a5d7443b93b3264a0aa42df985f1651025e01284a7081a03240eb81d9012e22c442893070ea621e4c4b8c40812f1bcc32d8603081a166c122864b054a18bc2db97f503de082404b975d10fe1ea43d7882d175e09e433a98f303275d341d085d8812f33149878a750dae165c1eb8c71012e32cc2a6806b03250326253840d06f603242db87a50f525fd43d6887f03de212443c833d1881180e0ea96ff2a1e0dea253c4a70c960a942068c412f5a5d7443f882d31e610741d18c2c894f192c15286670e2610340108cd10ae60cf4b1787db105a103c4588c3b18e1009630b80250c06129c010840c8c071bbc01286170c5e199c50398710819129e0128617048a0a94317866717f2281c19b86030331009630b8bb30f3a21fc33087af07e2129c1d286ef00491e7662088790819185e30b82a88e6362ec3fc82c30819185e581833916062d0c124819927ce220c30b402786b60d5c1a680ff054a2d0c58182a9004e6182307cc97182e183c64c8ab90e1a06e4388c64904691c3664b860f1932305c38681e719051c3655c860f1932305c3868813179d1c3664b8ab90c1e326460b8a43164660a4645864d04691b8612488d30819185e0af99688c1f305c64b997118f6183c3a481b90c561034b09861190ee4ecc99285be8c1f325c63d8c172a7a2f3c19c82c929dd18269ca87530239170e1b780fe83a330841628b808137185c04d81d1259116e68d18987253512ee25d85c3217a12ec2e181b11e4d151e8a9922b03563d42293d15320d206a491543b387661482291c5212afa02021f2c6110c1e183421483e5089114262dc897127060b92236c1cb00d5107620e8c0d1812302c36586db08ee301c2368ba716ae2a5431c88792f6259a443e82a90c9a20741a582bb05fa0e9223bc41d181a302c5ab86d30c9218ac2368ba726ce228cb3488d910fe214c371833508220f3641683cc88db1074606955308da300c60593fd111111b66048b5718162a5443c887d0f76207416397a9190e07542db85112f02214c3c78c06883b302c604841d10a665c4600846d05a2301a236cc09083a214c6059971180215143659869174e2a5456994ad2a451096aee836f05e51076604841d317e301a20ecc0b0c56199c365841d18021514391887f2e6663fc9c382a9051a0d341d298a3174d1076201854d2ec50fde41383a4879b000c1d240e9988630fc0748bb6870f32d46138387170e0b1465b86cb0b6e27fc50181c103862b2431c961330e221fc43e8877165a36ec40e95550faa328c63f80d5196201bc9d88caa870f309c65b8cb50d962f7cc308ac885af06740ca8cb70a822e1c6138ac90da621e416282490c7221f414488d30f760cd41c3837d06260b5c0ea81a532f10e1e2a08ac9196e2e1c3698c27058a0a2431c824911a6066c0ca82a106d208640d2916b05a63f12149d2e909e6182209cc033005604e454d423d9b62352c50a8c551b4e31b2112cac30a8a2b7a08fc54508d9040e32c863d052503a65b28c450c56199c36981030a821544084854d31763034613887f10fa1c441fa87fb103a03a420e8c872f5e047c1c8850d1a2e30c2074c317058603a2081c317058603a462281030a1a321c43387532eb9040e08f8c450c561b8418b86d3099a0e440818c0d075214246184103988a1b4ccb49827023e13341c88c450c561b8436989a332d20b1c43f887d10ee08f411287fb103a4ecc2e58c8718621b5c67e8c2707ea151cbbc810308ee5be21c0c65528050ca61f7816700b10a3e194837c83271c6cb9683870c1e164a074cc45154a23cc5b2409b87b20f6c3984065ad8208040748059040a56f404d813d03260194147810a82b3030445e40998a9651b40ae9480803b056400e83cd07022a349898099150d0f361e6838115190f362a68a8702b2007404cc6f10ab253ac04c438182b262fc00e415995262a44535891f150100765488a8502b22a34cb88a870a8a0e04548801d14d50e06548854510ee4eccb43816f15010b462a286cb0dbe144443998ba82b30564cb88a8682b32a14168815915050b4654893b7151d))))) (q (q (q (ReplayFast.packedGroup 6 0xaec1428cdb060e002c0b084f70ab502ae2a08cdd06de142c278833d168e0aec66d844f25d23354bbd85c10f125192049c07b00de00940a88ba519ba02b41b8835706de0a8404980ab19361444060929725b646740c481a5222d0306283854d2e020432055c2a102a2009403d80ad00de2e942a98093858a2b9c124855b196e54ec23d87db27ce31d43d488830aa20574a35809280df054405682dd00f600941b8836906ae0dbc1508c0500de0aec06082c5019229a4c388555022202ac04c8ac881930b1415d836f054218e4064840930e22cd40b4816f0c7a148459687170859030653f841515e6092431c88f10432498435e83c110ee088c5c382cb264a57fc4268fef02d234dc406406f80f600946028151015a0b741b8836906de0a84037840d14fe2e7c49a89310b7a23c45cc887d10ee20749d993250b7e2e1c176840316fa1b7c3ea81930baa175c67f972f328606047e2406f80f6009460280ad00de2b8431c88f130e221dc5a09325018101be1b7835706e2009403d80ad02a23014162802132d221f43dd858500de21dc99293b3103a0a842df80c115ca2b242de855315b6335c55e40c1858a05441b8836906ae0dbc1508219081258bc0b481a5101a14846d1916b08b60a1414082d307963f140cd87872e4a52ec20784f080df65a443b9325276621fc43e8a1f168a240453485bf00de10245968b3b02d20bb44068521027a03b451840ad80f600941b8836906ae0dbc15080ad01ca07f466d8ae70c5e03045d241fd843a1b2c0fe916b24c21db40d28999081107f636581fd17ee007431599690492086443b8b5511a60b4c99281692c5e20340d294e31f890876602861a83fb1b2c18b986114fd0396056837106d20d5c15d821f01ca4982074c6cb30c103960728cdd174a0c5c5fe40e5843e301430d80e514fe61845aa40e5862e0074c398b06815b0dc41b4835718862edc5b2831724c203a415d80ac818309245fe833927c249843ed87a904b60b4c7f794e30302203203dc07b06ae0a84060841106920d1c15d80e5037230f454f8b5f17621b6c36588790c7259a443e864d103a0e9466b894681cb104432480e5188210343e6862b0da65d74451966910fe183c37183cc81cb1924c4d888d105a0ac43248aa30b9e18bc1bc8672818301ec0a8837106d20d5c15080c103fa2234444882d0ea603946208c3d15461b6cb0b864931e618bc43d8c2f2c5611da0fed38d2ada06e2072c15f11b223c454f40c186de0aec15486512a9222343d780c105760aa4aa488890ea6382c1b7943b083a18fc2a8842d2536089428540c185423104551824504f6030411283df0d0e197a03dc15100f607741a0837106d20d5c1b782a124c245e4181956d105a2224983829304ee192449980e5044a148494b81690dfe0cbc2fc843881cb199c93081551c160a840fb842d23fe189c028821d0cea19ccbf180e507b216dc0fe879f0ea2258c475826084ef0a841ab837106de0d048bc82932ada22243a98e0b04ee1a6c16282b5260a4d9c0b48627085a148215acb9d05762bc2149c34106061ebc125931d0346345213bd56d11124c1c36d81972f3a0cac2ff82492eb62b7c15d8a6680f709ac571840d058a01ec0cb864916860aec0dc426b8682246c206422d954a2d9461897b70551064e38287030a1a14442db89f5191e14e45e9416591e250ec565868b1559032636881d9043100961b88357004a08b41b8953d004a0dc41ab836f019100960a8802506e20d5c9fa836906de0a8415d93e50e8221840c983b303ee0b843f184fd0282257c0a1808b006203f43a6936d28ca0f7c0d281648327099400e862f03262ed4389941f16a62fbc5e886cf0b82191c26c97e2832716f45e5855705a22f5a012c15106e20d5c1b78193004a0aec9f2874110c21b640dc8d27081a5d7443b93b3264a09ac5d985bf0aae2f6a135c6d30766183c16187f908aa155c32f8339184500961b88357004a08b6bbb9869057e0dbc1d989d701a22e4c406402586e20d5c9fa82a10372009433088b304ed08963af97010a41064e0a8837106ae0dbc0c982bb27ca21845fc81b918820ce4693865f08aa0eca0c9cc4106e20d5c0c981b9004a2b8a0c9d3f52eee61a43868cd11686118c5fc4165a1ba43bc7d890fd21b2087416f99bc82a30dc41ab836f01a61854093948d3279024e40195271991020604f8373273a027cc41836b013e0d640ca81910386059428d805901260204112822d042e002c135817b032206341b9834903263b7493e900b224214a40a897850f6909aec2082e2847b309c2a28c44845b13bcc2082e30682104420e82530a92150c17c42258386059404f851b00b205ec0c88195031a002c1b9836b1db640240c9927902a200f410b80df044a1ed43bf95b52b920484bc390d52042002411c84f315ba50aa112c0df042e0ad4159825904d64784116921481030d641b9929f0126070c0b2809f0a3601640c8819509de13acc208080840312bc659854318e1020610b817b032206540c6835906e60dbc0c9929b1d8e3fbc84587d701be332c04082370472115470f40938386059404f851b00b2085c0c88195031a002c1ac837306de0dac0c98093253e4a6c7638fef09de13ac11280df21164a14665823704720f3c950409381f619fc16e86f904a60a4c100830909e6) (ReplayFast.packedGroup 6 0x4c940129897164d00960348b810da606e403a887d103a1f542db8877264a14442148ca506f632740568c550a92009203ac069289250ec64e80ad18a9001613282f100ea001403480fb019230fc5a082b72f561524ce5809918dd0326034891f05525ec454f4075800a01a45cf8aed0ca22d7c11a8a78800b01a40028b9f0a0e25dc5af400580d2001464a891f1829001603486d30696141c0b48173000a30fc2198ae0800b01a436986e502ca21f443b881d25d6001403a81b8804b2b0c12480252c5d02f615e95b4815b02b498793ef04720ea432083f90aa20e8c9da844712ca1974ae286bf061d02b61fc930f27de08e42a8812b075501a603480ad093603ac36b8641261e4fbc1d48551136208e41f78c610a3a0c7402c86f5017a111c68883ff07f601dc08740ad815a32bc61e80c901c103ae0568caf187a0386636942f01c20cd40568caf103217cc66d881b27ce30f40b79955069e210459f40c981c20cd461e80690192336c0758b3f0ab20fe413e8ccd32aa2d2c0d640eb869e0386034973301c103963a58225024d038666d80c9987a02b426a8cae815b01a42a9997119b601a42519311003605a46668c3d06824e944449307065a2e72055c2c50e261b3c335406980d22fd40648cdb069a06e45ce86f3015a2cfc0558c930dbe18c461e40c9992602b459f8b9d187a03e437282c5195a05a433d898b195d02b66498b9d015a336c3728c3d06822b7ca6c9890815b2e740348bf50696324c37981b914321b7c3678c3d0e260b140568caf0bd621943828701062616dc2818429199a2d2c35d8acd18d902b6034984317e902aec2f8cae814b1c4c247864280d30b7461e81b904ca0b24649851100d21864657849d014a05a429f40a582661bb405284e3075a2b7c124815904fd029619c8805260e275456f40698672123c569816f0df90196247949680c71b6c372870c80c31d24bbb405f974a2ccc5b140558f3622441994053820a538a028c0e1082e20c2027c15302421dec3c8813507a60eda025c02306f900b622b8f38802f5964cbe400980a2014c004920108a2005c066802d00a2013c903402d80a2002400b948d0156436c01691fb06b2450a016c051005a266c4bf81a50096450a027c05300a248040fd8563241a058448e84f32df9012e02881950a8a4842016c051066a06941a0816f2286280c1b9942c802f014c02880092402117c05590db291a07ec00b91fb0096450c016833d02de238a025c0510012005c8fd80ab034a436a016c2a901d60344015834929da17a44d14017801201441ad9216801307ec004829100590026055948d03f6018c17b830529f2012cb7f801704160154004401783f65c9400b8a03126a01744d14017809e0144029805f074a25e44bf864d091e005a02fc34121f213040b78916801307ec025972500c60bdcb7f830529f20b74055805f0012018450981a528c1017e0fd804b2e4a018c17b96ff060a53e416e80ab291a082c06080090682280c49a805d82de284a02ac0eb1462599a025c1fb00d213cc228845f00c60bdc1828139026e0194117836329f20bfc16e80ab0096042c0678939085e039402e837300aa14c202ec05d00be48b492f92931d8a471494e873f04b21bfc3ae404b83f601a4279845100c60bdc18294f905fe02ac22081c90a0614c4025805583f613cc12e84ed00aa13e426380610ba25184169856323b501a60fd80ab00a644249418069088202b2034c05303f6018c17b830524ce4a0c055910906c653e4052806909d2033c95b842f25821bfc13640a580a607ec17b92671c4a0c1417f82dd0a0203d47fa800f2dfe4742031c0ab03f6014c0319109250603b405283110062045c00d9680814b014c0319283015644240769733014a033c0fd94e31fea499c086844100d2006c99b91d105a60322086c053015a4a0a076c05303f655f4056c1a5230d018e05581fb08a202b4b2c81412afa050ca688089006208345c682632dfe018a056c45908a207ec055888709e64cdc0568031171a0854b9d968104c6018c1b980e58d2612da064c401120d03060288053074a4e3c4d1406383f6538c0318530815b11642288887266e07ec27994e3015653b4188813b0a6202241098263050a018e276819d00c6158c50e9114805b0c0405680d1005a00ac202821504fa050a056c301010a020c10680310edd02aea46993d03f5029646780a512760cfc4b640a5919e0d1419b89a280c3104449a4009801201847f5925f098257fa031c05d00be018c753915528c21e64899409382221c8a03dccc915ce07645d2406f8dbe1bb45e1402590ee2204992875529a60cc2011c07b004a05441b8836906ae0dbc15080ad0046311462186cb154a23c443f87a900de024c3af85210302062408984f10b72113c11e854902e614cc606807912ca578c281822c81272a9462286cb11e221fc3d482a1012630fc0fb85bd074a197422e9400812703b41b782a10576275c22a80d1045a11844068107014a18f409b871c80df0094011807b02a22d9455280ad06e20d5c1b7822500de024c00584ef187e275c40640938182156a037cc43188a08f42a48717181a10b404c863f1862234461f4023815a01ec012815106e20da41ab836f00de024c2a080ab044a03245a38455067a008a064c15108b601ec012836906ae)) (q (ReplayFast.packedGroup 6 0x151439843518a8a166c1d18c2d1416229420642a18082010c307802704f21514014841d10c22ecc099834f27ea0e941d186470d0a30b450586d1270a42ec150801684f318ac0b786e0808701046118ac5004e09e40218bdb194e01a44304043958a010c30786e90ae6010461189f7001a18ac0af840d11e2288424680b10aa24da464f427982be6182021cc230c1e01044218c570c8e15cc12489f713e618ac10084730a1217ecabf897d0086143c289887f10fa21dc0df82ab28561d6c9b187fb105a20fc3dd93250ed61f943e7897107e6542c3c58399081a230420f895b11a5010602086ef196631041a88ae331fe183c0b7888500d22fe419c82791ab501066208cb315c6103c668835131fe0e8c3078cc5091e0104206440f98e218b46598c4102de103c668865b07f62fe42fa881710364f9c45980690efa2d0a207cc7119663104126c6470ae605bc31683f508e617d440b87fb105a2044c6d990f31e619c4125824d0b8a59221fdcc4108ca2b8a1edcb452f56310a1d8c60f198a31c43548cb2859f057c38f423b847608d402c42cd8382035202dc54d0dae1274b6e82cf059a05cc29a806b00b6023c97687f686eb2e2ccbc801c84e75bf42f6415382a60ec208bc71504e6045a004c04b06ea012c5df96672afa03f401882dd013e06ecb9280090322008c80583fb24fa03fc96f8edd001e089c06f91e3156e341c1ed92e686eb0dd45df85b0880b187425841ff9a1607fa200c91510de12f2071c0df01c63aaa1ffc6cb0d9e2d8a1fec9c7030d0fee8908373219507d60fa877486ef468c85a81a925350d460138ae28613007455181dd15c501c657382a5168d01a61a6973312461984379871525d26574105845d077e0ddc1a88071061201a4128801487d752943b043e58b6e0f621efc5b702310bf64c88408838f1b1400e412986960bf206dc5790ab5016e06d805b0252071c2654155ab8a5bfc1dd40e58cce0552031c66701c90016031800480c301840024103820600121ecd78100090f5e1f28004822f045c00243d38ec600121e7d439000909be1378004851b199c146427184e200121e6c9ab00090f26c5f8004825f04bc00243c1927e00121ddd3bb0009041e0838004876f1fc400242fb85f600121d9cc510009001e003800487571d3c00240fb81f600121d0c78d00090e6e38e8004871f199c22643858cce242a1c0c66730010de6385800486cb0eec002436396ee00121a4cce900090d163338c3a86870e3c002433fb20e001206ac0d50009058e0b18004866f0ff40024333b24e0012197ccf100090bce179800482330464002432d8cce5dfa194c66711c10c763338a608623199ca5e430f99ea0012182c6671b490c0e333892c85ff634c00242f7b09e0012170d87500090b7eba9800485a761f400242cbac36001215fcc3300090af6c9280048577615c00242b99176001215ad4e700090acec348004856362240024293b0820012148d75900090a1633396f08503199c493427face6001213ed5cf000909ee33395e884ef199ca4e426da8260012132ce5d0009098633385ee84bb1774002425b8bc6001211dc5e1000908d62ef8004845f1a0c002422d8cfa0012112c6590009088e32b8004843b195400242158ca60012109c63d00090836333848a83fb121c00241fb890a00120fbc481000907463a480048373199c2f841ad8d2200120d5c68f0009064e3468004830f1a4c00241658d9e1b2c578415d8a8a25320acd197215206a494841558b0e1aba0a8c56f1dad04ee27a89a682733df49f8918e826f132469241359a0a08ec0d588e8825705040a18083146103d60b780f481ef03dc35641278a8a11a2090c6d71361045e3a48380821f0d0c0d6410d8d962172085c6f902710416310838481f7008c4f540f9847e0ca207ad331065e17e499940eb87ea19443968889272a1494351869f0a55035e06b8da881c30c5c222403d8472162200cc03d003102b60aa8b3c80d31acc40740258e260ae2002c0e1000a01a405680250c2230fa056c00500d2151407a80eb182a02b40dc40ebb0d663fc07a828d01d503d600280690a8a00140b7806901db184402440ad800a01a423e93b729be02b2075c26505520e9407581b9000a01a49db9657015903ae132800500d2305424d81b92cae30ac05686d72ac620cc1e48559075a167a070c00500d203ac0708b5f0da659ac16e8725153e5ec43048947111233ba075c4d50009038600282652aa622243a9806926f62094c9180ac804b0014034944932720092056cc2b015a107203ac54507ad009663780ad1985001603a80ed0a9665bc00282dd004a01d4076871b12be02b4a36854b03721d2c075867f0a2204cc07090b5215e0d4c1ab96fd2aae027c13180ff2176410411481bf0ac20acc85387b508aa5c743f7844f02ce3e9c84f8a3732a103b6076997100e903b603a8025000a0b74034874b01d603b409985490a9a0d7485a40ed83720e6c0024075804a31e40dc800500d21b2c03a887d103a1d845c040eb837200940028c1503ba3252070c2dd02660e84845929f22f2257c1b290fc81930efc2da40258b4a009400282dd00ea21dc99298ff030d00962d28c210b4a0322002c0050b4a009461080c9996201a448f8b80804b0014c358bd8800b00145ec8b8118f230840e8807510ee) (q (ReplayFast.packedGroup 6 0x16c0fc866f1a425c741938d1d32a2075c0c08185044e30d468d83610baa03642c7405b801a023c04f8507053a52a4031835327da5bdc3b8849d2dfa1c5c1f7827b03721bdc36b805b0ae9023e006850702e605c42a6849d2dfa060406583ef04f606e436b808f09a6093c2c38d2a8197027c00693ed0a9a141c0b88173035e012c04b818501c60cd40c0802304965bdc0b4849d2dfa074c194947d0d16113c22a80bf00f207e4ca88d1b01960b5405c94bf1159074e1318717142a34341fe82090a6a572433281d30f020fcc52087b70cde07820d7c00d27da06ba125c00d0a0e05a42a693ed013e06a40d7c1672e3a147c1f38185041106a620693ed00960cd41a5805f02be65a4499887716ca26642214045808a0282059c0b30636092c0d78318816726e40d480b3034a0c32059c0b3082e3a020d4c1a903422822104c43d0411092e8b68e9d082e45ba118d3630f9e4cbc1908d3921a209640ec85db1d810826555801283eb2d8c26a8b848393328426a8c2e838b067c25f84e683334fec43b932510fe20b43fd84730a9218ac19c98c3033253cc2ff860531e60b6c2108229336505de31599332eb6183a0a2c5af31e21574b65413f8aa2004a076c16f0a8a03b206ec8252cb90266125833d041101c602086d71936337424e854d0a0e02640b4817102e601a4109802300e20c4c06e83d9030233f404796f7039606dc1cd835b05fe522206ec09900d2084c38b8ba50d9e31142db8223080615dc12194d508461f62038c09900d2084c36b854d0a0e05dc0b4871719ba2e943678c45058a326c36f851114ae01c43838867260e088c201857704860cc2038c2130a0e05cc0b880990a9a0b7436b85b707b20b4c0c083a719fa023c28f829d038a072cafb81c9028a059c1cd80dd23e20e2cb71926680df1b7c35b8ae680d30094622806900de326c038849d0a9a141c5d28cdd02d206042678ae70dae153c6644071802632dc09f8cdc80df01a40098473004a31142d28cb705c633749f6942f049a20549d98cd5103a207caac83c327461bd42b485b7115657cc5d281bb2f52012c1808bfc80d3004c2398025188a143403481bb00de32dc171856d10424e54a17406f883e01a6005801308e6009403493ed065201bc9f68cdd0b660da496a80ff0b8201c42148cd480df012c04b834b00e101a6012804199362ff466e80410a221f245d28871190d01066228bfd0672337443a8ba4804b0094178806e804b01bc1a68013004a01bc23988430de6003431694ff03ea17f41fa8c2518fa248c0208b850a220b143678c6b1952215403485b71656609419e844f250d07d6009802500de1bcca7f847310860034316892303ea309463e8041170a144416286cf046201a4654864718d508c6595864b067a092c94388f508aa21143038f6710424f9c2b581a3095507d637994ff0a86010409f8c1916f609349f182c5191a206c03493e72a862c92037d971004a01bc6128bdd18fa0cec19c8279072605040fa800d046109e65ee8339002611cc0068279258e10ec943427998fa07d6288804080df00940378c1917a2004c0208b7b06720934a178c8d05d22052037c013027e0102012d9712e66004c037834f0ab2004c316802516560d3423985c317ba01044138ca880df156431685f7069a11cc2e18bb507ee0102012c013004a0a3413c4025866a18b4125864b285e08243bc8816802701bc0098c75004a65c41598c59178a07d4150885283eb004c0378c7507920096009806f18ea07d41a686f3004a617c62c4025802601bc63a81f518e2107415388530a22123ca9e8b71004a193c634806916390a9e037801318ea61ac0fac06f178a07d442982a118b2004c037997118e90a86037841d004e31c20fac01300de31d420e8bc518e265c462c831f03ea63fc58e41f580de2dc419c82c9002631d4aa198ad0fb20ba463441b7854e0c1cb7f82de80df01bc00981b718b6107463986cb16e60b1417e8ab2836f004c20e811f156501be20e82ed02de07d4429848f05420744159806f023e1514b438815100e139400e841d02de1514b43881b0f2a2054403941d023e008c1648339004e06dca7d955d01fe26f428780ac83eb1074176816f03ea0f22176d971083a0bb41e48b69004263fc58d42edb2e21074429842505da000436586df0a2210b45dd8b692eba008443e8b1b103a01a44a88700885b144431584a916d10bb6a9e82ec884b65c420e82b305db315c5dd86cb30c22aa20efc4c5098e5f1a009c41d0682109420e891b03be2dac326801314dd077e2168853084a107448d842505da077c0f88b68885b109420e891b0dca1cac444857d14dd10965b8841d18e21294558441fb106027a1d0c223074110560d68187042658e2207d16524ba06a483b43f3845237ba1e8ced904b247720d5c02303550eb61e89878873320743b0435182be4d9a120c3672ace1fb20c1d7250306063c12042eb8a222dea13ccb39049a2c72021c3ed04c1009e0b7848f0dbe0b242f38133067255443e1880505d5000602180270cc263fcb99939d0ab20aa41468335074a0ef45d986f1093600043bb840d0a0a0eb4161812d0d41009e02082a1008663fc0138ac480870104021827915420a860b781f58a8a07d213cc04300820a840138279005210741a883a500d22ecc0af860f0dda) (ReplayFast.packedGroup 6 0x1bbc9fa94db057e0cd41328013006600e637780010e2a113c22598392a622fac1d540338c66000415981d1004665c40c385b7006230945ee8b8531be2b1a018c5490fe5009e013817f0d9616dc58080130053000410e802303a20b2a013c5110dbe0004014802303a200c40138033002651c4032881b27ce00740d98b528067000413240318a221b7c0008bb502660194016c265002500a600082b2804b06242f2400dabc633f408d4001804600b4006866132a6000422a80ef077a00941ad834f295204ac34040258cc2008c016800108aa0ef4ca98d27001a53e435586b9004a06243e2402581425c940a0958507250006ca986611a4e008c016800d0072000446a892309da0624050812b028605040198031011602241e282110a7a188c14b40018072654c3308d2700460034031800106da13fc9fa886109e209dc00b8189076900060318557000200e4ca98d27001a012c39980570086004c01281cd08e61524014807900d9010e2a89953001a349c01c806300961ccc02b80432e4a008c01680cf0cc21c540cf808f0a06026c2bd814681370f2c384842a811f008c0068d270e8e023cca980390aae0004031804b0e66015c021972507ba00b422d845d0e2a050c0a089c3003a03f404582ad0556027c35a809b307219bc2e0894f1c5635da047c00d1a4e654c01c85570002018c025873300ae010c011802d08b6117438a82dd0282270c04586c9011e15442d58339013e1ad4c1c8738813f0c442c58784811f098c0098025033200a202bc023005a033c2ab800108ba654c00687150e4a05a4c9e8189030a5fac2d587471536023c19c805700521c240098625087a190407286b5307222b2047c01d011e01a45a98bb52ba619042a7829e811f18bc1a88877264a027c28882d10e3204545d582550661018e2ab80010072654c6938023005a0034031993d01460624bf585ab09e21d1c1f8836d0e662a6c0658419003a0b441528afa80c7008c006802d2d82155c000803932a6349c0219725033e1504031806d0a2215440098025039a01e454b87a1055101b641a918c80c7018c0cf4043937204ec239813f072d00e6ca98d27004600b4006835b069a0d3c278812b2d82066c0c48d69309a1cd401c8a0d08e6054a016d953005a331c1ad800d32e2000402185410312154405589a1002600940e6851100f22a5c15285f6808700b4cb8804300da010c016835b001a004c01284730a9204e41f080f7060501b6330835b06da003438a86c707021a141c786ef11aa08cc04780c90d2a050405d8014808765c4ca9802d198e0d6c00687150002010c0368abb14fa2b1c55185110c9e299c330838d017101b6315835110fa21dc40e93b3264a01b455a85bf152d01b618a880305ce0492021c0a50c5e00b4036835110ee4c940009953198e0db400681350086049c5ba4135814a00b4036800132a60d6c0068c0f16b215144688c1101560a942fb8125a7de004a055c4bb0312151a052c62f005a01b41a8887d103a201c0af8001198e0d6c00686df0a220c544d0840505ce05a40c4812d00264f1426f848d0d4e639c2048c1c80db00b40009953198e0d6c1b6800d0e2a1c94034806d014a198c1c6829503de02e417580ab0a22306205cc9a101861012055c0430fb61f643ee8dbb270e507440c8857302a02ac63e8ca90b2a10a45ee40ab81564fbc64240a5854a04dc592816505522cac16286df049205bc05286010d4901b63928069005a0004663835b06da003438a85c7097610fcb9281850226559c39b83f902ea02243948a2f026a2bc41758b63067a3422021d9c500863cdc79486ff1e61010eb1781b129b900b6006802d00961d7c290973326dd00b6ca9802d069e0d3419a800d0e4a03fc0eb80430b961704336806d2fea07bcb7f80b91a1e01a4987812481730d3c1a6833510fa02e415482a5003a0ba453640b990ee4c9443e941d069e0d3419a80b9003a0ba4a818a7081730a94124882b065501b61d2806d054a09240b28b392f762bfa021c1f912be4bfa016cd27069e0d341aa800d273a00b4c52868502ae05045c48189030a13c405c804303c6341a0abc08b01120982016d39d0cc20d3c07f81d7069a0d5400686ef29b65fbc0ab94832cee2a2422784a709e200b428b8515033a036439a415780622fcc21a40a983120604bf580a9113a184c278413795e20a9453e40b9b01e09042af837480f34bbc43b93250a2211cc076897d16ea671455a400d86b201e42ac800d06e606540c695e329fd00860da88ad165e008405c407986e60d643a240678aa201a201bc03700f2019c1ce820c81970fc420c809f975203b45e3408f8ab6000439d805b080a11ac5f9836d06e206240c08185034e055c2e3860307c207fc37f81371a0e089c28a855f046e3b246338cbd145239e2031c473027d016e02d800d27d9016e031809f00b6023ca6896f705ea034a047c05b00c6027c1aa861480b7018c04f80cb02fa032c04f806300b60034340927d02d206045f9808f0112020c0f294a9073e06a2047c09f00c6032c30a835700b6003404740cb80c6032cbea84a12dee53440b0809f1cb6034c361834b09725b0434a40cbadee058404f806300b600341038357011f36c4b8e861680c7016c006855a80b7027c006829d27da141cb7b808f2952018c1ab835301fe)))) (q (q (ReplayFast.packedGroup 6 0x7140e1831c805f06cc89080ef2e424b8c0e88edd00b64b7c273810900260804288802e821306cc1b780ff01be102cb9a876b0efe5e540c6900a81df154408481b30312004c23992d30726065489091a701a61a040d18141027a3e441a580ef146104260d985510212004c23992d30292062400581d2829315440c781490659074e890801308e64b4c1c991a70d02068c7c880ef08a208342808783029107460d98191033a01c6273800b00b50006000807080830004020406f800201ba0e6c00107b506e600097d881b7000406d41b380024fb2060c0010181017e000805e83630004283407b800201ea0d7c001047906a60008386834f000416b41998002186a0c9c0010729060e00088a882fb000410f4177800215520b2c0011809058e00082f882c300041cd41578002261204ac0010129054e00089b6828f00043b6414380020b8a09dc001133104e60008a10821300040844137800265ea09ac001140504ce00089fe82630004552412780023322092c0010df5048e0008b54823700041a941178002306a087c00116f904160008c428207000465a40fd8002156a07dc001176d03de0008c2681eb00044d140e58002267a065c001170d03260008b2c8177000463f40b9800232aa05bc00117bd02ce0008cdc815700045a340a98002326a052c0011889028e0008cd4813f0004573409b800232da04cc0011749025e0008b64811f000453f408b80022b92042c00114d1020e0008ac880f3000455e407780022b6a036c001118d01ae0008c3080cb0004651406380022e42030c17b234d000e9ec83a507061ec43248177066a000c5d9404d911a36ec11181f707f20ae2025c1d9049218d4162887f10fa1ea4249858080936244aa682a8808705bc65640398dae1c5c10980230696040c01c8623049e5cbccb1806a80730004112849d0e2e15dc1dd8407040a01dc035850680671d4c2be8536804f50dc9b5939e803f18e400e400783aa0f92000c00700020acc0e88023003e65c41e482650c1e004c0178033004e2c9460c82af0131009e013800132e2007c15980070792183c0e8802304ca004c0178033066a1b2c97785a901ea21fc43e8abf152e2ea4174852e806731f458f8c0f19a62f1a017c5490a8631f2014c54928d24bba013c001056607440118061067e005c01380fb042607f422a83cf059a1d7a013c00103a2008ccb882b300c2005c14886b90d56001c01480272fd60ecc01780330ebd00bea549671010a020c1474027800201840e8802305660cfc13282910052004c00b86b90d56001c01c96c108aa009c0c3802f04fa00cc059403980020acc03081d10a4500ce04097e8804f00040e882b300c2008c00b800716222032003c0010566074401199710e2a0afc1a793e528be1aac35c86ef065e1154003801701f6061c3148233041e0e84b498bf307d25fa44064025a6d64bba00fc02732e2018c009820100020acc01399710072009400f8ac51846057cc61401f800265c401382b30072009400f802303a20ac40198757154100ce2479463103222040b78048804b0fec659401f80020acc013997100c6004c10080330c4e00e4012801f00860fec00099710566018c10080390086123c0099463102e36ec01181d1030e16dc4a48a4f023e1b444014043958a32cc61187e7193d009600082b332e200e409986ed00c60804009850d00ca103456289f71966308c64f815f07a9007e26b80010566009c00f804300960d54b2c8291004a0112025c043000265c415984d70072018c10081d10e2a012c17d804d2e4a04ac0a088dd1386022c268873d02c5013600081d1008604cc85a81890002074424893b8808700041ac818d032a578c148403997b62fe400e811f1765007e00084d705661aac19982bf0072115422780270066103414886c9045a018c0e8802306b20d546ec804329c6257c0a0835d0112067426181ed050e013400f80b7091245ec28781a321fd007e1ac835507ba025c0008023058200cc313802732e2018c100801309ae08c49af82c30762007c1af40438a321ac4cb88b8903121762019c001004e65c4031820109ae0acc0e88023043a1c540d6819307da00a41998291057e113c22a8379007209b4b8485ed04e6022410b82390282010c35883590152041421b81310582066c26180328087135c00082b30046074410e8193035a0fb4013806300520ccccb882bf007217b404481410472085c139970904da1c541bc8455089e182c00082bf052265c410082b300461c541ac810513ce10dc09882c10aea12d41c480339af6099c11b83230b2d00a6000802303a208740c981ad07da1aac35c86ef2e1209cc014873d0c3e0df2014c0010046074410e8193035a0fb43778273067e045c0b18bed0306048a013c001004e010c00940278052009c000821d32e2008c0e882b300da16dc0c98213006501b628886df006230945ee8b850966165436787c10e0d00c631b803080c70004021c02303a20992019cca1053e307440186cb117100a601385110dbe000410e9971004607441598043006600a40c38193002611bc313811500ae32a45638b8509661cba02bc5490bf500ce00081d1004600b42db86df0a22010c00082b303a2008ccb88633006230945ee8ca9021e0ce4595834f28be0cbc22a80328087000415981d10046) (q (ReplayFast.packedGroup 6 0x24000801180223092016c00109aa000c02a802316c6310455180691116507402c835906aa00b4000854301d6019c154916b0696020618b8bb480cf00042f988190a8617d407581a105521e9c1a58bb480b3000c00085f310320024011929f01fa099400985430bea4a6c0b481950a4220348bc845509de227a02ac0090046000419a83410822173c3a18b63188201541d293d9111a36ec02c987706fa0c2c0e480810dae187a02cc00300021934367802306260c940aa94a10b320f940e4405580060f5c1e0405381e258ba004c5a5000600240008005131605a45b183410e562224983957914f9002602a80090002173c034888b11125074983962f18822ed443a80528013000c011805505ba0024033888d111622246dd881d260e58bc62083ff00b20e94c3b8c2f04260f3c2db87d500a50166001962f042a1bdc15883d3185e0764aaa91e30b6e1fac0c340098006008c0008335068210446208225001206b41db82130c520e9461781ef075900260018023310e07ec0fe8271018a0164137988304a61154004405595c6000402a801d03ba2a8a02ac00115c62a8c3a182c500d2222c4449307012a264402a40958006207436780010db6008c1a58129253e2b642a98abb040600e4401407b891e17f430094ab2ca101be000881317f101a6000955300cf00049ec872b2a9255b466886e51285010661186e717b50006033804101660264367806701521b7c000809b091e029438982c500de028c2b9876510525fec40a806900260fd4ca5406f80060264367806701521b7c000809b091e0294162871300de0bdc2db825d024e15c43b288292aaa027a037c0990d9e019c05486df0002026c05282c5041622dc055400180f6028c04c8067015202cc2888001024e16ec037407b8006262c0b981710132019c05481db016616dc12e851100de049a038c6cd057101a60018551057a0c3c093839125fa027a033c003013202cc36780230b4a026c052816f00d2004c15e8119024e01ec2db809f00ce18d4c46858280d302940b7942f10364f9c033c099014a537404f40618006084c11181fb04b606aa02dc0f72c5e020a029c5a51831013e1d293b1055100f630488888067025c0919861011d00be04b81232a16023a010c1cd0819005e1ad83e0801b017cb1797a91769002e2ce8c2e800700bc0058023032a06740c4819b0006019c00b8c4131362234416854d01fa0034b18813e802f13542a6801199662e142528ac6800715040d9877510fa2204a0e881d0eaa000c00b802102de0042010c15f036603fc071809701ea0414098809511a20aac0358021006606843d380fb069665741be8499074900ce7e285691dc2159a010c1e9034a11546d185cd007a65e2001c77510ee4bac43f882d02be18ac46c97b30532000c20840178a8218ac3908877276615440099371002315340d3400d8f1e3102005c02f0022154c00680170016048401081af0066040c2a280b280670434019854532d204d40658037810600d6058806480670264093809f013605bc2a74021817e00d41a0829909aa22249838033004232ca01ac0351846151462040358c925d6c3c78145039100861a088af100658bc5c740178022002c01780110aa6135c006840b0366005c01180ff031a06440bd836b20123b6c88e8ead01be02f200bce55081613c4227845508a64afc3f683672dde030c21892a8802300bc07e800d002205ec38d4011801a00bc07e8c8100b60fe40d984f1004611fc241844f08aa114c0ab818102e205cc00883550d161334af180370862109c0e786c103962a242da811b03ae008434282dd201a290467f927e80230df43af80c5002d003601781b3001a00d402d80fd0806013c00884f1030a0e4c22a84f71711013e07e8403002611cc968839308aa13dc120817903e500d6006801308e600bc0d984d70aa6014c96880f305020e142278455050a4aa497292bf25b600d41b387ed022602740ba403582f2062c88e90090202013a006c01308e618b401781b3001a06ec0e1836f01fe00d426b988300a6210c9688e511db615a4227845506060c7406f8823257e3e3497292a9045219a420988bf107e1fd41348255323500d60d9800d06de03fc0e1801308e600bc02d80fd08065d9400892d11db64b6c85a8455065a0c0c0a68f8d078e4b9411480d8802300bc07e84032eca016c0e1801308e606cc2a480690c921f2c18e92cb214e00440c081b08023070c18e8391002611cc0d98b4f0dae0a0c80092b509b600440638c84801b00bc0d9806100a6016c07e8c8109e2100c011839308aa13dc5c4980f0a6606040b9855f01ae003450786d732f200d40f540538aa6014a030c01308e600bc0d992d11db60e4c03084550fd901860d991a3037a00bc22a85b91f1a0d9c1ab9079272e5c0407f927906964b6c11381d70a2a0362029c0130a92150c0a18201313622344169631198216dcc67402f805e06cc077807103760182017c0ef0366396c0e89721224200bc084813d01a61a042738053033d04f60d992e30816135c76e81c306de03fc06f97350ece1dcc24d813d00364aac1d186852dde4b9c9618345036a22b421e8edd08fe0c14313845130e256bc7c8413d8366126c1d4801b0d0a4b9c1a281b5115a151448f81b9020504269718edd002611cc20d92d32556) (ReplayFast.packedGroup 6 0x1a44018043111a222c4448a67270e2074983822506961124a1e8ad9048661e40f783ba8053000c0138543002615142a08019001e00240118b6314fa01441a0885d171e01a431a804c804f009c5c28027001e00242a4801300a22d6c0f38b7e804f003c0048027002215240288012804f003c00880070032003c48f81112eb661fc326804e801f0024000802701ee04d4065800f0286020c028803510f1003e01380f70002032c09a82cf006e000c00c8027000e0004065800901ee0adc06493b101721b7416788810eaa21dc992887d103a1eec43f87a906960b1409981350d961be416e80230426014400981770106102412499c506925fdc01485170a2a0164c9f846f0e06086412f83630626075400780af0352140c89881df1f69009e00180450002151400480970262009c009855100a201ac1dc8391061d009e00180010a8a001c167887f1b7618244338821023a1efc43e80450262025c07a80190d961be4011883715a2009c0b586a700aa01ac10986d7079a0e9436a82a906960d2402c87030626140c085812f04a2033c3f440598006084c2db86ff19c901562a280270d4e1b2caaa88c504561bfc23a8988808b03b40004025804a002a00cc40d00160064012ccb3123e308a00cc00b0032135462040198016001c0178609082222249d880dc8017000408180ed0209001e005801d000e006200ec001016e03dc08180e90105006600080ed000215140098009020a03ec09886cb0c721c8c43e87bb00a201ac03f8096800f002c00085490032007408292ef10ee4ecca3184970d4e03ecab18867004a000408292ef10fa001c0984025837e11d4022401d8002047ca1780250115006600080b701ee040c6a68082800f000c3dd80010d9603d404b822b058e5ea4003806a8017000c005800902be0064028801327f621dc97593d90ba60aec1d24019801604440068545104a1c84017887f10ee0d1c6dd92eb16920374c1881c6801b04440af87592f66079c5d5400b82c6000c00e85cf00d22224983888d1b7600342a8800a801b01540f88c41003a173c0348889260e222c40e8047003255642db800c8033004c023863b0b9e01a4445941d188222249ca94630d32207435380b50bea05b424a849713361eec44681930cee091c00c805f062e0b6202ac003003a173c0348889260e22346dd85410a86004c005c30f0722000c01181190b6e002402880470016356c31a94a3188100765ee800300122fe42e78069111a36ec011822300aa15042a1801300a20fe40fb801d053e18d4038405583e22ed2005c00100163312028c0030aa204849f783a90a3a08bcbf380d4808f0c24000403f8002292c5238ae3198a2e6c620402f807a0572016c01f06a100ae61284e1183100862a2951a80371a2c56240098006008c004822304ca004c2a4801b037607040e180ff004200ac23780e708e2061c19b81070b6e08ec401991d18c60b9401f8221072221dc44092eb0eaa159c286802d011601b428b932e805b03749ec87cb158100ae2a480290ad22a840458821103e0d043a992eb27f61a5c3954021800600ac00d81bb0012008c13280130c6e1524111897d004211bc1f8802c8057000c01180ff0036070c0e081bb0012099400986370a92088c131802b005e011423780e708e2061c08385b704760e9406086eb008e0414072806b0fe6647428b94b6808f0d1c9d385a71859011616e8549005215a4082881f0f9a20f2017c0030012008c13280130a92006c0dd8637044600b4237897c805b000c011836b031a05ec0ca841518963512015c003004603fc0e181c104460dac0c6835902f606540af826f24f24b8cc30822708aa10546a2401b8006006c1aa83350012008c13280130c6e15240af872310ee4bac015834b004200b41549549026100b62e9808f2f560212010c0030046099400986370a92057c39188810eaa21dc99293b310fa207401685bf0ba658bc01080cb005e1694087402d800603fc13280130c6e15240af872311021d5443b932525d64ecc43e881d055255241518021012e00bc08b85a500b600b43539462805f000c3ea85110b6e15942378186805b000c04b80f5048a18dc2a4872310ee4c949d9887d10fe016c2fa816b18a608ac1d282b100d500ae01180ff066a002431b854902be1c8c43b887d283a00ac00486370a92057c3918877264a4bac43e881d283a00b401785d302720a22017c6370a922ecc2d380fa805b00240af98612aa600bc082813b0f4e5ea418b8c8711e60dfc8b5402b866a4bac0af801d2aa6023c098808b0f4e52fc18b87968037000c011837d005a006c0fe80c5001209940098549005606249e483768057000c011837d005a006c0fe80c504460114af980470b220b84015829701a2148200dc00300460df40168187047e0e8400d84f11396062440695f30a9a060a00dc003004600b41be8187047e0e8411181ad0c1a002413280130a92059c28f97a301f25c442d2801b274613bc17780db09720dda016c00303f6008c179802d0cbe13c40c48a0d033a061c1f48265002606942d6402d8006008c11181fb035a061c1f188a105e613c40ce819b046a0fa4030808d03da0f1c043826500260d541ee89f5095a000c01180ff044e01f433c84670b5a1cd4056875b04b20f44c5b87690fca01448e64009805a))) (q (ReplayFast.packedGroup 6 0x43c06593b7002e05fa004c0030446001400081650016004428886df001204d407b800f00264bbc31b803100ae16dc23781ab0426020c0258064801f000c00280010022002407b813500161b7c0b282bd0106003c0324011800a0004003811701da02ea007c04b15950026002800100ea002a002c01b000e002c0028b7b1832129455d40058006006c0038009000a002c00682dd00461444007872b111a222c4479387100e20743aa80110b6e08bc38085c90d321b3c42e84df09ca137449582b5057a2e5c0098863290a0ebc0a5994308ea15aa008c003002a001c002800f0e5622249ca801b00460464009942f00220054003800d036252340b8817303b6006400d800b003a080c5c784a51005007600d800b172e129456c40198006001c0d88173001a084c01c99293282058200ac003000e0014007872b1116207444693870036002c006802307fe1f542db8119002600ac0d8948d080605c40b981db074a080c617821332520d0c2368160801f000c00d8007000a002c0068023066a168c1a083ff002a222c40e87d50f4616dc1458313023230bc0db8013007204b4007401580060d04006801b0b460cd4111802327b200641d2829528020d9406680cf077e031400a401b8006001c002800b001a008c0af801d003e1cac9ec834108220e9400d8128803f000c0af800b0046222c444881d0ea61f549778016803b000c0af8007000a002c00e84110e5622243a992ef00260af4565401d800600340af8007000a002c011801b003e04a400e803902222b2cb3488770c9a053a00fc003001a057c00380050016008c00d8129007a037200ec007181e247c5ba401b8006001c002886710ca1d4c97594cb06a100660018007000a00349ec8727074a194410582a8802f16dc08c8012801f002c0038c192a223092005c003001a10340078c41058a292c003860f00160b74571819716860d04344802500a600e4662400f8006006c00c800b02be001c307966b000a59a400e801f001e005c611401f8006002c003815f0036001420696690ca20d4453282a911ee02c4598400f80061534005800d02be001c307966b003600640029669003a007c1a8887725d61cac19a8023001e6574039401f8006002c003815f0036001420696690c9a0d441d28ad7145602c465c401d8006002c3268651001a084cc94825d166e00e4653401b8016057c003860f2cd618dc31c80130036044200cc003001600340af80070c1e59ac002966906a21914328887725d61cac19a80170552308c01c8090802f09ac005c40d020a0b140008165000e002c0d881690812022a007c003001a008c102824f07750036004835b00120db4001800d000e03f4007840d00be1b2c0d8803302d2001400f966926ce5ecc2ff887716924c94a9b400f800600241b98007001a03f40d8854d02d206040c2895f0526004c00e829d002e1524007806911162224a0e93070ea6523c0138c1910ea310200bc003000e0a4c009821b0046180c07e81730012005c207852708aa11740688227127a098c00c8d3b005100760018007001a03f42a681b1030a0a4c009895f00120dcc0c0821b0046180c67e84cd0dae0a0c00e8021002e103c293893d08aa089c2d5815102fa054c01d801900534d7c2388256804315242af8001008e003c034803f094a02048ad401d801a10140ac84550a92003c2d540198006088c01196ff02aa024414a83bb08aa09fa006c019027600240008165001a06040c4816906e60db400381990066257c200801d028e23c4204887d01f60e6408b401d8006001c011857f04ea1304b7e815530cd0066004800d06da05a4a4680070032057c00e8041022a14ec20488f117562d6c1f58c0e803b000c0038005004100660018007000a1c3c02f804702c60064162881300de2f44367848f00f614b200cc02917690036001800906e60db400380230142056cc72814111ba631410380a7011204ac0aa8019005a00340fa800f098100360af801d001900b6001800704261b5c2c9857504ba049200ec0070a8a07c4b35802f068e2ea200cc00102ca00cc00e805d003100a6421800700be058c60c80e11881009e0168bb4803f18e400f81dd14d900664218007020a03ec08b80e101ed003e2e78000800f169401a8019001e00a400380270db60d0439588890ea62e14365952314e500d600780070052247c0084029800e30945ad80351531001e013800f03e200a45b1802700321b2c00786db00120a6c40e81f1000e008c01b954901ba04a41544029800600643678009004e003c0f886db000e008c014829b103a00dcaa4815d01ba0aa419a8215089100de444937b0ea6004c0288092806b009c00c800f0db65ec498082a90c9a00d41d240298012009c00781f100462a8c014804308220aa40758013006e0144617404380060024013800f03e2001c5518029270e36ec00c86db00460d2c01a83a50c9a61dc6178051002618ec33b8243077607bcb7f83e50b4100d69d88006805300643678027001e07c436d80070046010a013c019001e1b6c00380090046009c2a28543002600a43678051006a2a8c617803700871f6c436888d00d24f644aa8049066a0e943228448806f000c0098dbb07be555201ac0030012009c2a18013000e006400785450db600a402886cf004605bc1a084a5058a) (q (ReplayFast.packedGroup 2 0x5a4a4680050002003401885b70032076c008837b00d6127c40140118012262c0b4800500020e9424f8076801f002c36f85110012262c0b98171291a0014000800d001e004c01885b70032076c09b400f800600242a680050002008c08c830f057a16dc1c88d5f00c5002600180050002002c00380230012) (ReplayFast.packedGroup 1 0x3800500020594004898b02d2000c08b810f058a102403c4003800600244c5854d0016004c0c282928017003c00586df0a2200244c5817302e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38621 : (runProg 6 (evenMask 217) (s38621,get4 s38621 0) p38621).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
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
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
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
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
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
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h47 h48 h64 h78 h94 h96 h103 h106 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u78 Z1529 78) 94) 96)
  have u90 := (R u96 (R u94 (R u78 Z1538 78) 94) 96)
  have u86 := (R u96 (R u94 (R u78 Z1540 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38621 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3703,(R Z7162 u64 64),(R u1 Z4 1)⟩,⟨Z948,Z4646,(R Z7615 u47 47),Z948⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5524 u93 93),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2731 53),(R Z6590 u47 47),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z167 68),Z3878,Z7259,(R u68 Z167 68)⟩,⟨Z1158,(R (R Z5088 u86 86) u93 93),(R Z7775 u64 64),Z1158⟩,⟨(R u103 Z2059 103),Z5802,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2901,Z6755,Z2901,Z2901⟩⟩,⟨⟨(R u1 Z392 1),Z4251,Z7375,(R u1 Z392 1)⟩,⟨Z1384,Z5218,Z1384,Z1384⟩,⟨Z2236,Z6022,Z2236,Z2236⟩,⟨(R Z3073 u64 64),Z6910,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z684 78) 94),(R Z4392 u93 93),(R Z7467 u64 64),(R u94 (R u78 Z684 78) 94)⟩,⟨(R u1 Z1672 1),(R Z5393 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2581,(R Z6284 u47 47),Z2581,Z2581⟩,⟨Z3417,(R Z7026 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3759,Z7184,(R u65 Z23 65)⟩,⟨(R u4 Z982 4),Z4691,Z7639,(R u4 Z982 4)⟩,⟨Z1948,(R Z5562 u93 93),Z1948,Z1948⟩,⟨(R u117 Z2750 117),Z6638,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4134 u86 86) u93 93),Z7279,(R u65 Z208 65)⟩,⟨Z1182,(R (R (R Z5112 u86 86) u93 93) u124 124),(R Z7796 u64 64),Z1182⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5826 u126 126),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2922 57),Z6787,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4296 u90 90),(R (R Z7396 u47 47) u64 64),(R (R Z462 u14 14) u42 42)⟩,⟨(R Z1419 u32 32),Z5281,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2295,(R Z6090 u47 47),Z2295,Z2295⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z6931 u64 64),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4418 u93 93),Z7484,(R u15 Z706 15)⟩,⟨Z1744,(R (R (R Z5415 u90 90) u124 124) u126 126),Z1744,Z1744⟩,⟨Z2635,(R Z6346 u64 64),Z2635,Z2635⟩,⟨Z3501,Z7049,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3800,(R Z7201 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1018,Z4718,(R Z7672 u64 64),Z1018⟩,⟨Z1972,(R (R (R Z5584 u93 93) u124 124) u126 126),Z1972,Z1972⟩,⟨(R u117 Z2785 117),(R Z6678 u47 47),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z281,(R (R Z4182 u86 86) u126 126),Z7298,Z281⟩,⟨(R Z1231 u86 86),(R Z5167 u86 86),(R Z7830 u47 47),(R Z1231 u86 86)⟩,⟨(R u106 Z2178 106),(R Z5858 u126 126),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2942 121),Z6837,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z544 u79 79),Z4324,Z7417,(R Z544 u79 79)⟩,⟨(R u15 Z1569 15),Z5309,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2348,(R Z6158 u47 47),Z2348,Z2348⟩,⟨Z3259,Z6953,Z3259,Z3259⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z4504 u124 124),Z7533,(R u96 (R u78 Z796 78) 96)⟩,⟨Z1805,Z5450,Z1805,Z1805⟩,⟨Z2671,Z6414,Z2671,Z2671⟩,⟨Z3572,(R Z7079 u47 47),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3840,Z7227,(R u4 Z146 4)⟩,⟨(R Z1101 u30 30),(R Z5067 u86 86),(R Z7704 u64 64),(R Z1101 u30 30)⟩,⟨(R u103 Z2023 103),(R Z5695 u124 124),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z6712 u64 64),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4222,Z7334,(R u4 Z347 4)⟩,⟨Z1347,(R Z5189 u86 86),(R Z7848 u64 64),Z1347⟩,⟨Z2213,Z5958,Z2213,Z2213⟩,⟨(R u57 Z3003 57),Z6884,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4360 u124 124),Z7438,(R u68 Z581 68)⟩,⟨(R u96 Z1639 96),(R (R (R Z5337 u90 90) u93 93) u124 124),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u48 Z2469 48),(R Z6224 u47 47),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3355,Z6990,Z3355,Z3355⟩⟩,⟨⟨Z890,(R Z4616 u126 126),(R Z7563 u64 64),Z890⟩,⟨(R u68 Z1853 68),Z5494,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2699,Z6486,Z2699,Z2699⟩,⟨Z3613,Z7123,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3721,(R Z7169 u64 64),(R u1 Z9 1)⟩,⟨Z958,Z4674,Z7621,Z958⟩,⟨(R u117 Z1917 117),(R (R Z5529 u93 93) u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2737 117),(R Z6598 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z171 68),Z3882,Z7263,(R u68 Z171 68)⟩,⟨Z1165,(R Z5096 u86 86),Z7783,Z1165⟩,⟨Z2072,Z5807,Z2072,Z2072⟩,⟨Z2905,(R Z6763 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u1 Z405 1),(R Z4256 u90 90),(R Z7380 u47 47),(R u1 Z405 1)⟩,⟨Z1389,(R Z5223 u93 93),Z1389,Z1389⟩,⟨Z2240,Z6034,Z2240,Z2240⟩,⟨(R Z3077 u64 64),(R Z6914 u47 47),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z688 78) 94),(R Z4402 u93 93),Z7472,(R u94 (R u78 Z688 78) 94)⟩,⟨(R u65 Z1694 65),(R Z5403 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2599,Z6298,Z2599,Z2599⟩,⟨Z3424,(R Z7031 u47 47),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3775,Z7188,(R u65 Z27 65)⟩,⟨(R u4 Z989 4),(R Z4698 u124 124),Z7655,(R u4 Z989 4)⟩,⟨Z1954,(R Z5572 u93 93),Z1954,Z1954⟩,⟨(R u53 Z2754 53),(R Z6650 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4154 u86 86),Z7283,(R u65 Z218 65)⟩,⟨Z1192,(R Z5130 u86 86),(R Z7814 u64 64),Z1192⟩,⟨(R u121 Z2126 121),(R Z5830 u126 126),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2929 57),Z6791,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R (R Z4304 u90 90) u124 124),Z7402,(R u106 (R u78 Z473 78) 106)⟩,⟨(R (R Z1444 u90 90) u124 124),(R Z5289 u124 124),(R (R Z1444 u90 90) u124 124),(R (R Z1444 u90 90) u124 124)⟩,⟨(R Z2319 u47 47),Z6102,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R Z3233 u64 64),Z6935,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u15 Z711 15),Z4484,(R Z7488 u64 64),(R u15 Z711 15)⟩,⟨(R u106 Z1755 106),(R Z5422 u93 93),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2658,Z6358,Z2658,Z2658⟩,⟨Z3531,Z7053,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3808,Z7211,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z4722 u124 124) u126 126),Z7676,(R u53 Z1032 53)⟩,⟨Z1976,Z5676,Z1976,Z1976⟩,⟨(R u53 Z2808 53),(R Z6688 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z310,(R Z4188 u86 86),Z7303,Z310⟩,⟨(R u57 Z1248 57),(R Z5171 u86 86),Z7835,(R u57 Z1248 57)⟩,⟨(R u106 Z2182 106),(R Z5862 u126 126),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2946,Z6857,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z551 4),Z4346,Z7423,(R u4 Z551 4)⟩,⟨(R u15 Z1573 15),(R (R Z5313 u90 90) u93 93),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u48 Z2362 48),Z6170,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u96 Z3299 96),(R Z6970 u64 64),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨(R u65 Z840 65),Z4512,Z7540,(R u65 Z840 65)⟩,⟨(R u4 Z1822 4),Z5475,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2675,Z6430,Z2675,Z2675⟩,⟨Z3579,Z7084,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3860,Z7234,(R u4 Z154 4)⟩,⟨Z1132,(R Z5072 u86 86),(R Z7717 u64 64),Z1132⟩,⟨(R u103 Z2027 103),(R Z5700 u126 126),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2866,Z6719,Z2866,Z2866⟩⟩,⟨⟨(R u68 Z361 68),Z4232,(R Z7342 u64 64),(R u68 Z361 68)⟩,⟨Z1363,(R Z5193 u90 90),Z1363,Z1363⟩,⟨Z2219,Z5974,Z2219,Z2219⟩,⟨(R u57 Z3013 57),Z6892,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z599,Z4365,Z7442,Z599⟩,⟨(R u96 (R u94 Z1643 94) 96),(R Z5355 u90 90),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨(R (R u48 (R Z2478 u47 47) 48) u64 64),Z6234,(R (R u48 (R Z2478 u47 47) 48) u64 64),(R (R u48 (R Z2478 u47 47) 48) u64 64)⟩,⟨Z3373,Z7005,Z3373,Z3373⟩⟩,⟨⟨(R Z914 u90 90),Z4629,Z7576,(R Z914 u90 90)⟩,⟨(R u68 Z1860 68),Z5498,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2714 u124 124),Z6502,(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3637,Z7141,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3733,Z7174,(R u1 Z13 1)⟩,⟨Z967,Z4680,(R Z7627 u47 47),Z967⟩,⟨Z1929,(R Z5553 u93 93),Z1929,Z1929⟩,⟨(R u117 Z2741 117),Z6610,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z175,Z3886,(R Z7269 u47 47),Z175⟩,⟨Z1172,(R (R Z5100 u86 86) u126 126),Z7787,Z1172⟩,⟨(R u57 Z2097 57),(R Z5811 u124 124),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2909,Z6777,Z2909,Z2909⟩⟩,⟨⟨(R u65 Z422 65),(R Z4278 u90 90),Z7386,(R u65 Z422 65)⟩,⟨Z1393,(R Z5230 u93 93),Z1393,Z1393⟩,⟨(R u48 Z2248 48),Z6050,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6920,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u94 (R u78 Z692 78) 94),(R Z4407 u93 93),(R Z7476 u47 47),(R u94 (R u78 Z692 78) 94)⟩,⟨Z1712,(R Z5407 u90 90),Z1712,Z1712⟩,⟨Z2607,Z6318,Z2607,Z2607⟩,⟨Z3462,(R (R Z7035 u47 47) u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3784,Z7193,(R u65 Z31 65)⟩,⟨(R u68 Z1004 68),(R Z4702 u126 126),(R Z7659 u64 64),(R u68 Z1004 68)⟩,⟨Z1962,(R Z5576 u93 93),Z1962,Z1962⟩,⟨(R u53 Z2758 53),(R Z6662 u47 47),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z244,(R Z4169 u86 86),(R Z7287 u47 47),Z244⟩,⟨Z1205,(R (R Z5136 u86 86) u126 126),Z7819,Z1205⟩,⟨(R u106 Z2166 106),Z5834,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2933 121),Z6800,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 Z506 15),(R Z4309 u90 90),Z7407,(R u15 Z506 15)⟩,⟨(R Z1472 u30 30),(R Z5300 u124 124),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2325,Z6122,Z2325,Z2325⟩,⟨Z3242,Z6941,Z3242,Z3242⟩⟩,⟨⟨(R u15 Z719 15),Z4493,Z7508,(R u15 Z719 15)⟩,⟨Z1779,(R Z5427 u93 93),Z1779,Z1779⟩,⟨Z2662,Z6378,Z2662,Z2662⟩,⟨Z3543,(R Z7067 u64 64),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3827,Z7215,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1065 117),(R Z4726 u124 124),(R Z7682 u47 47),(R u117 Z1065 117)⟩,⟨(R u103 Z2010 103),Z5681,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2821 53),(R Z6697 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z328 u79 79),Z4196,Z7309,(R Z328 u79 79)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5181 u86 86) u126 126),(R Z7839 u64 64),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u106 Z2186 106),(R (R Z5866 u124 124) u126 126),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z2951 57),Z6870,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4352,Z7429,(R u4 Z560 4)⟩,⟨Z1597,(R (R Z5324 u90 90) u124 124),Z1597,Z1597⟩,⟨(R u106 (R u78 Z2392 78) 106),Z6190,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3323,Z6978,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z851 65),Z4600,(R Z7549 u47 47),(R u65 Z851 65)⟩,⟨(R u4 Z1831 4),(R Z5479 u126 126),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2680,(R Z6448 u64 64),Z2680,Z2680⟩,⟨Z3586,Z7107,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3864,Z7239,(R u68 Z159 68)⟩,⟨Z1141,(R (R Z5079 u86 86) u90 90),(R Z7722 u64 64),Z1141⟩,⟨(R u48 Z2041 48),(R (R Z5705 u124 124) u126 126),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2880 u64 64),Z6734,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),Z4239,Z7362,(R u68 Z372 68)⟩,⟨Z1370,(R (R Z5206 u90 90) u126 126),Z1370,Z1370⟩,⟨Z2223,Z5994,Z2223,Z2223⟩,⟨(R u121 Z3037 121),Z6901,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4374 u93 93),Z7456,(R u78 Z632 78)⟩,⟨(R u96 (R u94 Z1647 94) 96),(R (R Z5361 u90 90) u126 126),(R u96 (R u94 Z1647 94) 96),(R u96 (R u94 Z1647 94) 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6250,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3380,Z7009,Z3380,Z3380⟩⟩,⟨⟨Z924,Z4636,(R Z7585 u47 47),Z924⟩,⟨Z1871,Z5502,Z1871,Z1871⟩,⟨(R Z2718 u124 124),Z6518,(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3645,Z7150,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3739,Z7180,(R u1 Z18 1)⟩,⟨(R u4 Z973 4),(R Z4686 u126 126),(R Z7632 u64 64),(R u4 Z973 4)⟩,⟨Z1939,(R (R Z5557 u93 93) u126 126),Z1939,Z1939⟩,⟨(R u117 Z2745 117),Z6622,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z193 1),(R Z4122 u86 86),Z7274,(R u1 Z193 1)⟩,⟨Z1178,(R (R Z5107 u86 86) u93 93),(R Z7791 u47 47),Z1178⟩,⟨(R Z2105 u42 42),(R Z5815 u124 124),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u57 Z2917 57),Z6781,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4284 u90 90),(R Z7392 u47 47),(R u65 Z430 65)⟩,⟨Z1404,(R Z5234 u93 93),Z1404,Z1404⟩,⟨(R Z2266 u42 42),Z6074,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3175,Z6925,Z3175,Z3175⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z4414 u93 93) u126 126),(R Z7480 u47 47),(R u78 Z696 78)⟩,⟨(R Z1736 u42 42),(R Z5411 u90 90),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2611,Z6334,Z2611,Z2611⟩,⟨Z3491,Z7041,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z35,Z3792,Z7197,Z35⟩,⟨(R u68 Z1012 68),Z4708,Z7665,(R u68 Z1012 68)⟩,⟨Z1968,(R Z5580 u93 93),Z1968,Z1968⟩,⟨(R u53 Z2762 53),(R Z6670 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4174 u86 86),(R (R Z7291 u47 47) u64 64),(R Z254 u14 14)⟩,⟨(R u96 Z1216 96),(R (R Z5162 u86 86) u124 124),Z7825,(R u96 Z1216 96)⟩,⟨(R u106 Z2174 106),(R Z5854 u124 124),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2937 121),Z6825,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z535,(R Z4314 u93 93),Z7411,Z535⟩,⟨(R u15 Z1565 15),(R Z5305 u126 126),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2344,Z6142,Z2344,Z2344⟩,⟨Z3246,(R Z6945 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),Z4499,Z7516,(R (R u15 Z731 15) u47 47)⟩,⟨(R Z1790 u39 39),Z5445,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2667,(R Z6398 u64 64),Z2667,Z2667⟩,⟨Z3550,Z7073,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3832,Z7223,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1088,(R Z4730 u126 126),(R Z7687 u64 64),Z1088⟩,⟨(R u103 Z2016 103),(R Z5685 u126 126),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 Z2836 117),(R (R Z6706 u47 47) u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4206,(R Z7319 u64 64),(R u4 Z340 4)⟩,⟨(R Z1311 u30 30),(R (R Z5185 u86 86) u126 126),Z7844,(R Z1311 u30 30)⟩,⟨Z2191,(R Z5870 u124 124),Z2191,Z2191⟩,⟨Z2999,(R Z6877 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z566 4),Z4356,(R Z7433 u64 64),(R u4 Z566 4)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R (R Z5331 u90 90) u93 93),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R u103 Z2444 103),Z6210,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3341,Z6983,Z3341,Z3341⟩⟩,⟨⟨Z882,Z4608,(R Z7556 u64 64),Z882⟩,⟨(R u4 Z1837 4),Z5484,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2690,Z6470,Z2690,Z2690⟩,⟨Z3593,Z7114,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3874,(R Z7245 u47 47),(R u68 Z163 68)⟩,⟨Z1152,(R (R Z5084 u86 86) u90 90),(R Z7729 u64 64),Z1152⟩,⟨(R u48 Z2047 48),Z5792,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2892,Z6749,Z2892,Z2892⟩⟩,⟨⟨(R u68 Z379 68),(R Z4244 u124 124),(R Z7367 u47 47),(R u68 Z379 68)⟩,⟨Z1377,Z5213,Z1377,Z1377⟩,⟨Z2230,Z6010,Z2230,Z2230⟩,⟨(R u121 Z3041 121),Z6905,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4387 u93 93),(R Z7460 u64 64),(R u78 Z680 78)⟩,⟨(R u96 Z1651 96),(R (R Z5387 u90 90) u124 124),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6270,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3388,Z7020,Z3388,Z3388⟩⟩,⟨⟨Z940,(R Z4640 u124 124),Z7601,Z940⟩,⟨(R u117 (R u103 Z1900 103) 117),(R (R Z5506 u124 124) u126 126),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2725 53),Z6570,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3670,(R Z7157 u64 64),Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3716,(R Z7164 u47 47),(R u1 Z5 1)⟩,⟨Z952,Z4647,(R Z7617 u64 64),Z952⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5526 u93 93),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2732 53),(R Z6592 u47 47),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z168 68),Z3879,Z7260,(R u68 Z168 68)⟩,⟨Z1160,(R Z5090 u86 86),(R Z7779 u47 47),Z1160⟩,⟨(R u103 Z2060 103),(R Z5804 u124 124),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2902,Z6758,Z2902,Z2902⟩⟩,⟨⟨(R u1 Z396 1),Z4252,(R Z7376 u64 64),(R u1 Z396 1)⟩,⟨Z1386,(R Z5219 u124 124),Z1386,Z1386⟩,⟨Z2237,(R Z6026 u64 64),Z2237,Z2237⟩,⟨(R Z3074 u64 64),Z6911,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4398 u93 93),Z7468,(R u78 Z685 78)⟩,⟨(R u1 Z1674 1),(R (R Z5394 u90 90) u124 124),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2582,Z6286,Z2582,Z2582⟩,⟨Z3418,Z7027,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3761,(R Z7185 u47 47),(R u65 Z24 65)⟩,⟨(R u4 Z984 4),Z4692,(R Z7640 u47 47),(R u4 Z984 4)⟩,⟨Z1949,(R (R Z5563 u93 93) u124 124),Z1949,Z1949⟩,⟨(R u117 Z2751 117),(R Z6642 u47 47),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4142 u86 86),(R Z7280 u47 47),(R u65 Z212 65)⟩,⟨Z1185,(R (R (R Z5113 u86 86) u93 93) u126 126),Z7801,Z1185⟩,⟨(R u121 Z2121 121),Z5827,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2926 57),Z6788,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4298 u90 90),(R Z7397 u64 64),(R Z464 u42 42)⟩,⟨(R Z1420 u32 32),(R Z5282 u124 124),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2313,Z6094,Z2313,Z2313⟩,⟨(R Z3183 u30 30),Z6932,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4419 u93 93),(R Z7485 u64 64),(R u15 Z707 15)⟩,⟨(R u106 Z1746 106),(R (R Z5416 u90 90) u124 124),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2637,(R Z6348 u64 64),Z2637,Z2637⟩,⟨Z3505,(R Z7050 u47 47),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3801,Z7203,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,Z4719,Z7673,Z1023⟩,⟨Z1973,(R (R Z5585 u93 93) u124 124),Z1973,Z1973⟩,⟨(R (R Z2805 u86 86) u126 126),(R Z6680 u47 47),(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩⟩,⟨⟨(R u15 Z289 15),(R (R Z4184 u86 86) u126 126),Z7299,(R u15 Z289 15)⟩,⟨(R u57 Z1239 57),(R Z5168 u86 86),(R (R Z7831 u47 47) u64 64),(R u57 Z1239 57)⟩,⟨(R u106 Z2179 106),Z5859,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 Z2943 121),Z6851,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z545 u79 79),Z4334,(R Z7420 u47 47),(R Z545 u79 79)⟩,⟨(R u15 Z1570 15),(R (R Z5310 u124 124) u126 126),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u48 Z2350 48),(R Z6160 u47 47),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3260,Z6957,Z3260,Z3260⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z4506 u126 126),Z7534,(R u96 (R u78 Z798 78) 96)⟩,⟨(R u103 Z1808 103),(R Z5451 u124 124),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2672,Z6418,Z2672,Z2672⟩,⟨Z3574,Z7080,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3854,Z7229,(R u4 Z147 4)⟩,⟨Z1129,(R Z5068 u86 86),Z7706,Z1129⟩,⟨(R u103 Z2024 103),Z5697,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2847 117),Z6714,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4223,Z7335,(R u4 Z351 4)⟩,⟨Z1349,(R (R (R Z5190 u86 86) u124 124) u126 126),(R (R Z7850 u47 47) u64 64),Z1349⟩,⟨(R Z2214 u47 47),Z5962,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u57 Z3010 57),Z6885,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4361 u126 126),Z7439,(R u68 Z587 68)⟩,⟨(R u96 Z1640 96),(R (R (R Z5338 u90 90) u93 93) u126 126),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u48 Z2472 48),Z6226,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3357,(R Z6991 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z894,Z4620,(R (R Z7565 u47 47) u64 64),Z894⟩,⟨(R u68 Z1854 68),Z5495,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2704,(R Z6490 u64 64),Z2704,Z2704⟩,⟨Z3620,Z7126,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3722,(R (R Z7171 u47 47) u64 64),(R u1 Z10 1)⟩,⟨Z961,Z4676,(R Z7622 u64 64),Z961⟩,⟨Z1924,(R (R Z5530 u93 93) u126 126),Z1924,Z1924⟩,⟨(R u117 Z2738 117),(R Z6600 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z172 68),Z3883,(R Z7264 u64 64),(R u68 Z172 68)⟩,⟨Z1166,(R Z5097 u86 86),(R Z7784 u47 47),Z1166⟩,⟨(R Z2082 u112 112),(R Z5808 u124 124),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z2906,Z6764,Z2906,Z2906⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4258 u90 90) u93 93),(R Z7382 u64 64),(R u65 Z415 65)⟩,⟨Z1390,(R Z5226 u93 93),Z1390,Z1390⟩,⟨Z2241,Z6038,Z2241,Z2241⟩,⟨(R Z3078 u64 64),Z6915,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4403 u93 93),(R Z7473 u64 64),(R u78 Z689 78)⟩,⟨(R u65 Z1698 65),(R Z5404 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2600,Z6302,Z2600,Z2600⟩,⟨Z3427,Z7032,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3776,Z7189,(R u65 Z28 65)⟩,⟨(R u4 Z990 4),(R Z4699 u124 124),Z7656,(R u4 Z990 4)⟩,⟨Z1957,(R Z5573 u93 93),Z1957,Z1957⟩,⟨(R u53 Z2755 53),(R Z6652 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4158 u86 86),(R Z7284 u47 47),(R u65 Z219 65)⟩,⟨Z1195,(R Z5132 u86 86),(R (R Z7816 u47 47) u64 64),Z1195⟩,⟨(R u121 Z2128 121),Z5831,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2930 121),(R Z6792 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R (R Z4305 u90 90) u126 126),Z7403,(R u106 (R u78 Z479 78) 106)⟩,⟨(R Z1469 u30 30),(R Z5290 u126 126),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2320,Z6106,Z2320,Z2320⟩,⟨(R (R Z3234 u47 47) u64 64),Z6937,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u15 Z713 15),Z4490,Z7495,(R u15 Z713 15)⟩,⟨Z1761,(R Z5423 u93 93),Z1761,Z1761⟩,⟨Z2659,Z6366,Z2659,Z2659⟩,⟨Z3534,Z7056,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z88,Z3809,(R Z7212 u47 47),Z88⟩,⟨(R u53 Z1038 53),(R (R Z4723 u124 124) u126 126),(R Z7677 u64 64),(R u53 Z1038 53)⟩,⟨(R u103 Z2005 103),(R Z5677 u124 124),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u53 Z2810 53),(R Z6690 u47 47),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u103 Z311 103),(R Z4190 u90 90),(R Z7304 u47 47),(R u103 Z311 103)⟩,⟨(R u57 Z1254 57),(R Z5178 u86 86),(R Z7836 u64 64),(R u57 Z1254 57)⟩,⟨(R u106 Z2183 106),(R Z5863 u124 124),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z2947 57),(R Z6862 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4349,Z7425,(R u4 Z554 4)⟩,⟨(R u96 Z1584 96),(R Z5319 u90 90),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u106 Z2379 106),Z6174,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R (R (R Z3311 u112 112) u124 124) u126 126),Z6971,(R (R (R Z3311 u112 112) u124 124) u126 126),(R (R (R Z3311 u112 112) u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z843 65),Z4590,Z7541,(R u65 Z843 65)⟩,⟨(R u4 Z1825 4),Z5476,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2677,Z6434,Z2677,Z2677⟩,⟨Z3581,Z7087,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3861,(R Z7235 u47 47),(R u4 Z156 4)⟩,⟨Z1134,(R (R Z5073 u86 86) u90 90),Z7719,Z1134⟩,⟨(R u103 Z2028 103),(R Z5702 u124 124),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2869,Z6725,Z2869,Z2869⟩⟩,⟨⟨(R u68 Z365 68),Z4234,(R Z7350 u47 47),(R u68 Z365 68)⟩,⟨Z1364,(R (R Z5194 u90 90) u93 93),Z1364,Z1364⟩,⟨Z2220,Z5978,Z2220,Z2220⟩,⟨(R u57 Z3014 57),Z6895,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z612 15),Z4366,(R Z7443 u64 64),(R u15 Z612 15)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R Z5358 u90 90),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R (R u48 (R Z2479 u47 47) 48) u64 64),Z6238,(R (R u48 (R Z2479 u47 47) 48) u64 64),(R (R u48 (R Z2479 u47 47) 48) u64 64)⟩,⟨Z3375,(R Z7006 u47 47),Z3375,Z3375⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z4630,(R Z7577 u64 64),(R (R Z915 u86 86) u90 90)⟩,⟨(R u68 Z1862 68),Z5499,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2715,Z6506,Z2715,Z2715⟩,⟨Z3641,(R Z7142 u47 47),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3735,Z7176,(R u1 Z14 1)⟩,⟨Z968,(R Z4682 u124 124),Z7628,Z968⟩,⟨Z1931,(R Z5554 u93 93),Z1931,Z1931⟩,⟨(R u117 Z2742 117),Z6614,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3907,Z7270,(R u1 Z176 1)⟩,⟨Z1174,(R Z5101 u86 86),(R Z7788 u47 47),Z1174⟩,⟨(R u57 Z2099 57),(R Z5812 u126 126),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2910,(R Z6778 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R u65 Z424 65),(R Z4280 u90 90),(R Z7387 u64 64),(R u65 Z424 65)⟩,⟨Z1394,(R Z5231 u93 93),Z1394,Z1394⟩,⟨(R u48 Z2249 48),Z6054,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6921,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4408 u93 93),Z7477,(R u78 Z693 78)⟩,⟨Z1724,(R Z5408 u90 90),Z1724,Z1724⟩,⟨Z2608,Z6322,Z2608,Z2608⟩,⟨Z3465,(R Z7036 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3786,Z7194,(R u65 Z32 65)⟩,⟨(R u68 Z1006 68),(R Z4704 u126 126),Z7660,(R u68 Z1006 68)⟩,⟨Z1963,(R Z5577 u93 93),Z1963,Z1963⟩,⟨(R u53 Z2759 53),(R Z6664 u47 47),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4170 u86 86),Z7288,(R Z249 u14 14)⟩,⟨(R Z1207 u32 32),(R Z5137 u86 86),Z7821,(R Z1207 u32 32)⟩,⟨(R u106 Z2167 106),(R (R Z5835 u124 124) u126 126),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2934 121),Z6818,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4310 u90 90),(R Z7408 u47 47),(R u15 Z512 15)⟩,⟨Z1473,(R Z5301 u126 126),Z1473,Z1473⟩,⟨Z2334,Z6126,Z2334,Z2334⟩,⟨Z3243,Z6942,Z3243,Z3243⟩⟩,⟨⟨(R u15 Z722 15),Z4494,Z7510,(R u15 Z722 15)⟩,⟨(R Z1787 u39 39),(R (R Z5428 u93 93) u124 124),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2663,Z6382,Z2663,Z2663⟩,⟨Z3546,Z7069,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3828,Z7216,(R u4 (R u1 Z92 1) 4)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z4727 u124 124),Z7683,(R (R Z1070 u86 86) u93 93)⟩,⟨(R u103 Z2011 103),Z5682,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2833 117),(R Z6698 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z334,(R Z4198 u93 93),Z7311,Z334⟩,⟨Z1302,(R Z5182 u86 86),(R (R Z7841 u47 47) u64 64),Z1302⟩,⟨(R u106 Z2187 106),(R Z5867 u124 124),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 Z2953 57),Z6872,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4353,Z7430,(R u4 Z561 4)⟩,⟨(R (R Z1605 u79 79) u93 93),(R (R Z5325 u90 90) u126 126),(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,⟨(R u103 Z2438 103),Z6198,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3331,(R Z6979 u47 47),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z854 65),Z4604,(R Z7551 u64 64),(R u65 Z854 65)⟩,⟨(R u4 Z1833 4),Z5480,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2681,Z6450,Z2681,Z2681⟩,⟨Z3587,Z7109,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3866,Z7242,(R u68 Z160 68)⟩,⟨Z1146,(R (R Z5080 u86 86) u90 90),(R Z7724 u47 47),Z1146⟩,⟨(R u48 Z2044 48),(R Z5706 u124 124),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2881 u64 64),Z6736,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z373 68),Z4240,Z7364,(R u68 Z373 68)⟩,⟨Z1372,(R Z5207 u90 90),Z1372,Z1372⟩,⟨Z2224,Z5998,Z2224,Z2224⟩,⟨(R u121 Z3038 121),Z6902,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4376 u93 93),Z7457,(R u78 Z634 78)⟩,⟨(R u96 (R u94 Z1648 94) 96),(R Z5362 u90 90),(R u96 (R u94 Z1648 94) 96),(R u96 (R u94 Z1648 94) 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6258,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3382,Z7014,Z3382,Z3382⟩⟩,⟨⟨Z930,(R Z4637 u124 124),Z7586,Z930⟩,⟨(R u53 Z1877 53),(R Z5503 u124 124),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2721 53),(R Z6521 u47 47),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3647,(R Z7151 u64 64),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3741,Z7181,(R u65 Z20 65)⟩,⟨(R u4 Z976 4),(R Z4688 u126 126),Z7634,(R u4 Z976 4)⟩,⟨Z1942,(R Z5558 u93 93),Z1942,Z1942⟩,⟨(R u117 Z2747 117),(R Z6626 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4126 u86 86) u90 90),(R Z7275 u47 47),(R u65 Z202 65)⟩,⟨Z1179,(R (R Z5109 u86 86) u93 93),(R Z7793 u64 64),Z1179⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5816 u126 126),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2918 57),Z6782,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4290 u90 90),Z7393,(R u65 Z431 65)⟩,⟨Z1410,Z5250,Z1410,Z1410⟩,⟨(R u106 Z2270 106),Z6078,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3179 u64 64),Z6927,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z697 78) 94),(R (R Z4415 u93 93) u126 126),Z7481,(R u94 (R u78 Z697 78) 94)⟩,⟨(R Z1738 u42 42),(R (R Z5412 u90 90) u124 124),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2613,(R Z6338 u47 47),Z2613,Z2613⟩,⟨Z3493,Z7042,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3794,Z7198,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4714 u126 126),(R Z7666 u64 64),(R u68 Z1013 68)⟩,⟨Z1969,(R (R Z5581 u93 93) u124 124),Z1969,Z1969⟩,⟨(R u53 Z2763 53),(R Z6672 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4175 u86 86),(R Z7292 u64 64),(R u78 Z263 78)⟩,⟨(R u96 Z1217 96),(R (R Z5163 u86 86) u126 126),(R Z7826 u64 64),(R u96 Z1217 96)⟩,⟨(R u106 Z2175 106),(R Z5855 u126 126),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2938 121),(R Z6826 u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4315 u93 93),Z7412,(R Z540 u79 79)⟩,⟨Z1566,Z5306,Z1566,Z1566⟩,⟨Z2345,Z6146,Z2345,Z2345⟩,⟨Z3247,Z6947,Z3247,Z3247⟩⟩,⟨⟨Z758,Z4500,Z7518,Z758⟩,⟨(R u103 Z1797 103),Z5446,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2668,(R Z6400 u64 64),Z2668,Z2668⟩,⟨Z3566,Z7074,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3833,(R Z7224 u47 47),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1098 u30 30),(R Z4732 u126 126),Z7699,(R Z1098 u30 30)⟩,⟨(R u103 Z2018 103),Z5686,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 Z2843 117),(R (R Z6708 u47 47) u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4208,(R Z7329 u47 47),(R u4 Z341 4)⟩,⟨(R Z1313 u30 30),(R Z5186 u86 86),(R Z7845 u64 64),(R Z1313 u30 30)⟩,⟨Z2198,(R Z5871 u126 126),Z2198,Z2198⟩,⟨(R u57 Z3000 57),(R Z6880 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4357 u124 124),Z7435,(R u68 Z574 68)⟩,⟨(R u96 (R u94 Z1636 94) 96),(R (R Z5332 u90 90) u93 93),(R u96 (R u94 Z1636 94) 96),(R u96 (R u94 Z1636 94) 96)⟩,⟨(R (R Z2450 u79 79) u112 112),Z6214,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3351,Z6985,Z3351,Z3351⟩⟩,⟨⟨Z885,(R Z4610 u124 124),(R Z7558 u47 47),Z885⟩,⟨(R u4 Z1838 4),(R Z5485 u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2692,Z6474,Z2692,Z2692⟩,⟨Z3594,Z7116,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3875,Z7246,(R u68 Z164 68)⟩,⟨Z1153,(R (R (R Z5085 u86 86) u90 90) u124 124),(R Z7730 u47 47),Z1153⟩,⟨(R u48 Z2050 48),(R Z5793 u124 124),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2893,Z6750,Z2893,Z2893⟩⟩,⟨⟨Z384,(R Z4246 u126 126),Z7368,Z384⟩,⟨Z1378,Z5214,Z1378,Z1378⟩,⟨Z2233,Z6014,Z2233,Z2233⟩,⟨(R Z3050 u124 124),Z6906,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u94 (R u78 Z681 78) 94),(R Z4388 u93 93),Z7461,(R u94 (R u78 Z681 78) 94)⟩,⟨(R u96 Z1652 96),(R (R Z5388 u90 90) u126 126),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6274,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3412,(R Z7021 u64 64),Z3412,Z3412⟩⟩,⟨⟨Z941,(R Z4642 u126 126),(R Z7602 u47 47),Z941⟩,⟨(R u117 Z1903 117),(R Z5507 u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2726 53),Z6574,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3675,Z7159,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3718,(R Z7166 u64 64),(R u1 Z7 1)⟩,⟨Z954,Z4648,Z7619,Z954⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5527 u93 93),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2735 53),Z6594,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z169 68),Z3880,Z7261,(R u68 Z169 68)⟩,⟨Z1161,(R Z5093 u86 86),(R Z7781 u64 64),Z1161⟩,⟨(R u103 Z2062 103),(R Z5805 u126 126),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2903,(R Z6761 u47 47),Z2903,Z2903⟩⟩,⟨⟨(R u1 Z398 1),(R Z4254 u90 90),Z7377,(R u1 Z398 1)⟩,⟨Z1387,(R Z5220 u126 126),Z1387,Z1387⟩,⟨Z2238,(R Z6028 u64 64),Z2238,Z2238⟩,⟨(R Z3075 u64 64),Z6912,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z686 78) 94),(R Z4400 u93 93),Z7469,(R u94 (R u78 Z686 78) 94)⟩,⟨(R u65 Z1689 65),(R (R Z5395 u90 90) u126 126),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2585,(R Z6290 u64 64),Z2585,Z2585⟩,⟨Z3420,Z7029,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3762,Z7186,(R u65 Z25 65)⟩,⟨(R u4 Z986 4),Z4693,Z7641,(R u4 Z986 4)⟩,⟨Z1950,(R (R Z5564 u93 93) u126 126),Z1950,Z1950⟩,⟨(R u117 Z2752 117),(R Z6644 u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4143 u86 86),Z7281,(R u65 Z213 65)⟩,⟨Z1186,(R (R Z5114 u86 86) u93 93),(R Z7802 u64 64),Z1186⟩,⟨(R u121 Z2123 121),Z5828,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2927 57),Z6789,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z4302 u90 90) u124 124),Z7399,(R (R Z466 u14 14) u42 42)⟩,⟨(R u96 Z1425 96),(R Z5283 u126 126),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R Z2316 u47 47),(R Z6098 u64 64),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3211,Z6933,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z708 15),(R Z4420 u93 93),(R Z7486 u47 47),(R u15 Z708 15)⟩,⟨(R u106 Z1749 106),(R (R Z5417 u90 90) u126 126),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2639,Z6350,Z2639,Z2639⟩,⟨Z3527,Z7051,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3803,Z7204,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1027 53),Z4720,Z7674,(R u53 Z1027 53)⟩,⟨Z1974,(R (R Z5586 u93 93) u126 126),Z1974,Z1974⟩,⟨Z2806,Z6682,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z295 15),(R Z4186 u86 86),Z7301,(R u15 Z295 15)⟩,⟨(R u57 Z1242 57),(R (R Z5169 u86 86) u124 124),(R Z7832 u64 64),(R u57 Z1242 57)⟩,⟨(R u106 Z2180 106),(R (R Z5860 u124 124) u126 126),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2944 121),(R Z6853 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z546,Z4336,Z7421,Z546⟩,⟨Z1571,(R Z5311 u124 124),Z1571,Z1571⟩,⟨(R u48 Z2351 48),Z6162,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3261,(R Z6958 u64 64),Z3261,Z3261⟩⟩,⟨⟨Z811,(R Z4508 u126 126),(R Z7536 u47 47),Z811⟩,⟨Z1815,(R Z5452 u126 126),Z1815,Z1815⟩,⟨Z2673,Z6422,Z2673,Z2673⟩,⟨Z3575,(R Z7081 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3858,Z7230,(R u4 Z152 4)⟩,⟨Z1130,(R (R Z5070 u86 86) u124 124),Z7712,Z1130⟩,⟨(R u103 Z2025 103),Z5698,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6715,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4224,Z7337,(R u4 Z352 4)⟩,⟨Z1353,(R (R Z5191 u86 86) u124 124),(R Z7851 u64 64),Z1353⟩,⟨(R Z2215 u47 47),Z5966,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z3011 57),Z6886,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4362 u126 126),Z7440,(R u68 Z590 68)⟩,⟨(R u96 Z1641 96),(R (R Z5339 u90 90) u93 93),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R (R u48 (R Z2475 u47 47) 48) u64 64),(R Z6230 u64 64),(R (R u48 (R Z2475 u47 47) 48) u64 64),(R (R u48 (R Z2475 u47 47) 48) u64 64)⟩,⟨Z3359,Z7003,Z3359,Z3359⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),Z4626,(R Z7566 u64 64),(R (R Z911 u86 86) u90 90)⟩,⟨(R u68 Z1857 68),(R Z5496 u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2705,(R Z6492 u64 64),Z2705,Z2705⟩,⟨Z3633,(R Z7127 u64 64),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3726,(R Z7172 u64 64),(R u1 Z11 1)⟩,⟨Z964,Z4678,(R Z7624 u47 47),Z964⟩,⟨Z1926,(R Z5531 u93 93),Z1926,Z1926⟩,⟨(R u117 Z2739 117),Z6602,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z173 68),Z3884,Z7265,(R u68 Z173 68)⟩,⟨Z1167,(R Z5098 u86 86),Z7785,Z1167⟩,⟨Z2083,(R Z5809 u126 126),Z2083,Z2083⟩,⟨Z2907,Z6767,Z2907,Z2907⟩⟩,⟨⟨(R u65 Z418 65),(R Z4266 u90 90),Z7383,(R u65 Z418 65)⟩,⟨Z1391,(R Z5227 u93 93),Z1391,Z1391⟩,⟨Z2242,Z6042,Z2242,Z2242⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6916 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u94 (R u78 Z690 78) 94),(R Z4404 u93 93),Z7474,(R u94 (R u78 Z690 78) 94)⟩,⟨(R u65 Z1700 65),(R (R Z5405 u90 90) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2602,Z6306,Z2602,Z2602⟩,⟨Z3430,(R Z7033 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3778,Z7190,(R u65 Z29 65)⟩,⟨(R u68 Z999 68),(R Z4700 u124 124),(R Z7657 u47 47),(R u68 Z999 68)⟩,⟨Z1959,(R (R Z5574 u93 93) u124 124),Z1959,Z1959⟩,⟨(R u53 Z2756 53),Z6654,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z225,(R Z4167 u86 86),Z7285,Z225⟩,⟨Z1198,(R Z5134 u86 86),(R Z7817 u64 64),Z1198⟩,⟨(R u106 Z2163 106),(R Z5832 u124 124),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2931 121),Z6795,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z493,(R (R Z4306 u90 90) u126 126),Z7404,Z493⟩,⟨(R Z1470 u30 30),Z5291,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2321 u47 47),Z6110,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R (R Z3235 u47 47) u64 64),Z6938,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u15 Z716 15),Z4491,Z7501,(R u15 Z716 15)⟩,⟨Z1765,(R Z5425 u93 93),Z1765,Z1765⟩,⟨Z2660,Z6370,Z2660,Z2660⟩,⟨Z3536,Z7062,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3823,Z7213,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1043 53),(R (R Z4724 u124 124) u126 126),Z7678,(R u53 Z1043 53)⟩,⟨(R u103 Z2007 103),(R Z5678 u126 126),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2817 53),(R Z6692 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u103 Z317 103),Z4194,Z7305,(R u103 Z317 103)⟩,⟨(R u121 Z1276 121),(R Z5179 u86 86),(R Z7837 u47 47),(R u121 Z1276 121)⟩,⟨(R u106 Z2184 106),(R Z5864 u126 126),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z2948 57),(R Z6868 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4350,Z7426,(R u4 Z555 4)⟩,⟨(R u96 Z1586 96),(R Z5321 u90 90),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u106 (R u78 Z2381 78) 106),Z6178,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3317,Z6973,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z845 65),Z4592,(R Z7545 u64 64),(R u65 Z845 65)⟩,⟨(R u4 Z1827 4),Z5477,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2678,Z6442,Z2678,Z2678⟩,⟨Z3583,Z7089,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3862,Z7236,(R u4 Z157 4)⟩,⟨Z1135,(R (R (R Z5074 u86 86) u90 90) u93 93),(R Z7720 u47 47),Z1135⟩,⟨(R u103 Z2029 103),(R Z5703 u126 126),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2872,(R Z6730 u64 64),Z2872,Z2872⟩⟩,⟨⟨(R u68 Z366 68),Z4236,Z7351,(R u68 Z366 68)⟩,⟨Z1367,(R Z5204 u90 90),Z1367,Z1367⟩,⟨Z2221,Z5982,Z2221,Z2221⟩,⟨(R u57 Z3015 57),Z6899,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z614 15),Z4367,Z7453,(R u15 Z614 15)⟩,⟨(R u96 (R u94 Z1645 94) 96),(R Z5359 u90 90),(R u96 (R u94 Z1645 94) 96),(R u96 (R u94 Z1645 94) 96)⟩,⟨(R (R u48 Z2480 48) u64 64),Z6242,(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,⟨Z3376,Z7007,Z3376,Z3376⟩⟩,⟨⟨(R (R Z916 u86 86) u90 90),Z4632,Z7582,(R (R Z916 u86 86) u90 90)⟩,⟨(R u68 Z1863 68),(R Z5500 u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2716 u124 124),Z6510,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3642,Z7143,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3737,Z7177,(R u1 Z15 1)⟩,⟨Z969,(R Z4683 u124 124),(R Z7629 u64 64),Z969⟩,⟨Z1935,(R Z5555 u93 93),Z1935,Z1935⟩,⟨(R u117 Z2743 117),(R Z6618 u47 47),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z3963 u124 124),(R Z7271 u64 64),(R u1 Z180 1)⟩,⟨Z1176,(R (R Z5103 u86 86) u93 93),Z7789,Z1176⟩,⟨(R u57 Z2100 57),Z5813,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2911,Z6779,Z2911,Z2911⟩⟩,⟨⟨(R u65 Z427 65),(R Z4282 u90 90),(R Z7389 u47 47),(R u65 Z427 65)⟩,⟨Z1396,(R (R Z5232 u93 93) u124 124),Z1396,Z1396⟩,⟨(R u48 Z2259 48),Z6058,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6923,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u94 (R u78 Z694 78) 94),(R (R Z4410 u93 93) u124 124),(R Z7478 u64 64),(R u94 (R u78 Z694 78) 94)⟩,⟨(R Z1734 u42 42),(R (R Z5409 u90 90) u124 124),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2609,Z6326,Z2609,Z2609⟩,⟨Z3467,Z7037,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3787,Z7195,(R u65 Z33 65)⟩,⟨(R u68 Z1008 68),Z4705,Z7661,(R u68 Z1008 68)⟩,⟨Z1965,(R (R Z5578 u93 93) u124 124),Z1965,Z1965⟩,⟨(R u53 Z2760 53),Z6666,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4171 u86 86),(R Z7289 u64 64),(R Z250 u14 14)⟩,⟨(R Z1208 u32 32),(R Z5157 u86 86),(R Z7822 u64 64),(R Z1208 u32 32)⟩,⟨(R u106 Z2169 106),(R Z5836 u124 124),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2935 121),Z6821,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z517,(R Z4311 u90 90),Z7409,Z517⟩,⟨Z1553,Z5302,Z1553,Z1553⟩,⟨Z2336,Z6134,Z2336,Z2336⟩,⟨Z3244,(R Z6943 u47 47),Z3244,Z3244⟩⟩,⟨⟨(R (R u15 Z727 15) u47 47),Z4496,(R Z7511 u64 64),(R (R u15 Z727 15) u47 47)⟩,⟨(R Z1788 u39 39),(R (R Z5429 u93 93) u126 126),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2665,Z6386,Z2665,Z2665⟩,⟨Z3547,Z7070,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3829,Z7220,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1079,(R Z4728 u124 124),(R Z7684 u64 64),Z1079⟩,⟨(R u103 Z2012 103),Z5683,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2834 117),(R Z6700 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4199 u93 93),Z7316,(R u4 Z335 4)⟩,⟨Z1304,(R Z5183 u86 86),(R Z7842 u64 64),Z1304⟩,⟨(R u106 Z2188 106),(R Z5868 u126 126),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z2955 57),(R Z6873 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4354,(R Z7431 u47 47),(R u4 Z563 4)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R Z5326 u90 90),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨Z2439,Z6202,Z2439,Z2439⟩,⟨Z3337,Z6980,Z3337,Z3337⟩⟩,⟨⟨Z864,Z4606,Z7553,Z864⟩,⟨(R u4 Z1834 4),Z5482,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2683,Z6458,Z2683,Z2683⟩,⟨Z3589,Z7110,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3868,Z7243,(R u68 Z161 68)⟩,⟨Z1148,(R (R Z5082 u86 86) u90 90),(R Z7726 u64 64),Z1148⟩,⟨(R u48 Z2045 48),(R Z5707 u126 126),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2883 u64 64),Z6740,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4242 u124 124),Z7365,(R u68 Z377 68)⟩,⟨Z1373,(R Z5208 u93 93),Z1373,Z1373⟩,⟨Z2225,Z6002,Z2225,Z2225⟩,⟨(R u121 Z3039 121),Z6903,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z4385 u93 93),(R Z7458 u47 47),(R (R Z651 u79 79) u93 93)⟩,⟨(R u96 Z1649 96),(R Z5382 u90 90),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6262,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3384,(R Z7015 u64 64),Z3384,Z3384⟩⟩,⟨⟨Z935,(R Z4638 u124 124),(R Z7587 u64 64),Z935⟩,⟨(R u53 Z1879 53),(R Z5504 u126 126),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2722 53),Z6526,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3649,(R Z7155 u47 47),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,Z7182,(R u65 Z21 65)⟩,⟨(R u4 Z978 4),Z4689,Z7635,(R u4 Z978 4)⟩,⟨Z1945,(R Z5560 u93 93),Z1945,Z1945⟩,⟨(R u117 Z2748 117),Z6630,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4127 u86 86) u90 90),Z7276,(R u65 Z206 65)⟩,⟨Z1180,(R (R Z5110 u86 86) u93 93),(R Z7794 u47 47),Z1180⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5824,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2920 57),Z6784,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z436,(R Z4291 u90 90),(R Z7394 u64 64),Z436⟩,⟨(R Z1415 u32 32),(R Z5256 u126 126),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u106 Z2272 106),Z6082,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R (R Z3180 u30 30) u64 64),Z6928,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z698 78) 94),(R (R Z4416 u93 93) u126 126),(R Z7482 u64 64),(R u94 (R u78 Z698 78) 94)⟩,⟨(R u106 Z1740 106),(R (R Z5413 u90 90) u126 126),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2623,(R Z6340 u47 47),Z2623,Z2623⟩,⟨Z3495,Z7044,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3797,(R Z7199 u47 47),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4716 u126 126),Z7669,(R u68 Z1015 68)⟩,⟨Z1970,(R (R Z5582 u93 93) u126 126),Z1970,Z1970⟩,⟨(R u117 Z2780 117),Z6674,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u78 Z269 78),(R (R Z4178 u86 86) u124 124),Z7295,(R u78 Z269 78)⟩,⟨(R u96 Z1226 96),(R Z5164 u86 86),Z7828,(R u96 Z1226 96)⟩,⟨(R u106 Z2176 106),Z5856,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2939 121),(R Z6828 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4316 u93 93),Z7414,(R Z541 u79 79)⟩,⟨(R u15 Z1567 15),(R Z5307 u124 124),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2346,Z6150,Z2346,Z2346⟩,⟨Z3256,Z6948,Z3256,Z3256⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z4501 u124 124),Z7520,(R u48 (R u15 Z765 15) 48)⟩,⟨(R u103 Z1802 103),Z5448,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2669,Z6402,Z2669,Z2669⟩,⟨Z3568,Z7076,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3835,Z7225,(R u4 Z144 4)⟩,⟨Z1099,(R Z5058 u86 86),Z7701,Z1099⟩,⟨(R u103 Z2021 103),Z5693,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z6709 u64 64),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4218,(R Z7331 u64 64),(R u4 Z345 4)⟩,⟨Z1341,(R (R Z5187 u86 86) u124 124),(R Z7846 u47 47),Z1341⟩,⟨(R Z2210 u47 47),(R (R Z5872 u124 124) u126 126),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3001 57),(R (R Z6882 u47 47) u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4358 u124 124),Z7436,(R u68 Z577 68)⟩,⟨(R u96 Z1637 96),(R (R Z5335 u90 90) u93 93),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u48 Z2465 48),Z6218,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3352,Z6986,Z3352,Z3352⟩⟩,⟨⟨Z887,(R Z4612 u124 124),(R Z7560 u64 64),Z887⟩,⟨(R u68 Z1848 68),(R Z5486 u126 126),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2693,Z6478,Z2693,Z2693⟩,⟨Z3595,(R Z7117 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3876,(R Z7247 u64 64),(R u68 Z165 68)⟩,⟨Z1154,(R (R (R Z5086 u86 86) u90 90) u126 126),(R (R Z7731 u47 47) u64 64),Z1154⟩,⟨(R Z2053 u39 39),(R Z5794 u126 126),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2897,Z6752,Z2897,Z2897⟩⟩,⟨⟨Z387,(R Z4248 u126 126),(R Z7369 u64 64),Z387⟩,⟨Z1379,Z5216,Z1379,Z1379⟩,⟨Z2234,(R Z6018 u47 47),Z2234,Z2234⟩,⟨Z3068,Z6908,Z3068,Z3068⟩⟩,⟨⟨(R u78 Z682 78),(R Z4390 u93 93),Z7462,(R u78 Z682 78)⟩,⟨(R u96 Z1657 96),(R Z5389 u90 90),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2560,Z6278,Z2560,Z2560⟩,⟨Z3413,Z7023,Z3413,Z3413⟩⟩,⟨⟨Z942,(R Z4644 u126 126),Z7603,Z942⟩,⟨(R u117 Z1905 117),(R Z5508 u126 126),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2728 53),Z6578,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3690,(R Z7160 u47 47),Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3719,Z7168,(R u1 Z8 1)⟩,⟨Z956,Z4673,(R Z7620 u47 47),Z956⟩,⟨(R u117 Z1914 117),(R Z5528 u93 93),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2736 53),(R Z6597 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z170 68),Z3881,(R Z7262 u47 47),(R u68 Z170 68)⟩,⟨Z1163,(R Z5094 u86 86),Z7782,Z1163⟩,⟨(R u103 Z2066 103),Z5806,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2904,Z6762,Z2904,Z2904⟩⟩,⟨⟨(R u1 Z401 1),(R Z4255 u90 90),Z7379,(R u1 Z401 1)⟩,⟨Z1388,Z5221,Z1388,Z1388⟩,⟨Z2239,Z6030,Z2239,Z2239⟩,⟨Z3076,Z6913,Z3076,Z3076⟩⟩,⟨⟨(R u78 Z687 78),(R Z4401 u93 93),(R Z7471 u47 47),(R u78 Z687 78)⟩,⟨(R u65 Z1692 65),(R Z5396 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2598,Z6294,Z2598,Z2598⟩,⟨Z3422,(R Z7030 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3763,(R Z7187 u64 64),(R u65 Z26 65)⟩,⟨(R u4 Z987 4),Z4694,(R Z7642 u64 64),(R u4 Z987 4)⟩,⟨Z1951,(R Z5565 u93 93),Z1951,Z1951⟩,⟨Z2753,Z6646,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z214 65),(R Z4144 u86 86),(R Z7282 u64 64),(R u65 Z214 65)⟩,⟨Z1189,(R Z5129 u86 86),(R Z7807 u64 64),Z1189⟩,⟨(R u121 Z2125 121),(R Z5829 u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2928 57),(R Z6790 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u106 Z470 106),(R (R Z4303 u90 90) u124 124),Z7400,(R u106 Z470 106)⟩,⟨(R u96 Z1426 96),Z5288,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R Z2318 u47 47),(R Z6100 u64 64),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R (R Z3232 u47 47) u64 64),Z6934,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u15 Z710 15),Z4482,(R (R Z7487 u47 47) u64 64),(R u15 Z710 15)⟩,⟨(R u106 Z1752 106),(R Z5419 u93 93),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2649,Z6354,Z2649,Z2649⟩,⟨Z3530,(R Z7052 u64 64),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3806,Z7209,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1030 53),(R (R Z4721 u124 124) u126 126),(R Z7675 u47 47),(R u53 Z1030 53)⟩,⟨Z1975,Z5672,Z1975,Z1975⟩,⟨(R u53 Z2807 53),(R Z6686 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z304 u39 39),(R Z4187 u86 86),Z7302,(R Z304 u39 39)⟩,⟨(R u57 Z1245 57),(R (R Z5170 u86 86) u126 126),(R Z7834 u47 47),(R u57 Z1245 57)⟩,⟨(R u106 Z2181 106),(R Z5861 u124 124),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 Z2945 121),(R Z6855 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4338,(R Z7422 u64 64),(R u4 Z548 4)⟩,⟨(R u15 Z1572 15),(R Z5312 u126 126),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2356,(R Z6166 u64 64),Z2356,Z2356⟩,⟨Z3263,Z6960,Z3263,Z3263⟩⟩,⟨⟨(R u1 Z814 1),Z4510,(R Z7538 u64 64),(R u1 Z814 1)⟩,⟨Z1818,Z5473,Z1818,Z1818⟩,⟨Z2674,Z6426,Z2674,Z2674⟩,⟨Z3577,Z7083,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3859,Z7232,(R u4 Z153 4)⟩,⟨Z1131,(R (R Z5071 u86 86) u126 126),(R Z7715 u47 47),Z1131⟩,⟨(R u103 Z2026 103),(R Z5699 u124 124),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2859,Z6716,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z353 4),Z4230,Z7341,(R u4 Z353 4)⟩,⟨Z1358,(R (R Z5192 u86 86) u126 126),(R (R Z7852 u47 47) u64 64),Z1358⟩,⟨Z2216,Z5970,Z2216,Z2216⟩,⟨(R u57 Z3012 57),Z6889,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4364 u126 126),(R Z7441 u47 47),(R u68 Z592 68)⟩,⟨(R u96 Z1642 96),(R Z5354 u90 90),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R (R u48 (R Z2477 u47 47) 48) u64 64),(R Z6232 u64 64),(R (R u48 (R Z2477 u47 47) 48) u64 64),(R (R u48 (R Z2477 u47 47) 48) u64 64)⟩,⟨Z3372,Z7004,Z3372,Z3372⟩⟩,⟨⟨(R Z913 u86 86),Z4628,Z7567,(R Z913 u86 86)⟩,⟨(R u68 Z1859 68),(R Z5497 u126 126),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2713 u124 124),Z6498,(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3635,Z7139,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3729,Z7173,(R u1 Z12 1)⟩,⟨Z966,Z4679,(R Z7626 u64 64),Z966⟩,⟨Z1928,(R Z5551 u93 93),Z1928,Z1928⟩,⟨(R u117 Z2740 117),Z6606,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3885,Z7266,(R u68 Z174 68)⟩,⟨Z1169,(R (R Z5099 u86 86) u124 124),(R Z7786 u64 64),Z1169⟩,⟨(R u57 Z2095 57),Z5810,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2908,Z6770,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z421 65),(R Z4268 u90 90),(R Z7385 u47 47),(R u65 Z421 65)⟩,⟨Z1392,(R Z5229 u93 93),Z1392,Z1392⟩,⟨(R u48 Z2247 48),Z6046,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6917,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4406 u93 93),Z7475,(R u78 Z691 78)⟩,⟨Z1706,(R (R Z5406 u90 90) u126 126),Z1706,Z1706⟩,⟨Z2605,Z6314,Z2605,Z2605⟩,⟨Z3460,(R Z7034 u47 47),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3780,Z7191,(R u65 Z30 65)⟩,⟨(R u68 Z1002 68),(R Z4701 u126 126),Z7658,(R u68 Z1002 68)⟩,⟨Z1961,(R (R Z5575 u93 93) u126 126),Z1961,Z1961⟩,⟨(R u53 Z2757 53),Z6658,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z228,(R Z4168 u86 86),(R Z7286 u64 64),Z228⟩,⟨(R Z1203 u32 32),(R (R Z5135 u86 86) u124 124),Z7818,(R Z1203 u32 32)⟩,⟨(R u106 Z2164 106),(R Z5833 u126 126),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2932 121),Z6798,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 Z500 15),(R (R Z4308 u90 90) u126 126),Z7405,(R u15 Z500 15)⟩,⟨(R Z1471 u30 30),Z5298,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2323,Z6118,Z2323,Z2323⟩,⟨(R Z3237 u47 47),Z6940,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u15 Z717 15),Z4492,Z7503,(R u15 Z717 15)⟩,⟨Z1773,(R Z5426 u93 93),Z1773,Z1773⟩,⟨Z2661,Z6374,Z2661,Z2661⟩,⟨Z3540,(R Z7065 u47 47),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3826,(R Z7214 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1062 117),(R Z4725 u124 124),(R Z7681 u64 64),(R u117 Z1062 117)⟩,⟨(R u103 Z2008 103),Z5679,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2819 53),Z6694,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u103 Z323 103),Z4195,(R Z7306 u64 64),(R u103 Z323 103)⟩,⟨(R u121 Z1277 121),(R (R Z5180 u86 86) u124 124),Z7838,(R u121 Z1277 121)⟩,⟨(R u106 Z2185 106),Z5865,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 Z2950 57),Z6869,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4351,Z7428,(R u4 Z557 4)⟩,⟨(R u96 Z1588 96),(R Z5323 u90 90),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u78 Z2383 78),Z6182,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3321,Z6976,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z849 65),Z4598,Z7546,(R u65 Z849 65)⟩,⟨(R u4 Z1828 4),(R Z5478 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2679,(R Z6446 u64 64),Z2679,Z2679⟩,⟨Z3585,Z7093,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3863,(R Z7237 u64 64),(R u4 Z158 4)⟩,⟨Z1137,(R (R Z5076 u86 86) u90 90),Z7721,Z1137⟩,⟨Z2030,Z5704,Z2030,Z2030⟩,⟨Z2878,Z6733,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z367 68),Z4238,(R Z7352 u64 64),(R u68 Z367 68)⟩,⟨Z1369,(R (R Z5205 u90 90) u124 124),Z1369,Z1369⟩,⟨Z2222,Z5986,Z2222,Z2222⟩,⟨(R u121 Z3036 121),(R Z6900 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z615 15),Z4368,Z7455,(R u15 Z615 15)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R (R Z5360 u90 90) u124 124),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2507,Z6246,Z2507,Z2507⟩,⟨Z3378,(R Z7008 u64 64),Z3378,Z3378⟩⟩,⟨⟨Z917,Z4634,Z7584,Z917⟩,⟨(R u68 Z1864 68),(R Z5501 u126 126),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2717 u124 124),Z6514,(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3644,(R Z7144 u64 64),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3738,Z7179,(R u1 Z16 1)⟩,⟨Z970,(R Z4684 u124 124),(R (R Z7631 u47 47) u64 64),Z970⟩,⟨Z1937,(R (R Z5556 u93 93) u124 124),Z1937,Z1937⟩,⟨(R u117 Z2744 117),(R Z6620 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3970,Z7272,(R u1 Z186 1)⟩,⟨Z1177,(R (R Z5106 u86 86) u93 93),(R Z7790 u64 64),Z1177⟩,⟨(R u57 Z2102 57),(R (R Z5814 u124 124) u126 126),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2914 57),Z6780,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4283 u90 90),(R Z7391 u64 64),(R u65 Z428 65)⟩,⟨Z1398,(R (R Z5233 u93 93) u126 126),Z1398,Z1398⟩,⟨(R u48 Z2261 48),Z6070,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6924,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u94 (R u78 Z695 78) 94),(R (R Z4412 u93 93) u124 124),Z7479,(R u94 (R u78 Z695 78) 94)⟩,⟨Z1735,(R (R Z5410 u90 90) u126 126),Z1735,Z1735⟩,⟨Z2610,Z6330,Z2610,Z2610⟩,⟨Z3489,Z7038,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3789,Z7196,(R u65 Z34 65)⟩,⟨(R u68 Z1010 68),Z4706,Z7663,(R u68 Z1010 68)⟩,⟨Z1966,(R (R Z5579 u93 93) u126 126),Z1966,Z1966⟩,⟨(R u53 Z2761 53),(R Z6669 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z253 u14 14),(R Z4172 u86 86),(R Z7290 u47 47),(R Z253 u14 14)⟩,⟨(R u96 Z1213 96),(R Z5159 u86 86),(R Z7824 u47 47),(R u96 Z1213 96)⟩,⟨(R u106 Z2173 106),(R Z5837 u126 126),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2936 121),Z6823,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z529,(R Z4312 u90 90),(R Z7410 u64 64),Z529⟩,⟨Z1564,(R Z5304 u124 124),Z1564,Z1564⟩,⟨Z2342,Z6138,Z2342,Z2342⟩,⟨Z3245,Z6944,Z3245,Z3245⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),Z4498,Z7513,(R (R u15 Z728 15) u47 47)⟩,⟨Z1789,(R Z5430 u93 93),Z1789,Z1789⟩,⟨Z2666,Z6394,Z2666,Z2666⟩,⟨Z3548,Z7071,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3830,Z7221,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1082,(R Z4729 u126 126),(R (R Z7686 u47 47) u64 64),Z1082⟩,⟨(R u103 Z2013 103),(R Z5684 u124 124),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z6702 u47 47),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4200 u93 93),(R Z7317 u47 47),(R u4 Z339 4)⟩,⟨(R Z1310 u30 30),(R (R Z5184 u86 86) u124 124),(R Z7843 u47 47),(R Z1310 u30 30)⟩,⟨Z2189,(R (R Z5869 u124 124) u126 126),Z2189,Z2189⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6874,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4355,Z7432,(R u4 Z564 4)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R (R Z5328 u90 90) u93 93),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R u103 Z2441 103),Z6206,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3339,(R Z6981 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z875,Z4607,Z7555,Z875⟩,⟨(R u4 Z1836 4),Z5483,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2684,Z6462,Z2684,Z2684⟩,⟨Z3591,Z7112,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3873,Z7244,(R u68 Z162 68)⟩,⟨Z1151,(R (R Z5083 u86 86) u90 90),Z7728,Z1151⟩,⟨Z2046,Z5791,Z2046,Z2046⟩,⟨Z2891,Z6748,Z2891,Z2891⟩⟩,⟨⟨(R u68 Z378 68),(R Z4243 u124 124),Z7366,(R u68 Z378 68)⟩,⟨Z1375,Z5210,Z1375,Z1375⟩,⟨Z2228,Z6006,Z2228,Z2228⟩,⟨(R u121 Z3040 121),Z6904,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4386 u93 93),Z7459,(R u78 Z679 78)⟩,⟨(R u96 Z1650 96),(R Z5386 u90 90),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6266,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3385,Z7017,Z3385,Z3385⟩⟩,⟨⟨Z938,(R Z4639 u124 124),Z7599,Z938⟩,⟨(R Z1893 u39 39),Z5505,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u53 Z2724 53),(R Z6530 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3651,Z7156,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,Z7183,(R u65 Z22 65)⟩,⟨(R u4 Z980 4),Z4690,Z7637,(R u4 Z980 4)⟩,⟨Z1946,(R Z5561 u93 93),Z1946,Z1946⟩,⟨(R u117 Z2749 117),Z6634,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4130 u86 86),(R Z7277 u64 64),(R u65 Z207 65)⟩,⟨Z1181,(R (R Z5111 u86 86) u93 93),(R (R Z7795 u47 47) u64 64),Z1181⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5825 u124 124),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2921 57),Z6785,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z440,(R Z4294 u90 90),(R Z7395 u47 47),Z440⟩,⟨Z1418,Z5277,Z1418,Z1418⟩,⟨(R (R Z2293 u112 112) u124 124),Z6086,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z6929 u47 47),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u78 Z700 78),(R Z4417 u93 93),(R Z7483 u47 47),(R u78 Z700 78)⟩,⟨(R u106 Z1743 106),(R Z5414 u90 90),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2634,Z6342,Z2634,Z2634⟩,⟨Z3498,Z7047,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3799,Z7200,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1016 68),Z4717,Z7671,(R u68 Z1016 68)⟩,⟨Z1971,(R Z5583 u93 93),Z1971,Z1971⟩,⟨(R u117 Z2782 117),(R Z6677 u47 47),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z277 u86 86),(R (R Z4179 u86 86) u124 124),Z7296,(R Z277 u86 86)⟩,⟨(R u96 Z1228 96),(R Z5166 u86 86),(R Z7829 u64 64),(R u96 Z1228 96)⟩,⟨(R u106 Z2177 106),(R Z5857 u124 124),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2940 121),Z6833,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z543,Z4322,Z7415,Z543⟩,⟨Z1568,(R Z5308 u126 126),Z1568,Z1568⟩,⟨Z2347,Z6154,Z2347,Z2347⟩,⟨Z3258,Z6952,Z3258,Z3258⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z4502 u124 124),(R Z7521 u64 64),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u103 Z1803 103),Z5449,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2670,Z6406,Z2670,Z2670⟩,⟨Z3570,Z7077,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3837,(R Z7226 u64 64),(R u4 Z145 4)⟩,⟨(R Z1100 u30 30),(R (R Z5059 u86 86) u93 93),(R Z7702 u47 47),(R Z1100 u30 30)⟩,⟨(R u103 Z2022 103),Z5694,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2845 117),(R Z6710 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4220,Z7332,(R u4 Z346 4)⟩,⟨Z1346,(R (R Z5188 u86 86) u126 126),(R (R Z7847 u47 47) u64 64),Z1346⟩,⟨(R Z2212 u47 47),Z5954,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3002 57),(R Z6883 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4359 u124 124),Z7437,(R u68 Z580 68)⟩,⟨(R u96 Z1638 96),(R (R Z5336 u90 90) u93 93),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u48 Z2467 48),(R Z6222 u47 47),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3353,(R Z6989 u47 47),Z3353,Z3353⟩⟩,⟨⟨Z888,(R Z4614 u126 126),Z7562,Z888⟩,⟨(R u68 Z1851 68),Z5487,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2698,(R Z6482 u47 47),Z2698,Z2698⟩,⟨Z3596,Z7122,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3877,Z7257,(R u68 Z166 68)⟩,⟨Z1155,(R (R Z5087 u86 86) u90 90),(R Z7732 u64 64),Z1155⟩,⟨(R u103 Z2057 103),Z5795,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2898,Z6753,Z2898,Z2898⟩⟩,⟨⟨(R u1 Z389 1),Z4250,Z7372,(R u1 Z389 1)⟩,⟨Z1381,Z5217,Z1381,Z1381⟩,⟨Z2235,(R Z6020 u47 47),Z2235,Z2235⟩,⟨Z3072,Z6909,Z3072,Z3072⟩⟩,⟨⟨(R u78 Z683 78),(R Z4391 u93 93),Z7466,(R u78 Z683 78)⟩,⟨(R u1 Z1663 1),(R Z5391 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,(R Z6282 u47 47),Z2576,Z2576⟩,⟨Z3415,Z7025,Z3415,Z3415⟩⟩,⟨⟨Z944,Z4645,(R Z7604 u64 64),Z944⟩,⟨(R u117 Z1907 117),(R Z5523 u93 93),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2729 53),Z6581,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3691,Z7161,Z3691,Z3691⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38621 ok38621)
