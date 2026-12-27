import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s21781 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125354929586254) (lf 90117) (lf 90117)) (node (lf 8781505959233624260750) (lf 139646433181774) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 66528037642343) (lf 140751447654420) (lf 66528037642343) (lf 66528037642343)) (lf 3342681)) (node (node (lf 9887797105876965343236) (lf 1026915279751987244) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 4765294659) (lf 1144039658134405220) (lf 4765294659) (lf 4765294659)) (node (lf 7584210991) (lf 1153049058291286042) (lf 7584210991) (lf 7584210991)) (lf 9060319237)) (node (node (lf 5972959257) (lf 1116988373153349678) (lf 5972959257) (lf 5972959257)) (node (lf 44535523106831) (lf 720652909951582220) (lf 44535523106831) (lf 44535523106831)) (node (lf 17181909224) (lf 1153035864956862502) (lf 17181909224) (lf 17181909224)) (lf 9060319290)) (node (node (lf 88859811084653856798556166) (lf 126450683035706) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16711885001) (lf 1153030365788028942) (lf 16711885001) (lf 16711885001)) (node (lf 3227927) (lf 1153049061244076102) (lf 3227927) (lf 3227927)) (lf 1117019160485757030))) (node (node (node (lf 565253) (lf 126454441230432) (lf 565253) (lf 565253)) (node (lf 11879686313) (lf 117656066408534) (lf 11879686313) (lf 11879686313)) (node (lf 132506789404841) (lf 8560009908611962896406) (lf 132506789404841) (lf 132506789404841)) (lf 3506533)) (node (node (lf 1140973581) (lf 1144008871808598060) (lf 1140973581) (lf 1140973581)) (node (lf 56630687948871) (lf 87967574458400) (lf 56630687948871) (lf 56630687948871)) (node (lf 13577312605488510992464) (lf 1153018272367902752) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 10604306528)) (node (node (lf 10738679948) (lf 117653516156982) (lf 10738679948) (lf 10738679948)) (node (lf 62127843418129) (lf 936825693676208140) (lf 62127843418129) (lf 62127843418129)) (node (lf 14093884496544365527102) (lf 1153029268558086192) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 9060433996)) (node (node (lf 15637749927) (lf 126452159529018) (lf 15637749927) (lf 15637749927)) (node (lf 52232909938767) (lf 140747823333396) (lf 52232909938767) (lf 52232909938767)) (lf 3359023) (lf 94568603828268))) (node (node (node (lf 598033) (lf 139648580960380) (lf 598033) (lf 598033)) (node (lf 11511308765289750265880) (lf 1117018059967332442) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 909411) (lf 972859988790149142) (lf 909411) (lf 909411)) (lf 3408241)) (node (node (lf 14026940557) (lf 95665833558062) (lf 14026940557) (lf 14026940557)) (node (lf 5436416069) (lf 127550328954940) (lf 5436416069) (lf 5436416069)) (node (lf 9445818464107210014896) (lf 7969885240535582031904) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 94566321848327)) (node (node (lf 122608365592731) (lf 125351037239350) (lf 122608365592731) (lf 122608365592731)) (node (lf 1777861) (lf 1044913185855012878) (lf 1777861) (lf 1777861)) (node (lf 3162371) (lf 140750776483896) (lf 3162371) (lf 3162371)) (lf 136347495546887)) (node (node (lf 11068532865973856059404) (lf 1144031961552699468) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1585320401457315872) (lf 1044926379994693652) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3473723) (lf 1116988375703683118))) (node (node (node (lf 1006739467) (lf 94564442914860) (lf 1006739467) (lf 1006739467)) (node (lf 12819226783) (lf 1080990361923141728) (lf 12819226783) (lf 12819226783)) (node (lf 7584194637) (lf 1153049058022850582) (lf 7584194637) (lf 7584194637)) (lf 3375485)) (node (node (lf 10256777044238889312262) (lf 1144009971320061998) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1663051) (lf 999876089398591500) (lf 1663051) (lf 1663051)) (node (lf 8121147495) (lf 1153018272770555942) (lf 8121147495) (lf 8121147495)) (lf 1144009971319816199)) (node (node (lf 1297089471455625232) (lf 117653516156986) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 118761685827734) (lf 8560009904213916385294) (lf 118761685827734) (lf 118761685827734)) (node (lf 3244301) (lf 1153029269497610302) (lf 3244301) (lf 3244301)) (lf 8322236421)) (node (node (lf 91277957943849737030778894) (lf 126452159529036) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1892455) (lf 17180360724) (lf 1892455) (lf 1892455)) (lf 3391821) (lf 10603987002)))) (node (node (node (node (lf 548871) (lf 10604216398) (lf 548871) (lf 548871)) (node (lf 62125695688749) (lf 139646433230926) (lf 62125695688749) (lf 62125695688749)) (node (lf 62129454227529) (lf 140752387293204) (lf 62129454227529) (lf 62129454227529)) (lf 3473755)) (node (node (lf 94567664820362) (lf 8855401020266358947884) (lf 94567664820362) (lf 94567664820362)) (node (lf 111063963566275) (lf 1144040757646032998) (lf 111063963566275) (lf 111063963566275)) (node (lf 8523735119) (lf 7305658338692754096160) (lf 8523735119) (lf 8523735119)) (lf 136348502523909)) (node (node (lf 14563942553) (lf 8855473078959908634670) (lf 14563942553) (lf 14563942553)) (node (lf 100949364644900102929465414) (lf 1153009474932572172) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1024123) (lf 1153049059096592422) (lf 1024123) (lf 1024123)) (lf 9060483130)) (node (node (lf 126455112851590) (lf 139646433181754) (lf 126455112851590) (lf 126455112851590)) (node (lf 50033349713947) (lf 1153040261392826382) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195163) (lf 1153043564356943952) (lf 3195163) (lf 3195163)) (lf 131950456045680))) (node (node (node (lf 319495) (lf 139648580960352) (lf 319495) (lf 319495)) (node (lf 16174686353) (lf 117656066457686) (lf 16174686353) (lf 16174686353)) (node (lf 136905372803273) (lf 7674593214670058078230) (lf 136905372803273) (lf 136905372803273)) (lf 3457383)) (node (node (lf 2214731789) (lf 1026915281362780204) (lf 2214731789) (lf 2214731789)) (node (lf 127008023060679) (lf 91266109374502) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507192074417) (lf 999887084515164192) (lf 132507192074417) (lf 132507192074417)) (lf 136350046150776)) (node (node (lf 122606352326811) (lf 136347495530550) (lf 122606352326811) (lf 122606352326811)) (node (lf 101553901350691461298454544) (lf 7674728317161321299980) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 141304358756543) (lf 8560226095687728234544) (lf 141304358756543) (lf 141304358756543)) (lf 131948912148487)) (node (node (lf 3154485291) (lf 1144046255204073530) (lf 3154485291) (lf 3154485291)) (node (lf 12913288357932668993614) (lf 87964957016084) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 3211569) (lf 1035922482899238956))) (node (node (node (lf 1187975) (lf 783720901484331052) (lf 1187975) (lf 1187975)) (node (lf 33539064422427) (lf 126452159529050) (lf 33539064422427) (lf 33539064422427)) (node (lf 811083) (lf 7674701301061115166742) (lf 811083) (lf 811083)) (lf 3506545)) (node (node (lf 7674638256168252850316) (lf 95663551889454) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 7047094345) (lf 639588114242846732) (lf 7047094345) (lf 7047094345)) (node (lf 9445818463007429755056) (lf 8560226086891635212320) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 95666571755566)) (node (node (lf 122608365592719) (lf 139646433230902) (lf 122608365592719) (lf 122608365592719)) (node (lf 52232775720983) (lf 7674521152677973508110) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326211) (lf 140752387293240) (lf 3326211) (lf 3326211)) (lf 139647037456462)) (node (node (lf 15906250925) (lf 8322236492) (lf 15906250925) (lf 15906250925)) (node (lf 811075) (lf 936845484885409812) (lf 811075) (lf 811075)) (lf 3350935) (lf 10603839542))) (node (node (node (lf 5033385995) (lf 94566321963052) (lf 5033385995) (lf 5033385995)) (node (lf 139650795946142) (lf 131949717749856) (lf 139650795946142) (lf 139650795946142)) (node (lf 7315693613) (lf 8191102050933888303130) (lf 7315693613) (lf 7315693613)) (lf 3473789)) (node (node (lf 117657945956486) (lf 1080959575597367342) (lf 117657945956486) (lf 117657945956486)) (node (lf 6107553867) (lf 5903633720499123699724) (lf 6107553867) (lf 6107553867)) (node (lf 8523800663) (lf 999890383050080294) (lf 8523800663) (lf 8523800663)) (lf 9060319286)) (node (node (lf 1319057) (lf 126450682921018) (lf 1319057) (lf 1319057)) (node (lf 53332287348809) (lf 1153012773601722382) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211535) (lf 1153035866567475262) (lf 3211535) (lf 3211535)) (lf 131950455947360)) (node (node (lf 97318524477583) (lf 136347764326476) (lf 97318524477583) (lf 97318524477583)) (node (lf 108203214782563297027211302) (lf 1044939574134423572) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3408207) (lf 136350046027834)))) (node (node (node (node (lf 286739) (lf 1080981568917209174) (lf 286739) (lf 286739)) (node (lf 11215841098488869093392) (lf 1117024657037197390) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 108807751456828358694338600) (lf 1153006177068728342) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3318163)) (node (node (lf 81605370723237347941498886) (lf 1080958476085837868) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11953940561512800755716) (lf 1144050653250683000) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 17114734831) (lf 8560036935707285307424) (lf 17114734831) (lf 17114734831)) (lf 10603642885)) (node (node (lf 50031738707979) (lf 1116988373421981742) (lf 50031738707979) (lf 50031738707979)) (node (lf 44535523156041) (lf 1153012773467504652) (lf 44535523156041) (lf 44535523156041)) (node (lf 1711436586065756268) (lf 1044931877552980016) (lf 1711436586065756268) (lf 1711436586065756268)) (lf 136347495383047)) (node (node (lf 3288670247) (lf 136347495694394) (lf 3288670247) (lf 3288670247)) (node (lf 12765696388194831515674) (lf 792716001010696212) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3244321) (lf 1144050653854679160))) (node (node (node (lf 1368199) (lf 1144039660281905252) (lf 1368199) (lf 1368199)) (node (lf 31339772698647) (lf 1080981566635507798) (lf 31339772698647) (lf 31339772698647)) (node (lf 8855486620552901755048) (lf 1153012774138593302) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3359083)) (node (node (lf 5436088337) (lf 9150666019036560490540) (lf 5436088337) (lf 5436088337)) (node (lf 8486466154191170060422) (lf 17180680248) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132507057856689) (lf 972865486348320800) (lf 132507057856689) (lf 132507057856689)) (lf 783720902222528556)) (node (node (lf 105014166282383) (lf 131948912164918) (lf 105014166282383) (lf 105014166282383)) (node (lf 131955422724240) (lf 1153049057351761932) (lf 131955422724240) (lf 131955422724240)) (node (lf 140754602934462) (lf 8560289146082511536176) (lf 140754602934462) (lf 140754602934462)) (lf 9060712524)) (node (node (lf 3959775243) (lf 131948912164940) (lf 3959775243) (lf 3959775243)) (node (lf 139652943757470) (lf 936836688792256532) (lf 139652943757470) (lf 139652943757470)) (lf 3473719) (lf 1144008873956327468))) (node (node (node (lf 1253521) (lf 94564040228908) (lf 1253521) (lf 1253521)) (node (lf 68723570860077) (lf 136347764326490) (lf 68723570860077) (lf 68723570860077)) (node (lf 1958125) (lf 1153029266813255702) (lf 1958125) (lf 1958125)) (lf 3506547)) (node (node (lf 5570256915) (lf 1116988373153038382) (lf 5570256915) (lf 5570256915)) (node (lf 14564270279) (lf 7674485122781442850828) (lf 14564270279) (lf 14564270279)) (node (lf 974947) (lf 8560289137286418513952) (lf 974947) (lf 974947)) (lf 963865986829303854)) (node (node (lf 8191210140627843104910) (lf 1144039658134208566) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 103367511432038939215151126) (lf 7674539167076483022862) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3383707) (lf 140750776483900) (lf 3383707) (lf 3383707)) (lf 1080981567373705302)) (node (node (lf 26941189349391) (lf 136347495694412) (lf 26941189349391) (lf 26941189349391)) (node (lf 13134604257418583777378) (lf 140749299908628) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3227973) (lf 126454441230390))) (node (node (node (lf 13624254603) (lf 94564443062316) (lf 13624254603) (lf 13624254603)) (node (lf 17248428193) (lf 139646433460320) (lf 17248428193) (lf 17248428193)) (node (lf 16175177957) (lf 7969786158045244817434) (lf 16175177957) (lf 16175177957)) (lf 3383707)) (node (node (lf 1677910037) (lf 963865983809404974) (lf 1677910037) (lf 1677910037)) (node (lf 59928820162573) (lf 8559964867118130970636) (lf 59928820162573) (lf 59928820162573)) (node (lf 7986667575) (lf 8560145025396877279270) (lf 7986667575) (lf 7986667575)) (lf 9060483126)) (node (node (lf 1876137) (lf 139646433067066) (lf 1876137) (lf 1876137)) (node (lf 66526963769369) (lf 7969786151448175050766) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178773) (lf 1153049061109858372) (lf 3178773) (lf 3178773)) (lf 139647037456480)) (node (node (lf 131403519221903) (lf 117654187327566) (lf 131403519221903) (lf 131403519221903)) (node (lf 131407143297191) (lf 936857579513495572) (lf 131407143297191) (lf 131407143297191)) (lf 3260753) (lf 117658348077132)))) (node (node (node (node (lf 1597579) (lf 136350046027866) (lf 1597579) (lf 1597579)) (node (lf 132503030849709) (lf 1144050653250650190) (lf 132503030849709) (lf 132503030849709)) (node (lf 136904835916005) (lf 7231844335302459260950) (lf 136904835916005) (lf 136904835916005)) (lf 3514795)) (node (node (lf 711647915559436422) (lf 1026915279752134700) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 125357748953282) (lf 114355853721620) (lf 125357748953282) (lf 125357748953282)) (node (lf 17114718383) (lf 7674638256163890004000) (lf 17114718383) (lf 17114718383)) (lf 10604306490)) (node (node (lf 10604470410) (lf 131948912001078) (lf 10604470410) (lf 10604470410)) (node (lf 62128917192783) (lf 8560081960708442816524) (lf 62128917192783) (lf 62128917192783)) (node (lf 2089087) (lf 7674701315354766327856) (lf 2089087) (lf 2089087)) (lf 139646432919559)) (node (node (lf 7046832169) (lf 1080989262411497530) (lf 7046832169) (lf 7046832169)) (node (lf 69825498701915) (lf 140747554865172) (lf 69825498701915) (lf 69825498701915)) (lf 3162407) (lf 783720903766032428))) (node (node (node (lf 335879) (lf 131951999549552) (lf 335879) (lf 335879)) (node (lf 11437512784544503480342) (lf 136347495694426) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 909421) (lf 8191147084731138834454) (lf 909421) (lf 909421)) (lf 3506539)) (node (node (lf 11879456911) (lf 1144008871808827436) (lf 11879456911) (lf 11879456911)) (node (lf 4899528773) (lf 108858295500860) (lf 4899528773) (lf 4899528773)) (node (lf 141303419314353) (lf 7305793446681575456800) (lf 141303419314353) (lf 141303419314353)) (lf 94567060324396)) (node (node (lf 105014032031895) (lf 125351037190198) (lf 105014032031895) (lf 105014032031895)) (node (lf 6107619411) (lf 855761998686879758) (lf 6107619411) (lf 6107619411)) (node (lf 17249067257) (lf 17180360760) (lf 17249067257) (lf 17249067257)) (lf 9060483150)) (node (node (lf 95669055742090) (lf 1026938369496236108) (lf 95669055742090) (lf 95669055742090)) (node (lf 53332690018337) (lf 140748226035732) (lf 53332690018337) (lf 53332690018337)) (lf 3277113) (lf 95668115456046))) (node (node (node (lf 1646745) (lf 1116987273641377836) (lf 1646745) (lf 1646745)) (node (lf 34638576148527) (lf 1080989262411497568) (lf 34638576148527) (lf 34638576148527)) (node (lf 130857723052202) (lf 8560226081394077073430) (lf 130857723052202) (lf 130857723052202)) (lf 3424633)) (node (node (lf 1237015) (lf 95663954690094) (lf 1237015) (lf 1237015)) (node (lf 15638012101) (lf 792710503452540940) (lf 15638012101) (lf 15638012101)) (node (lf 8389599349) (lf 7674638259462424887334) (lf 8389599349) (lf 8389599349)) (lf 1080959577141149742)) (node (node (lf 1297089471455625232) (lf 131949717749814) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 119311441649815) (lf 7231844330904412749838) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260681) (lf 999917870841004092) (lf 3260681) (lf 3260681)) (lf 9060483162)) (node (node (lf 25841409253391) (lf 1080989262411497548) (lf 25841409253391) (lf 25841409253391)) (node (lf 15906709733) (lf 122052099375124) (lf 15906709733) (lf 15906709733)) (lf 3211591) (lf 139648580960310))) (node (node (node (lf 11476885643) (lf 1116987273641558060) (lf 11476885643) (lf 11476885643)) (node (lf 140750240481440) (lf 1080989263216902244) (lf 140750240481440) (lf 140750240481440)) (node (lf 1957999) (lf 140747823579162) (lf 1957999) (lf 1957999)) (lf 3506559)) (node (node (lf 2214797333) (lf 1116988373153300526) (lf 2214797333) (lf 2214797333)) (node (lf 12249124496039062568972) (lf 693631312187310092) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13872496543863466164280) (lf 8191246172719034187814) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 136347495350279)) (node (node (lf 30239724199971) (lf 8322138170) (lf 30239724199971) (lf 30239724199971)) (node (lf 14564384969) (lf 140747018272782) (lf 14564384969) (lf 14564384969)) (node (lf 3293461) (lf 1153035867104346182) (lf 3293461) (lf 3293461)) (lf 1117018060974129252)) (node (node (lf 7010555477762724118670) (lf 125351037190222) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 127558852591782) (lf 140750776483860) (lf 127558852591782) (lf 127558852591782)) (lf 3211609) (lf 10604216396))))) (node (node (node (node (node (lf 155653) (lf 126454441230414) (lf 155653) (lf 155653)) (node (lf 1450033) (lf 131948912312398) (lf 1450033) (lf 1450033)) (node (lf 62129454243881) (lf 999917870841004052) (lf 62129454243881) (lf 62129454243881)) (lf 3359067)) (node (node (lf 9887797121270329483268) (lf 1080958476085739564) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 13356277955) (lf 9150666050922397696102) (lf 13356277955) (lf 13356277955)) (node (lf 8523735143) (lf 6494001599448057430048) (lf 8523735143) (lf 8523735143)) (lf 117656804573189)) (node (node (lf 5973155865) (lf 95665833902126) (lf 5973155865) (lf 5973155865)) (node (lf 52232238784527) (lf 7231844329804901122060) (lf 52232238784527) (lf 52232238784527)) (node (lf 17181909208) (lf 8191327237512327004198) (lf 17181909208) (lf 17181909208)) (lf 9060335674)) (node (node (lf 88859811120685952419553286) (lf 131948912263226) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 16711884953) (lf 8191291195521168441358) (lf 16711884953) (lf 16711884953)) (node (lf 3277079) (lf 8191327260602071187536) (lf 3277079) (lf 3277079)) (lf 126452159528965))) (node (node (node (lf 1105927) (lf 131951999451232) (lf 1105927) (lf 1105927)) (node (lf 11879686289) (lf 1144031961552732246) (lf 11879686289) (lf 11879686289)) (node (lf 136905372803301) (lf 1153009475603660822) (lf 136905372803301) (lf 136905372803301)) (lf 3359079)) (node (node (lf 2214731791) (lf 8486529189186280128556) (lf 2214731791) (lf 2214731791)) (node (lf 98530627489893313900199942) (lf 87967574491168) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13577312605488510992432) (lf 882793492458700832) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 126454441500774)) (node (node (lf 88521357615255) (lf 6443073590) (lf 88521357615255) (lf 88521357615255)) (node (lf 62128917192777) (lf 140746884087820) (lf 62128917192777) (lf 62128917192777)) (node (lf 115457101795695841518534718) (lf 7674737344151785357360) (lf 115457101795695841518534718) (lf 115457101795695841518534718)) (lf 9060483148)) (node (node (lf 1450153) (lf 1144040757645852730) (lf 1450153) (lf 1450153)) (node (lf 69825364451415) (lf 747685501624123412) (lf 69825364451415) (lf 69825364451415)) (lf 3408175) (lf 94568603926572))) (node (node (node (lf 335897) (lf 783720898263105580) (lf 335897) (lf 335897)) (node (lf 11511308765289750265880) (lf 125352647884890) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1007727) (lf 1044917583901818902) (lf 1007727) (lf 1007727)) (lf 3441009)) (node (node (lf 11879587985) (lf 1144009971319881774) (lf 11879587985) (lf 11879587985)) (node (lf 5973286981) (lf 17180680252) (lf 5973286981) (lf 5973286981)) (node (lf 8892402629997261095088) (lf 1153030366995988512) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 94567060701228)) (node (node (lf 105014031999119) (lf 131948912312374) (lf 105014031999119) (lf 105014031999119)) (node (lf 1769668) (lf 140747017977870) (lf 1769668) (lf 1769668)) (node (lf 3227907) (lf 999913472794427448) (lf 3227907) (lf 3227907)) (lf 136348502523982)) (node (node (lf 11879686315) (lf 6443188300) (lf 11879686315) (lf 11879686315)) (node (lf 1585320401457250336) (lf 140748628738068) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3522875) (lf 95668115832878))) (node (node (node (lf 1812045835) (lf 1026915279751823404) (lf 1812045835) (lf 1812045835)) (node (lf 17114325167) (lf 1117019159478976608) (lf 17114325167) (lf 17114325167)) (node (lf 7584194605) (lf 6493974574551758274586) (lf 7584194605) (lf 7584194605)) (lf 3391869)) (node (node (lf 118208171548823) (lf 963865983540903982) (lf 118208171548823) (lf 118208171548823)) (node (lf 5302231115) (lf 1044912086343385100) (lf 5302231115) (lf 5302231115)) (node (lf 8121147479) (lf 936839987327336486) (lf 8121147479) (lf 8121147479)) (lf 1144009971924451374)) (node (node (lf 1319071) (lf 6040420410) (lf 1319071) (lf 1319071)) (node (lf 999917878962077846) (lf 1153009475066789902) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3260685) (lf 1153030369009254462) (lf 3260685) (lf 3260685)) (lf 9060712538)) (node (node (lf 97318524510375) (lf 1117024657037197388) (lf 97318524510375) (lf 97318524510375)) (node (lf 57731273252903) (lf 891817184522125332) (lf 57731273252903) (lf 57731273252903)) (lf 3457357) (lf 125354929586234)))) (node (node (node (node (lf 155659) (lf 139648580960334) (lf 155659) (lf 155659)) (node (lf 62125695688745) (lf 1080989262411497550) (lf 62125695688745) (lf 62125695688745)) (node (lf 62129454227497) (lf 140753058463764) (lf 62129454227497) (lf 62129454227497)) (lf 3490139)) (node (node (lf 43433863553039) (lf 963864886579478572) (lf 43433863553039) (lf 43433863553039)) (node (lf 1613893) (lf 1117024657305698416) (lf 1613893) (lf 1613893)) (node (lf 8523735087) (lf 7674593220167616217120) (lf 8523735087) (lf 8523735087)) (lf 9060712453)) (node (node (lf 118757994471574) (lf 1035923580129165358) (lf 118757994471574) (lf 118757994471574)) (node (lf 100948774286038799349235726) (lf 6494001588452941152268) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1040507) (lf 936845484885475376) (lf 1040507) (lf 1040507)) (lf 126450682773509)) (node (node (lf 1035923583082487942) (lf 125351037239354) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12765696389844703002698) (lf 1153043559927758862) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3277083) (lf 1153049061915164752) (lf 3277083) (lf 3277083)) (lf 1144046255808168048))) (node (node (node (lf 581639) (lf 1080989265498603620) (lf 581639) (lf 581639)) (node (lf 8855234388183685070992) (lf 1144031961552781398) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 136905372803241) (lf 7969741119849947774998) (lf 136905372803241) (lf 136905372803241)) (lf 3178857)) (node (node (lf 3288473613) (lf 9371972904725949218860) (lf 3288473613) (lf 3288473613)) (node (lf 127008023044291) (lf 891803993939427366) (lf 127008023044291) (lf 127008023044291)) (node (lf 141303419363537) (lf 1044923081459957792) (lf 141303419363537) (lf 141303419363537)) (lf 10604216325)) (node (node (lf 88521357582479) (lf 8322121782) (lf 88521357582479) (lf 88521357582479)) (node (lf 101553901350691461164236816) (lf 1153030365653811212) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 140203773386943) (lf 1153035865627951152) (lf 140203773386943) (lf 140203773386943)) (lf 131950455947340)) (node (node (lf 3959791659) (lf 139646433460282) (lf 3959791659) (lf 3959791659)) (node (lf 140202699579551) (lf 855771894291628052) (lf 140202699579551) (lf 140202699579551)) (lf 3260721) (lf 1080958479173025836))) (node (node (node (lf 1253511) (lf 94563100704812) (lf 1253511) (lf 1253511)) (node (lf 11585104751533025091626) (lf 1117024657037197402) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 811051) (lf 8560145016600784257046) (lf 811051) (lf 811051)) (lf 3359091)) (node (node (lf 1543675923) (lf 95663954542638) (lf 1543675923) (lf 1543675923)) (node (lf 7047159881) (lf 5903597691702104670220) (lf 7047159881) (lf 7047159881)) (node (lf 974965) (lf 1153035864554209312) (lf 974965) (lf 974965)) (lf 95661404307463)) (node (node (lf 7010483411371519295630) (lf 1080989262411497526) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 48934106488855) (lf 8191029986742780477454) (lf 48934106488855) (lf 48934106488855)) (node (lf 3416479) (lf 140753058463800) (lf 3416479) (lf 3416479)) (lf 117656804606038)) (node (node (lf 15906218125) (lf 139646433181772) (lf 15906218125) (lf 15906218125)) (node (lf 811043) (lf 972874282441244692) (lf 811043) (lf 811043)) (lf 3547567) (lf 10603937846))) (node (node (node (lf 9597722763) (lf 94563235102764) (lf 9597722763) (lf 9597722763)) (node (lf 12819243169) (lf 1144046255204073568) (lf 12819243169) (lf 12819243169)) (node (lf 8389501005) (lf 1153012774407028762) (lf 8389501005) (lf 8389501005)) (lf 3506557)) (node (node (lf 963857191877664902) (lf 1116988373153202222) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 13624688778) (lf 6493929530858903093260) (lf 13624688778) (lf 13624688778)) (node (lf 8523800631) (lf 140748628918310) (lf 8523800631) (lf 8523800631)) (lf 9060335670)) (node (node (lf 1306097770826088483) (lf 131948912148538) (lf 1306097770826088483) (lf 1306097770826088483)) (node (lf 66526963769431) (lf 792711603501269006) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244303) (lf 1153040264614051902) (lf 3244303) (lf 3244303)) (lf 136347495694343)) (node (node (lf 131403519221927) (lf 1144050653250650188) (lf 131403519221927) (lf 131403519221927)) (node (lf 131407277777095) (lf 140750239547412) (lf 131407277777095) (lf 131407277777095)) (lf 3457359) (lf 10604216378)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144031963700510806) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11216124826914795094032) (lf 131949717749838) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 108807751488355205487591464) (lf 6125039690877872898070) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3375457)) (node (node (lf 9961593105863934074886) (lf 1116987273641672748) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 13490495683) (lf 76972458213388) (lf 13490495683) (lf 13490495683)) (node (lf 16175194287) (lf 1153012774809681952) (lf 16175194287) (lf 16175194287)) (lf 10604306486)) (node (node (lf 1270046982567772170) (lf 1144009971320455214) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 53331750412365) (lf 792710503989641228) (lf 53331750412365) (lf 53331750412365)) (node (lf 14020088513050675347516) (lf 140749299974192) (lf 14020088513050675347516) (lf 14020088513050675347516)) (lf 8321974277)) (node (node (lf 3825541159) (lf 8322285626) (lf 3825541159) (lf 3825541159)) (node (lf 1826911) (lf 82467130359828) (lf 1826911) (lf 1826911)) (lf 3277089) (lf 139646433460229))) (node (node (node (lf 1630343) (lf 1080990365010231398) (lf 1630343) (lf 1630343)) (node (lf 34638307581975) (lf 9372026971011221946454) (lf 34638307581975) (lf 34638307581975)) (node (lf 9150634525732254580904) (lf 792716001547780118) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3391851)) (node (node (lf 5436219409) (lf 1080958476891324460) (lf 5436219409) (lf 5436219409)) (node (lf 1035945575462789254) (lf 17180876856) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 141303419347153) (lf 999887084515196960) (lf 141303419347153) (lf 141303419347153)) (lf 94563100622853)) (node (node (lf 122606352326799) (lf 8322138166) (lf 122606352326799) (lf 122606352326799)) (node (lf 16107839632) (lf 720654007852498958) (lf 16107839632) (lf 16107839632)) (node (lf 1153061708313116862) (lf 1153043562209460272) (lf 1153061708313116862) (lf 1153061708313116862)) (lf 139647037456460)) (node (node (lf 11745468587) (lf 136347495546956) (lf 11745468587) (lf 11745468587)) (node (lf 17047478430) (lf 972865486348091412) (lf 17047478430) (lf 17047478430)) (lf 3522871) (lf 95668115259438))) (node (node (node (lf 1384593) (lf 94564442882092) (lf 1384593) (lf 1384593)) (node (lf 173726931304492) (lf 1144050653250650202) (lf 173726931304492) (lf 173726931304492)) (node (lf 1941707) (lf 8191246163922941165590) (lf 1941707) (lf 1941707)) (lf 3252619)) (node (node (lf 1243006692703223812) (lf 95665833590830) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 15638012103) (lf 1152999579327774732) (lf 15638012103) (lf 15638012103)) (node (lf 974931) (lf 1153043561135718432) (lf 974931) (lf 974931)) (lf 95666572050478)) (node (node (lf 8191210140627843072142) (lf 1080990361923141686) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 103367511405016791359471638) (lf 6125039686479826386958) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3178761) (lf 972891874627551292) (lf 3178761) (lf 3178761)) (lf 1117010364392734806)) (node (node (lf 34637904994343) (lf 8322285644) (lf 34637904994343) (lf 34637904994343)) (node (lf 13134568226422340206660) (lf 108856349229076) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3260741) (lf 131951999451190))) (node (node (node (lf 10403045515) (lf 1026915279751970860) (lf 10403045515) (lf 10403045515)) (node (lf 12752126112) (lf 8855473108646722584676) (lf 12752126112) (lf 12752126112)) (node (lf 16175177901) (lf 8560081968405024210970) (lf 16175177901) (lf 16175177901)) (lf 3408255)) (node (node (lf 2214797335) (lf 963865986091106350) (lf 2214797335) (lf 2214797335)) (node (lf 12249124497688531386436) (lf 1153003977374351372) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2039929) (lf 1153025969352065062) (lf 2039929) (lf 2039929)) (lf 125353386082358)) (node (node (lf 1876141) (lf 6443089978) (lf 1876141) (lf 1876141)) (node (lf 12691792317210438467608) (lf 8560081961807954444302) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3195157) (lf 7969930297422576746566) (lf 3195157) (lf 3195157)) (lf 1035953265466703877)) (node (node (lf 96218744414351) (lf 1080981565829988430) (lf 96218744414351) (lf 96218744414351)) (node (lf 130857454854342) (lf 972886377069330452) (lf 130857454854342) (lf 130857454854342)) (lf 3342675) (lf 10603987020)))) (node (node (node (node (lf 13020250246) (lf 10604216410) (lf 13020250246) (lf 13020250246)) (node (lf 11879702697) (lf 139646433460302) (lf 11879702697) (lf 11879702697)) (node (lf 128108608659657) (lf 7674566193072293806102) (lf 128108608659657) (lf 128108608659657)) (lf 3391845)) (node (node (lf 783705509597364358) (lf 1080958476085887020) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1630279) (lf 82470016352278) (lf 1630279) (lf 1630279)) (node (lf 1974385) (lf 7969786161343779700768) (lf 1974385) (lf 1974385)) (lf 10604306508)) (node (node (lf 1319067) (lf 8321974326) (lf 1319067) (lf 1319067)) (node (lf 53331750412305) (lf 1153018271025725452) (lf 53331750412305) (lf 53331750412305)) (node (lf 14093884496544902529118) (lf 8560145030894435418160) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 139647037456442)) (node (node (lf 7046897705) (lf 125352647884858) (lf 7046897705) (lf 7046897705)) (node (lf 53332690001999) (lf 792718200033984532) (lf 53332690001999) (lf 53332690001999)) (lf 3227943) (lf 94568603631660))) (node (node (node (lf 598023) (lf 1144046257351671920) (lf 598023) (lf 598023)) (node (lf 66524279136297) (lf 8322285658) (lf 66524279136297) (lf 66524279136297)) (node (lf 893027) (lf 8560081966206000955414) (lf 893027) (lf 893027)) (lf 3539307)) (node (node (lf 14026940559) (lf 95662746550318) (lf 14026940559) (lf 14026940559)) (node (lf 5436416071) (lf 114355853721660) (lf 5436416071) (lf 5436416071)) (node (lf 132506789224625) (lf 7674728328156437577760) (lf 132506789224625) (lf 132506789224625)) (lf 1035922479140667397)) (node (node (lf 122606218076311) (lf 131948912263222) (lf 122606218076311) (lf 122606218076311)) (node (lf 6107586627) (lf 882783596853755918) (lf 6107586627) (lf 6107586627)) (node (lf 17249067249) (lf 1044939574134423608) (lf 17249067249) (lf 17249067249)) (lf 125353386082382)) (node (node (lf 1417261) (lf 1080981565829988428) (lf 1417261) (lf 1417261)) (node (lf 53332689952801) (lf 91263223513108) (lf 53332689952801) (lf 53332689952801)) (lf 3309881) (lf 95668115603502))) (node (node (node (lf 1646761) (lf 94566321930284) (lf 1646761) (lf 1646761)) (node (lf 69823216705591) (lf 1117018059967332448) (lf 69823216705591) (lf 69823216705591)) (node (lf 1941613) (lf 1153035863883120662) (lf 1941613) (lf 1941613)) (lf 3449251)) (node (node (lf 10256632912558071889926) (lf 1026916379263598638) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 14564335817) (lf 76969572204556) (lf 14564335817) (lf 14564335817)) (node (lf 8121131109) (lf 7969786164642314584102) (lf 8121131109) (lf 8121131109)) (lf 1116988374160179246)) (node (node (lf 158336117121048) (lf 136347764326454) (lf 158336117121048) (lf 158336117121048)) (node (lf 122609976533143) (lf 7674566188674247294990) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293449) (lf 140751984590908) (lf 3293449) (lf 3293449)) (lf 125353386082394)) (node (node (lf 34637770743823) (lf 1117018059967332428) (lf 34637770743823) (lf 34637770743823)) (node (lf 15638241477) (lf 127550328602644) (lf 15638241477) (lf 15638241477)) (lf 3260743) (lf 10603823162))) (node (node (node (lf 13624369291) (lf 94566322110508) (lf 13624369291) (lf 13624369291)) (node (lf 140750240481440) (lf 9372026978707803340900) (lf 140750240481440) (lf 140750240481440)) (node (lf 7584211047) (lf 140747823611930) (lf 7584211047) (lf 7584211047)) (lf 3539327)) (node (node (lf 3825410069) (lf 95665833852974) (lf 3825410069) (lf 3825410069)) (node (lf 12249124497688531337228) (lf 1153006176397639692) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 13872496543863466033208) (lf 1153030367398641702) (lf 13872496543863466033208) (lf 13872496543863466033208)) (lf 9060712502)) (node (node (lf 56628540137507) (lf 139646433083450) (lf 56628540137507) (lf 56628540137507)) (node (lf 16711885015) (lf 140747018305550) (lf 16711885015) (lf 16711885015)) (node (lf 3326229) (lf 8191327255104513048646) (lf 3326229) (lf 3326229)) (lf 125352647884805)) (node (node (lf 8781505959783715651750) (lf 131948912263246) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130857387475110) (lf 972891874627551252) (lf 130857387475110) (lf 130857387475110)) (lf 3227993) (lf 139648580960332))))) (node (node (node (node (node (lf 90119) (lf 131951999451214) (lf 90119) (lf 90119)) (node (lf 26941189365801) (lf 136347495694414) (lf 26941189365801) (lf 26941189365801)) (node (lf 66527500755017) (lf 1044953867785797652) (lf 66527500755017) (lf 66527500755017)) (lf 3391835)) (node (node (lf 11610988683) (lf 1144008871808450604) (lf 11610988683) (lf 11610988683)) (node (lf 13624713411) (lf 1080990362728530022) (lf 13624713411) (lf 13624713411)) (node (lf 7449927759) (lf 747685502832132128) (lf 7449927759) (lf 7449927759)) (lf 125353386082309)) (node (node (lf 10805780631) (lf 1144009971320225838) (lf 10805780631) (lf 10805780631)) (node (lf 43435743043599) (lf 7674566187574735667212) (lf 43435743043599) (lf 43435743043599)) (node (lf 16712007896) (lf 8560289140584953397286) (lf 16712007896) (lf 16712007896)) (lf 117656804573242)) (node (node (lf 95668787273862) (lf 136347495645242) (lf 95668787273862) (lf 95668787273862)) (node (lf 1117012018962432152) (lf 1153035863346249742) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3293463) (lf 8560262142076933308496) (lf 3293463) (lf 3293463)) (lf 126452897906790))) (node (node (node (lf 122887) (lf 136350046027872) (lf 122887) (lf 122887)) (node (lf 16174686381) (lf 1080981565830070358) (lf 16174686381) (lf 16174686381)) (node (lf 132506789388489) (lf 6494001593950499291158) (lf 132506789388489) (lf 132506789388489)) (lf 3408231)) (node (node (lf 3288473615) (lf 8855464070661142249516) (lf 3288473615) (lf 3288473615)) (node (lf 98531217785703672605851654) (lf 855771896774901792) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13577312605488510795824) (lf 936836688792453152) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 131951999451143)) (node (node (lf 88521357615247) (lf 125351037075510) (lf 88521357615247) (lf 88521357615247)) (node (lf 62128917192721) (lf 7674701295563557027852) (lf 62128917192721) (lf 62128917192721)) (node (lf 141304358887647) (lf 1153030368069730352) (lf 141304358887647) (lf 141304358887647)) (lf 125351037075461)) (node (node (lf 1908905) (lf 1117024657037197370) (lf 1908905) (lf 1908905)) (node (lf 69825364451407) (lf 792721498568917012) (lf 69825364451407) (lf 69825364451407)) (lf 3440943) (lf 94568603975724))) (node (node (node (lf 598057) (lf 8412499018511429255212) (lf 598057) (lf 598057)) (node (lf 1405189058262794264) (lf 1144039658134208602) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 909387) (lf 140747555143702) (lf 909387) (lf 909387)) (lf 3457393)) (node (node (lf 14027071633) (lf 95662612365358) (lf 14027071633) (lf 14027071633)) (node (lf 7047028805) (lf 999913473130086480) (lf 7047028805) (lf 7047028805)) (node (lf 9445818464107209818288) (lf 7969930276531855818784) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 1144008872412823596)) (node (node (lf 122606218043535) (lf 136347495694390) (lf 122606218043535) (lf 122606218043535)) (node (lf 1761367) (lf 5903633721598635327502) (lf 1761367) (lf 1761367)) (node (lf 3260675) (lf 140751447654456) (lf 3260675) (lf 3260675)) (lf 8322138117)) (node (node (lf 11611234445) (lf 125351037190220) (lf 11611234445) (lf 11611234445)) (node (lf 827491) (lf 96760781733908) (lf 827491) (lf 827491)) (lf 3244349) (lf 1144009973467955246))) (node (node (node (lf 1812062219) (lf 1035922479140782124) (lf 1812062219) (lf 1812062219)) (node (lf 17114325151) (lf 126452159529056) (lf 17114325151) (lf 17114325151)) (node (lf 8389501029) (lf 1153009475872096282) (lf 8389501029) (lf 8389501029)) (lf 3416479)) (node (node (lf 86871620378758) (lf 95663552053294) (lf 86871620378758) (lf 86871620378758)) (node (lf 5167996995) (lf 140746883760140) (lf 5167996995) (lf 5167996995)) (node (lf 8121147447) (lf 1044926379994841126) (lf 8121147447) (lf 8121147447)) (lf 3892756487)) (node (node (lf 10805829785) (lf 6443073594) (lf 10805829785) (lf 10805829785)) (node (lf 122060220711062) (lf 7305658328797149446158) (lf 122060220711062) (lf 122060220711062)) (node (lf 3326221) (lf 8191291221909447508030) (lf 3326221) (lf 3326221)) (lf 139647037456474)) (node (node (lf 97318524510351) (lf 131949717749836) (lf 97318524510351) (lf 97318524510351)) (node (lf 108203214782563847118798918) (lf 936853181466918932) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3490125) (lf 126454441230394)))) (node (node (node (node (lf 286731) (lf 117658348109910) (lf 286731) (lf 286731)) (node (lf 62125695688721) (lf 125352647884878) (lf 62125695688721) (lf 62125695688721)) (node (lf 66528037642313) (lf 6493947550754970746902) (lf 66528037642313) (lf 66528037642313)) (lf 3539291)) (node (node (lf 9961448974183116652550) (lf 94564443177004) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11953832472922519257092) (lf 9372063014101892137072) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7449731119) (lf 7969741125347505913888) (lf 7449731119) (lf 7449731119)) (lf 94568604295212)) (node (node (lf 1269787) (lf 9150666020136072118318) (lf 1269787) (lf 1269787)) (node (lf 100949364644900102929465358) (lf 8191102043237306908684) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1007707) (lf 972874282441310256) (lf 1007707) (lf 1007707)) (lf 126450682773511)) (node (node (lf 126455515504774) (lf 126450683084858) (lf 126455515504774) (lf 126455515504774)) (node (lf 12765696389844703002650) (lf 1153049057485979662) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3178785) (lf 1153043564893814872) (lf 3178785) (lf 3178785)) (lf 136348502556792))) (node (node (node (lf 1171591) (lf 1117018062517633124) (lf 1171591) (lf 1171591)) (node (lf 34638441930791) (lf 8855464093750886432854) (lf 34638441930791) (lf 34638441930791)) (node (lf 9150666052579048063176) (lf 8191102048734865047574) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3228009)) (node (node (lf 5435957261) (lf 8855473077860397006892) (lf 5435957261) (lf 5435957261)) (node (lf 963880284776317062) (lf 96763667513392) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 141303419363505) (lf 140748226232352) (lf 141303419363505) (lf 141303419363505)) (lf 10604306556)) (node (node (lf 105014166282391) (lf 6443089974) (lf 105014166282391) (lf 105014166282391)) (node (lf 16107839688) (lf 8560226075896518934540) (lf 16107839688) (lf 16107839688)) (node (lf 140754603065566) (lf 8560262124484747264048) (lf 140754603065566) (lf 140754603065566)) (lf 136348502523980)) (node (node (lf 3154468899) (lf 6040436812) (lf 3154468899) (lf 3154468899)) (node (lf 17047478486) (lf 882793492458504212) (lf 17047478486) (lf 17047478486)) (lf 3309873) (lf 1116987276192055340))) (node (node (node (lf 1384583) (lf 94563234922540) (lf 1384583) (lf 1384583)) (node (lf 11585104750433446215706) (lf 131949717749850) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 614443) (lf 1153025968278323222) (lf 614443) (lf 614443)) (lf 3391859)) (node (node (lf 1812111379) (lf 1035923578652409902) (lf 1812111379) (lf 1812111379)) (node (lf 13490512069) (lf 6493893502061884063756) (lf 13490512069) (lf 13490512069)) (node (lf 958563) (lf 8560262115688654241824) (lf 958563) (lf 958563)) (lf 95666571788334)) (node (node (lf 8191075032088930599054) (lf 1117018059967332406) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 52232641372183) (lf 8559964868217642598414) (lf 52232641372183) (lf 52232641372183)) (node (lf 3482023) (lf 140750239547452) (lf 3482023) (lf 3482023)) (lf 117656804655190)) (node (node (lf 1062946280693907596) (lf 125351037239372) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1876069) (lf 999895880608120852) (lf 1876069) (lf 1876069)) (lf 3178821) (lf 10603986998))) (node (node (node (lf 10403029131) (lf 963864884029259820) (lf 10403029131) (lf 10403029131)) (node (lf 17248542897) (lf 136347764326496) (lf 17248542897) (lf 17248542897)) (node (lf 8389500973) (lf 792718200571035674) (lf 8389500973) (lf 8389500973)) (lf 3539325)) (node (node (lf 117658348609670) (lf 95665833754670) (lf 117658348609670) (lf 117658348609670)) (node (lf 44535388921869) (lf 7674521151578461880332) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986798679) (lf 7674701309857208188966) (lf 7986798679) (lf 7986798679)) (lf 117656804573238)) (node (node (lf 1417385) (lf 136347495530554) (lf 1417385) (lf 1417385)) (node (lf 53332287348761) (lf 7010555459613533536270) (lf 53332287348761) (lf 53332287348761)) (node (lf 3260687) (lf 1153049060707205182) (lf 3260687) (lf 3260687)) (lf 8322285573)) (node (node (lf 105015240155279) (lf 139646433460300) (lf 105015240155279) (lf 105015240155279)) (node (lf 131407277777063) (lf 999906875724562452) (lf 131407277777063) (lf 131407277777063)) (lf 3490127) (lf 139648580960314)))) (node (node (node (node (lf 1138823) (lf 10603987034) (lf 1138823) (lf 1138823)) (node (lf 11216124826914660876304) (lf 1144046255204073550) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 108807751488355205353373736) (lf 6493974572352735019030) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3408225)) (node (node (lf 96217938927759) (lf 94566322225196) (lf 96217938927759) (lf 96217938927759)) (node (lf 15369543875) (lf 78071969841166) (lf 15369543875) (lf 15369543875)) (node (lf 17114718439) (lf 792721499105919008) (lf 17114718439) (lf 17114718439)) (lf 10603675653)) (node (node (lf 1270064574753816586) (lf 6442926134) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 62127843434573) (lf 7010555458514021908492) (lf 62127843434573) (lf 62127843434573)) (node (lf 1711436586065756220) (lf 1044931877553012784) (lf 1711436586065756220) (lf 1711436586065756220)) (lf 8321974279)) (node (node (lf 7046766631) (lf 139646433230906) (lf 7046766631) (lf 7046766631)) (node (lf 53332690034775) (lf 936831191234035732) (lf 53332690034775) (lf 53332690034775)) (lf 3391779) (lf 139646433460231))) (node (node (node (lf 139271) (lf 126454441410662) (lf 139271) (lf 139271)) (node (lf 11437512784544570728486) (lf 1144031961553010774) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 9150666052579047833768) (lf 7674638250666331865110) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3441003)) (node (node (lf 9731956877) (lf 9372026947921477763116) (lf 9731956877) (lf 9731956877)) (node (lf 1035945575395639430) (lf 104460248924220) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 141303419347121) (lf 140748226265120) (lf 141303419347121) (lf 141303419347121)) (lf 94563100622855)) (node (node (lf 122608365609119) (lf 1026938369496236086) (lf 122608365609119) (lf 122608365609119)) (node (lf 131955422724240) (lf 792711602964168718) (lf 131955422724240) (lf 131955422724240)) (node (lf 140203706269886) (lf 1153049059767681072) (lf 140203706269886) (lf 140203706269886)) (lf 117656804573262)) (node (node (lf 11611234443) (lf 8322138188) (lf 11611234443) (lf 11611234443)) (node (lf 139652943757470) (lf 999887084514967572) (lf 139652943757470) (lf 139652943757470)) (lf 3178809) (lf 95668115292206))) (node (node (node (lf 1646737) (lf 1026915279751790636) (lf 1646737) (lf 1646737)) (node (lf 173731159187500) (lf 139646433460314) (lf 173731159187500) (lf 173731159187500)) (node (lf 1941675) (lf 1153030366324899862) (lf 1941675) (lf 1941675)) (lf 3375481)) (node (node (lf 151734014066692) (lf 95662746730542) (lf 151734014066692) (lf 151734014066692)) (node (lf 14027399365) (lf 675616911396077580) (lf 14027399365) (lf 14027399365)) (node (lf 811091) (lf 1153049058693939232) (lf 811091) (lf 811091)) (lf 95666572099630)) (node (node (lf 1318945) (lf 1144040757645852726) (lf 1318945) (lf 1318945)) (node (lf 122610110881991) (lf 6493974567954688507918) (lf 122610110881991) (lf 122610110881991)) (node (lf 3211529) (lf 999913472794427452) (lf 3211529) (lf 3211529)) (lf 117656804884566)) (node (node (lf 26941189316623) (lf 139646433230924) (lf 26941189316623) (lf 26941189316623)) (node (lf 13134604255219359170628) (lf 114354578456596) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3342661) (lf 136350046027830))) (node (node (node (lf 11476787339) (lf 1035922479140929580) (lf 11476787339) (lf 11476787339)) (node (lf 17181425840) (lf 9150621013826612281444) (lf 17181425840) (lf 17181425840)) (node (lf 15906676909) (lf 1153018271965249562) (lf 15906676909) (lf 15906676909)) (lf 3441023)) (node (node (lf 3825410071) (lf 95663954804782) (lf 3825410071) (lf 3825410071)) (node (lf 12248998395249496195084) (lf 6125012663782550487052) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 66527500640313) (lf 8191237165519779430438) (lf 66527500640313) (lf 66527500640313)) (lf 126452897726518)) (node (node (lf 15302230184) (lf 126450682937402) (lf 15302230184) (lf 15302230184)) (node (lf 12691900403601495359512) (lf 1153018271159943182) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3227925) (lf 8191291226307494019142) (lf 3227925) (lf 3227925)) (lf 1035953267681312868)) (node (node (lf 105015105872015) (lf 1144031961552699470) (lf 105015105872015) (lf 105015105872015)) (node (lf 130857454854310) (lf 999907975236206612) (lf 130857454854310) (lf 130857454854310)) (lf 3424599) (lf 125354929586252)))) (node (node (node (node (lf 106501) (lf 139648580960346) (lf 106501) (lf 106501)) (node (lf 11879702673) (lf 117654187360342) (lf 11879702673) (lf 11879702673)) (node (lf 136905372803303) (lf 7969714098252183502870) (lf 136905372803303) (lf 136905372803303)) (lf 3424613)) (node (node (lf 783713206245908614) (lf 1116987273641721900) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 56630151028807) (lf 84669039607834) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129722695729) (lf 8191147090228696973344) (lf 62129722695729) (lf 62129722695729)) (lf 10604306510)) (node (node (lf 1269901) (lf 139646432919606) (lf 1269901) (lf 1269901)) (node (lf 53331750395977) (lf 936825693676175372) (lf 53331750395977) (lf 53331750395977)) (node (lf 14093884496544902529086) (lf 1153025970023153712) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 9060335692)) (node (node (lf 1384615) (lf 1080990361923141690) (lf 1384615) (lf 1384615)) (node (lf 69825498701911) (lf 936833390257324052) (lf 69825498701911) (lf 69825498701911)) (lf 3260711) (lf 94568603664428))) (node (node (node (lf 204817) (lf 136350046060664) (lf 204817) (lf 204817)) (node (lf 66524279136281) (lf 139646433230938) (lf 66524279136281) (lf 66524279136281)) (node (lf 893003) (lf 1153018271696814102) (lf 893003) (lf 893003)) (lf 3285391)) (node (node (lf 10805715085) (lf 95663954509870) (lf 10805715085) (lf 10805715085)) (node (lf 5973286983) (lf 118753900298300) (lf 5973286983) (lf 5973286983)) (node (lf 141303419117745) (lf 8560172043696106668064) (lf 141303419117745) (lf 141303419117745)) (lf 1080958476085460997)) (node (node (lf 105014032031887) (lf 8322236470) (lf 105014032031887) (lf 105014032031887)) (node (lf 6107586579) (lf 936826793187508238) (lf 6107586579) (lf 6107586579)) (node (lf 17249018097) (lf 140750239547448) (lf 17249018097) (lf 17249018097)) (lf 126452897726542)) (node (node (lf 33538393350157) (lf 1117010363385823308) (lf 33538393350157) (lf 33538393350157)) (node (lf 53332287299617) (lf 855775192826560532) (lf 53332287299617) (lf 53332287299617)) (lf 3359035) (lf 1035923582410866734))) (node (node (node (lf 900812294652559494) (lf 1144008871808253996) (lf 900812294652559494) (lf 900812294652559494)) (node (lf 69823216705583) (lf 125352647884896) (lf 69823216705583) (lf 69823216705583)) (node (lf 7584194661) (lf 8560289131788860375062) (lf 7584194661) (lf 7584194661)) (lf 3187075)) (node (node (lf 10256777027746147745798) (lf 1080959575597350958) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 15638077641) (lf 882782497342128140) (lf 15638077641) (lf 15638077641)) (node (lf 8389566565) (lf 8191147093527231856678) (lf 8389566565) (lf 8389566565)) (lf 95665833492485)) (node (node (lf 158336117121040) (lf 139646433460278) (lf 158336117121040) (lf 158336117121040)) (node (lf 122060287959238) (lf 7969714093854136991758) (lf 122060287959238) (lf 122060287959238)) (node (lf 3326217) (lf 140752387293244) (lf 3326217) (lf 3326217)) (lf 131950455947354)) (node (node (lf 34637770711055) (lf 125352647884876) (lf 34637770711055) (lf 34637770711055)) (node (lf 15906676933) (lf 17180327956) (lf 15906676933) (lf 15906676933)) (lf 3342663) (lf 10603839546))) (node (node (node (lf 1155085) (lf 1144008871808434220) (lf 1155085) (lf 1155085)) (node (lf 17181311136) (lf 1117018060235931748) (lf 17181311136) (lf 17181311136)) (node (lf 8523751535) (lf 8191291202118238208026) (lf 8523751535) (lf 8523751535)) (lf 94567060045829)) (node (node (lf 5972893717) (lf 1144009971320176686) (lf 5972893717) (lf 5972893717)) (node (lf 44535523139599) (lf 6125039685380314759180) (lf 44535523139599) (lf 44535523139599)) (node (lf 141303956185305) (lf 8191291208715307974694) (lf 141303956185305) (lf 141303956185305)) (lf 139646432886791)) (node (node (lf 56628540203047) (lf 1035945568885194810) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564384921) (lf 7674701296663068655630) (lf 14564384921) (lf 14564384921)) (node (lf 3162391) (lf 8560262136579375169606) (lf 3162391) (lf 3162391)) (lf 1080990363466727526)) (node (node (lf 8781505959783715651726) (lf 136347495645262) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1908841) (lf 999913472794427412) (lf 1908841) (lf 1908841)) (lf 3277145) (lf 10603937870))))) (node (node (node (node (node (lf 155655) (lf 136350046027854) (lf 155655) (lf 155655)) (node (lf 26941189365777) (lf 8322285646) (lf 26941189365777) (lf 26941189365777)) (node (lf 66528037642341) (lf 140751984590868) (lf 66528037642341) (lf 66528037642341)) (lf 3440987)) (node (node (lf 11611021453) (lf 8412679162496524402732) (lf 11611021453) (lf 11611021453)) (node (lf 13624729795) (lf 9372026979807314968678) (lf 13624729795) (lf 13624729795)) (node (lf 7449927727) (lf 7231871362397781671968) (lf 7449927727) (lf 7449927727)) (lf 131950455947269)) (node (node (lf 14563877015) (lf 1026916380874407982) (lf 14563877015) (lf 14563877015)) (node (lf 52232104501263) (lf 8560009903114404757516) (lf 52232104501263) (lf 52232104501263)) (node (lf 140754200363224) (lf 1153043561538371622) (lf 140754200363224) (lf 140754200363224)) (lf 9060433978)) (node (node (lf 1035923583082487942) (lf 8322236474) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 52232909905947) (lf 8191327224318187470862) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162395) (lf 1153040265822011472) (lf 3162395) (lf 3162395)) (lf 1144040758250029158))) (node (node (node (lf 188423) (lf 10604216416) (lf 188423) (lf 188423)) (node (lf 16174686377) (lf 1117010363385905238) (lf 16174686377) (lf 16174686377)) (node (lf 132506789388457) (lf 7231871356900223533078) (lf 132506789388457) (lf 132506789388457)) (lf 3424615)) (node (node (lf 5435957263) (lf 9150611975841031946284) (lf 5435957263) (lf 5435957263)) (node (lf 98531217821732469624815622) (lf 140748226584608) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 141303419363561) (lf 972865486348288032) (lf 141303419363561) (lf 141303419363561)) (lf 131951999639664)) (node (node (lf 105014166282395) (lf 131948912148534) (lf 105014166282395) (lf 105014166282395)) (node (lf 101553901283135817486237712) (lf 1153025967607234572) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 141304358887615) (lf 8191291214212866113584) (lf 141304358887615) (lf 141304358887615)) (lf 125351037075463)) (node (node (lf 15637815465) (lf 131949717749818) (lf 15637815465) (lf 15637815465)) (node (lf 69825364418639) (lf 87964688580628) (lf 69825364418639) (lf 69825364418639)) (lf 3457327) (lf 1026915283644481580))) (node (node (node (lf 79791760605869320014184452) (lf 8855220876281263800364) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34638710399003) (lf 1080990361923141722) (lf 34638710399003) (lf 34638710399003)) (node (lf 909355) (lf 140747555176470) (lf 909355) (lf 909355)) (lf 3482023)) (node (node (lf 14027202705) (lf 95662746583086) (lf 14027202705) (lf 14027202705)) (node (lf 5973352521) (lf 140751447810128) (lf 5973352521) (lf 5973352521)) (node (lf 9445818464106941382832) (lf 8191291205416773091360) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 95661135872007)) (node (node (lf 122608365592727) (lf 8322285622) (lf 122608365592727) (lf 122608365592727)) (node (lf 52232775721031) (lf 6493929531958414721038) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293443) (lf 140751984590904) (lf 3293443) (lf 3293443)) (lf 9060712526)) (node (node (lf 11879686285) (lf 131948912263244) (lf 11879686285) (lf 11879686285)) (node (lf 843875) (lf 882802288551657492) (lf 843875) (lf 843875)) (lf 3309885) (lf 10603675702))) (node (node (node (lf 2885902347) (lf 1080958476085575724) (lf 2885902347) (lf 2885902347)) (node (lf 140200551768223) (lf 1117024657037197408) (lf 140200551768223) (lf 140200551768223)) (node (lf 7315693645) (lf 6494001596149522546714) (lf 7315693645) (lf 7315693645)) (lf 3441021)) (node (node (lf 963857191877664902) (lf 95663954706478) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 6107537483) (lf 5682272791614206427148) (lf 6107537483) (lf 6107537483)) (node (lf 8523800679) (lf 140748628885542) (lf 8523800679) (lf 8523800679)) (lf 9060171830)) (node (node (lf 1319065) (lf 125351037075514) (lf 1319065) (lf 1319065)) (node (lf 1777753) (lf 8191102044336818536462) (lf 1777753) (lf 1777753)) (node (lf 3162383) (lf 8560226103384309628990) (lf 3162383) (lf 3162383)) (lf 126452897726560)) (node (node (lf 105015240155303) (lf 1144046255204073548) (lf 105015240155303) (lf 105015240155303)) (node (lf 108203214782563847118798886) (lf 999903577189629972) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359055) (lf 131951999451194)))) (node (node (node (node (lf 548875) (lf 117658348159062) (lf 548875) (lf 548875)) (node (lf 62125695672337) (lf 1080990361923141710) (lf 62125695672337) (lf 62125695672337)) (node (lf 66528037642281) (lf 7674539171474529533974) (lf 66528037642281) (lf 66528037642281)) (lf 3162463)) (node (node (lf 9961593089371192508422) (lf 1026915279752085548) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11953940559313576148996) (lf 1144046255204171888) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16175194343) (lf 8191102054232423186464) (lf 16175194343) (lf 16175194343)) (lf 95668115922990)) (node (node (lf 50031738707987) (lf 1080959576402952238) (lf 50031738707987) (lf 50031738707987)) (node (lf 1712209) (lf 8560036924712169029644) (lf 1712209) (lf 1712209)) (node (lf 1007675) (lf 999895880608186416) (lf 1007675) (lf 1007675)) (lf 131950455947322)) (node (node (lf 1384489) (lf 131948912312378) (lf 1384489) (lf 1384489)) (node (lf 12765696389844702937114) (lf 720658405899026452) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3211553) (lf 1153049062854688862) (lf 3211553) (lf 3211553)) (lf 1144050653250650119))) (node (node (node (lf 1237127) (lf 125354929782884) (lf 1237127) (lf 1237127)) (node (lf 34638441930775) (lf 9150666042126304673878) (lf 34638441930775) (lf 34638441930775)) (node (lf 9150666052579048063144) (lf 8560036930209727168534) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3309929)) (node (node (lf 3288604689) (lf 1035922480617537580) (lf 3288604689) (lf 3288604689)) (node (lf 1035937878814244998) (lf 6644269112) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132507191877809) (lf 936836688792485920) (lf 132507191877809) (lf 132507191877809)) (lf 139648581034110)) (node (node (lf 122606352326807) (lf 125351037091894) (lf 122606352326807) (lf 122606352326807)) (node (lf 14027391120) (lf 1153043559793541132) (lf 14027391120) (lf 14027391120)) (node (lf 140754603065534) (lf 1153040263674527792) (lf 140754603065534) (lf 140754603065534)) (lf 8322121733)) (node (node (lf 3959808043) (lf 125351037091916) (lf 3959808043) (lf 3959808043)) (node (lf 14967029918) (lf 891800691847462932) (lf 14967029918) (lf 14967029918)) (lf 3424567) (lf 94568604205100))) (node (node (node (lf 1646727) (lf 963864884029079596) (lf 1646727) (lf 1646727)) (node (lf 11585104751532957843482) (lf 1144046255204073562) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 109412288176133264657432618) (lf 8191237156723686408214) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3424627)) (node (node (lf 1812127763) (lf 1080959575597203502) (lf 1812127763) (lf 1812127763)) (node (lf 14027399367) (lf 639588116658765836) (lf 14027399367) (lf 14027399367)) (node (lf 958547) (lf 1153040262600785952) (lf 958547) (lf 958547)) (lf 95666571952174)) (node (node (lf 8191210140627843104918) (lf 125352647884854) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 103367511432038939215151174) (lf 1153003977508569102) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3514795) (lf 140750642249788) (lf 3514795) (lf 3514795)) (lf 1035945571099918422)) (node (node (lf 1433647) (lf 131948912312396) (lf 1433647) (lf 1433647)) (node (lf 107598678076773038304280644) (lf 1044931877552914452) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3195205) (lf 125354929586230))) (node (node (node (lf 11476770955) (lf 94564040409132) (lf 11476770955) (lf 11476770955)) (node (lf 17248542881) (lf 1144050653250650208) (lf 17248542881) (lf 17248542881)) (node (lf 7315497005) (lf 7674638252865355120666) (lf 7315497005) (lf 7315497005)) (lf 3359103)) (node (node (lf 1253401) (lf 1144009971320078382) (lf 1253401) (lf 1253401)) (node (lf 44535388872717) (lf 8191029985643268849676) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798647) (lf 8191210143922015158310) (lf 7986798647) (lf 7986798647)) (lf 9060433974)) (node (node (lf 15369347241) (lf 8322121786) (lf 15369347241) (lf 15369347241)) (node (lf 66526963769417) (lf 7674638246268285353998) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326223) (lf 1153043563551637572) (lf 3326223) (lf 3326223)) (lf 9060712544)) (node (node (lf 131404458762415) (lf 117653784674382) (lf 131404458762415) (lf 131404458762415)) (node (lf 128108608413863) (lf 140750642249748) (lf 128108608413863) (lf 128108608413863)) (lf 3211601) (lf 10603839564)))) (node (node (node (node (lf 1597575) (lf 131951999451226) (lf 1597575) (lf 1597575)) (node (lf 11879702701) (lf 136347764326478) (lf 11879702701) (lf 11879702701)) (node (lf 132506789404901) (lf 720658407509721110) (lf 132506789404901) (lf 132506789404901)) (lf 3490145)) (node (node (lf 6420178585566483398790) (lf 1144008871808548908) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 15369576645) (lf 6644269076) (lf 15369576645) (lf 15369576645)) (node (lf 16040911023) (lf 7231916398394055458848) (lf 16040911023) (lf 16040911023)) (lf 10603675655)) (node (node (lf 10671579275) (lf 126450682773558) (lf 10671579275) (lf 10671579275)) (node (lf 53331750412361) (lf 7674638245168773726220) (lf 53331750412361) (lf 53331750412361)) (node (lf 1711436586065690684) (lf 140749300006960) (lf 1711436586065690684) (lf 1711436586065690684)) (lf 9060712506)) (node (node (lf 3825606697) (lf 1035953265466703930) (lf 3825606697) (lf 3825606697)) (node (lf 53332690034767) (lf 1044917583901540372) (lf 53332690034767) (lf 53332690034767)) (lf 3424547) (lf 139647037456508))) (node (node (node (lf 204807) (lf 1117024659587399792) (lf 204807) (lf 204807)) (node (lf 11437512784544570728470) (lf 131948912312410) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 9150666052578913616040) (lf 7969786155846221561878) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3457387)) (node (node (lf 10805715087) (lf 1116987273910353964) (lf 10805715087) (lf 10805715087)) (node (lf 1646665) (lf 107758783856700) (lf 1646665) (lf 1646665)) (node (lf 132507057660081) (lf 1153025968949411872) (lf 132507057660081) (lf 132507057660081)) (lf 94567060308012)) (node (node (lf 87421577519247) (lf 6443188278) (lf 87421577519247) (lf 87421577519247)) (node (lf 131955422724240) (lf 78069083832334) (lf 131955422724240) (lf 131955422724240)) (node (lf 141304358969585) (lf 114354578489400) (lf 141304358969585) (lf 141304358969585)) (lf 9060433998)) (node (node (lf 11745452171) (lf 139646433083468) (lf 11745452171) (lf 11745452171)) (node (lf 53332690018385) (lf 1044923081459761172) (lf 53332690018385) (lf 53332690018385)) (lf 3227961) (lf 95668115439662))) (node (node (node (lf 1384601) (lf 1080958476085542956) (lf 1384601) (lf 1384601)) (node (lf 1564735) (lf 1035953265466703968) (lf 1564735) (lf 1564735)) (node (lf 1958059) (lf 8191291199919214952470) (lf 1958059) (lf 1958059)) (lf 3408249)) (node (node (lf 151734215417860) (lf 963865983540887598) (lf 151734215417860) (lf 151734215417860)) (node (lf 14564270277) (lf 720652908340871180) (lf 14564270277) (lf 14564270277)) (node (lf 13651140118578578866258) (lf 792724797640802342) (lf 13651140118578578866258) (lf 13651140118578578866258)) (lf 1035923580867362862)) (node (node (lf 158331889188880) (lf 1117024657037197366) (lf 158331889188880) (lf 158331889188880)) (node (lf 122610110881943) (lf 720654009463209998) (lf 122610110881943) (lf 122610110881943)) (node (lf 3227913) (lf 140751447654460) (lf 3227913) (lf 3227913)) (lf 1144031962157006934)) (node (node (lf 34637904994319) (lf 1035953265466703948) (lf 34637904994319) (lf 34637904994319)) (node (lf 13134604257418382426180) (lf 118753161838612) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3162439) (lf 10604216374))) (node (node (node (lf 13624270987) (lf 1080958476085723180) (lf 13624270987) (lf 13624270987)) (node (lf 17181425824) (lf 9150666049822886068324) (lf 17181425824) (lf 17181425824)) (node (lf 131957302001836) (lf 936833390257569818) (lf 131957302001836) (lf 131957302001836)) (lf 3473791)) (node (node (lf 5972893719) (lf 1080959575597465646) (lf 5972893719) (lf 5972893719)) (node (lf 12249124497688531386380) (lf 6493947545257412608012) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 13872496543863466164312) (lf 1153029267886997542) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 131950455947318)) (node (node (lf 1368103) (lf 131948912164922) (lf 1368103) (lf 1368103)) (node (lf 12691900407449987383320) (lf 936826793187803150) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3277077) (lf 8560226107782356140102) (lf 3277077) (lf 3277077)) (lf 1080989262411497477)) (node (node (lf 131403384938639) (lf 6443188302) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071984270166769830) (lf 1044943972181000212) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3178841) (lf 131951999451212)))) (node (node (node (node (lf 172037) (lf 125354929586272) (lf 172037) (lf 172037)) (node (lf 16174686383) (lf 1080981565830021206) (lf 16174686383) (lf 16174686383)) (node (lf 132506789404873) (lf 8191075027137100775446) (lf 132506789404873) (lf 132506789404873)) (lf 3457381)) (node (node (lf 1187857) (lf 94566322274348) (lf 1187857) (lf 1187857)) (node (lf 56630687899719) (lf 792721501991600160) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454063665) (lf 8560081971703559094304) (lf 62129454063665) (lf 62129454063665)) (lf 10604306522)) (node (node (lf 1319053) (lf 5235114038) (lf 1319053) (lf 1319053)) (node (lf 62128917192781) (lf 140746884055052) (lf 62128917192781) (lf 62128917192781)) (node (lf 14093884496544902398014) (lf 7674728336952530599984) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 117656804573260)) (node (node (lf 11879653543) (lf 1117019159478976570) (lf 11879653543) (lf 11879653543)) (node (lf 69825498701903) (lf 1044919782924828692) (lf 69825498701903) (lf 69825498701903)) (lf 3457325) (lf 94568603811884))) (node (node (node (lf 335889) (lf 1144050655398183032) (lf 335889) (lf 335889)) (node (lf 1405154423445192728) (lf 1080989262411497562) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 892971) (lf 936831191234314262) (lf 892971) (lf 892971)) (lf 3375473)) (node (node (lf 11879456909) (lf 1080959575597170734) (lf 11879456909) (lf 11879456909)) (node (lf 7047028807) (lf 122052435230780) (lf 7047028807) (lf 7047028807)) (node (lf 9445818464107210014928) (lf 7674737335355692335136) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 94566321848325)) (node (node (lf 122606218076303) (lf 139646433181750) (lf 122606218076303) (lf 122606218076303)) (node (lf 12470404365078690807826) (lf 999877188910219278) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 141304291852528) (lf 140750642249784) (lf 141304291852528) (lf 141304291852528)) (lf 131950455947342)) (node (node (lf 59927477755949) (lf 117656066375756) (lf 59927477755949) (lf 59927477755949)) (node (lf 1585320401457315920) (lf 936839987327189012) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3391803) (lf 1080959578684653614))) (node (node (node (lf 1138699) (lf 94563100737580) (lf 1138699) (lf 1138699)) (node (lf 69823216672815) (lf 1144039658134208608) (lf 69823216672815) (lf 69823216672815)) (node (lf 8389533805) (lf 1153043560464629782) (lf 8389533805) (lf 8389533805)) (lf 3219847)) (node (node (lf 84023517546404981246148614) (lf 95665833738286) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 15638143177) (lf 936825693675880460) (lf 15638143177) (lf 15638143177)) (node (lf 8523817079) (lf 8560081975002093977638) (lf 8523817079) (lf 8523817079)) (lf 95666572329006)) (node (node (lf 1297089471455625232) (lf 5235114042) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 122060287959190) (lf 8191075022739054264334) (lf 122060287959190) (lf 122060287959190)) (node (lf 3195149) (lf 140753058463804) (lf 3195149) (lf 3195149)) (lf 136348502523994)) (node (node (lf 91277957943850287122169894) (lf 1144039658134208588) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 129757943210180) (lf 127550328635412) (lf 129757943210180) (lf 129757943210180)) (lf 3375437) (lf 10603937850))) (node (node (node (lf 9887652990688889487364) (lf 94564040425516) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1597507) (lf 9372063007504822370404) (lf 1597507) (lf 1597507)) (node (lf 7584211023) (lf 1153035864151556122) (lf 7584211023) (lf 7584211023)) (lf 9060139013)) (node (node (lf 3825475609) (lf 1080959575597514798) (lf 3825475609) (lf 3825475609)) (node (lf 52232238784583) (lf 6493974566855176880140) (lf 52232238784583) (lf 52232238784583)) (node (lf 140754200363224) (lf 8560226090190170095654) (lf 140754200363224) (lf 140754200363224)) (lf 139647037456438)) (node (node (lf 88858040197222780681601030) (lf 6443188282) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 136903762043033) (lf 1153025967741452302) (lf 136903762043033) (lf 136903762043033)) (node (lf 3211543) (lf 1153043563685855302) (lf 3211543) (lf 3211543)) (lf 1117019159478976519)) (node (node (lf 8781505959783715618958) (lf 8322236494) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 66527500755045) (lf 1044949469739221012) (lf 66527500755045) (lf 66527500755045)) (lf 3293529) (lf 10603987022))))))
set_option maxRecDepth 524288 in
private def p21781 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf421eac3c507a90f4e1e283d287af0f141eb4e71806639c2720c02f1c81382e0168e0a830f067c0c34dc7833a371a0f5c03303d5378e2448de29cfb06740ba4db9834236e20c2c03103090636018818c856300cc15842af80660aba156c03305590ace01982b2856b00cc15a418b8062062a04dc02d013503a601780e881db00bc07640eb805e03aa04ec02d0139025e0168096813300b404c40e5805e0392737c02d1cdd39b62848e6c9cd314247344e4f88e2393a73dc5391b4d15062a080129cf302bc0598ca49cef025c03a8e7580ee1162739ccb51aae0ef46ad448389060f9a737c0bb1cdd39c614382ae9cdf01dc04c4e6d8a1a143c4c34e6b884613fa734c50d0a162952733c03306c5399617183130619398e1c1850296ff2dfc0ea8cf297eb397c5fa4e6186f6140a72fc39f073227fa5faca07074a28ea59ccb3917ca0c045f14b3f97fa2cfc1808bf48aa314242a84e11878e121c2778e5e8cc738443314e5f82fa0f9a6e5c5091b95397626e84650a271424289459f8c8e167a28ac5090a29396e20e8e509cb3080c0ef4e17891e13026e5c5131b96385a2f5c6470bd516f61d1851a8aa315442de4e578a1e06bc12c824a9cab169c2e04e53892214ba728c48f07e9180e30186710c260efa727c42307bd187e323861e8acf009432e8567011d39362c9815e87cb120c1f245578ca6155c0234e4b8c3a196c3334e4986aa0d640a945f78bee15f632e857c9c8f18a4304464d8cca193426b45598ab2011a71bce370b0136c62fc85738cbe15ca2afc55f1b620852722c04700fe38cc2aa4e438b22058250ec0cb01b927d650e8395072e0e644fa4a1d943a28241d08a2a943b0e8c1d289f093ef27dc1d38a1c9447288c1cd8a0093df0e741cf89ee9c83041c0724dbf9b7e157a716c25f11a5246e48d8e2d12b938fe33a85af8cb616ba327c65b0c9e135a2fdc6530bf538f62c68e3b8cba159a71cc1590bf638de32985909c6b09644ae45ef8bde38ce32f855e9c630424061805c9c5f096c716c25d118138ae062805c9c53157c32f857e8eb71d6c02e45598ab2034c31e85769b8b011c6e285fc9c4f02ec02e4e258452089c02e4e23892a14ba710c50f04b6185a2fac65b0be917b630c85ec9c3f031c02e4e1d8b96170a70dc21703f516c62d886298c8e18a270cc50f04b6092a70bc5bd0a16092a70aca870cc1384e19c83950715384633286148bcf19c42f34dd7878e375a707c4e70906146a706c2a107c937963028de49c1702e404c4e0985b201722c3c65d0b0d381e2c98e059b8a011a701c5910b6f194c2db45bb8c2216ea700c33906a137fe23e851a9bfb124c26246378c6e113a6fdc4910a5937e624981fa8a97152c3314df7862a12922dfc50d05ce11ac2df45518aa219842894df58ce2180a6f2c50d071e0e342228de48a43142c2904df389121482337c4910a65185e275851e8c0b142433786730aa2152c33086051be5153e2a786169be70e3c1c6843d099e144228ec48b0a1613ac12f851c8c67142c27384830a390fa61e383e88c631544318844e8b47113c0ef86330cca168a6f8c21f04f1182e2a7860a9bdf11ac6f6c3a50a1637ac28886610aa2180c3378da49bd70e9417484890a16132c267851b06660e2a6f4c6650c090cce19986049bcf189c33a4de589a6146a6f1c4e9074e146a6f0c6690bc7191c2f14ddf8946377633186650c8137666c8863e8b43118c6ec84a30b4219c431f45bf8ce6152c302866f0aa2198428884cf07151536285851c860b372c33741e1878e16fc2e0854b0a9a168c312863703c20fa4182844e9bb71694313c65b0c4d37660d4820903bd364e6c9844e9baf0a841f44dd5889e182432386369ba710fc22684a503a20c326e8c1af049d146e285851a9b9f180c33885de9b9b180c6e5c6710cc1169e32385a69b93142c0d7825d03c2148c2d386470ced039e04e805101cd371e0188185092e36aa6e2c63d0ab107ae14182ae830f00c41f681eb030d370e018819f03ce06126e0c5731b7f197c2c74dbd8152055a662c005000e044a660cbd9032e071c5e64cbf997e330415d8cc49b7736ec64a819b193d36ee0cb8199195533266648ccd05923312664c2cb058e332265fc2bd058e32fa6dcc3ef031136de1f88458997736dc65e82c1199132e665c82bb057232ea65cccbf058232e26dbc2c9058a32ea6dac00f00020a326d9c197047d36c632f85a89b5f0b3c19a4dad80660b4c02e4dab833a062601881889b53079c018819f0315175e32e85d69b4f1264131852e9b470b7402e4a878ce216f2539c50b09d6093c6d0851c8667152c339432d865a01541994a0f86260b8c17b495386260f0a456ca871b4622b433085510cde254a456c8ad150a2a1c2858a0f02e629cc2328510941f13740b98a72915b22b45078a84948f1604329856a941f2a1c2858a0f0aa21984236851704a22672507ca870c0619bc6d18a47150d254e2858a0f0912146c2758952948f291c5078da58a161224174851b09a60e2a6d1c39f141d36863398d9f8cca16fa6cec313077d366e28586030c0a15442a586610ce6144421c851a9b33142c28f86730a961814173846f1b2e13541c54d978a16122c0d4851d1b2b113c3398d938cca18ca6c8c6710cdd0ad614382b4885f0e6c17182a1061110b6216805b085d) (ReplayFast.packedGroup 6 0x3db611284c09ed713ac2a64e8d89d20ce47584dc99d1a3722264cea70a35131e2648451098d18f61e3863c9b9b14446e68a1c9ed314e42974f6789c60dac74ac5111d2a13da7b2c6190cc13d8e334861d094116f627485bc9ec3155c7214f5f85c60c227aec40709ed19ee70e867b0a9916a6055821100fe38cc2d44f5b8a9a111c1254f59882e123c25f4f57879e0bcc2f286209eab10642824f53943a3d46305866b0a2d298623e84df080e29842a64dd99bb219da6accd590ce93d3e20383ce9e9b36442a641b5839a06d400d4dd98c3a128a530cdd9094122b64568a60885710ac02e4f4b8146055a2b7c5dd0add3d2624b81fa9e8f034c7a2c23f1e8716ec2bc4f418afa036a79fc3eb055d010e0228043007e38e671c83729e7b11c421946e18056009c62946cb892a14d2363c6e10d96096c3634d8d877a36322b2c28d0baa159279dc0c7066d3ce602883849e6f036c79ac01102fd3cce79780d29e630b4c1594f2f8baa15ea478c1090709238e471839507362392471c8f1072e238a6efc45f1bbd3aee05a8eba9e5b03041974f2b8aea15aa794c3db05313c9e06580d29e4b005c7044f2387b610da790c0d3001601fa78fc3591d493c7606680d29e370d6c1564f198ae6034a779c0cb1de53c4e0308f128ad338cc2b44ef381a63bcc06e4f1780a20cba78ac06101213c4e04785691c660202788c06b016a0262787c54d1e1b36841254ddf9bbe1442302c3990c093aee03580889ab3184427c4d5387463aea1a7c4e306d60e541a74cb19ab2354c1dd8cb09e1710e42a64f09819e036a783c0a501463262782c065011d3c0e05880a716a910562aa860f08293c0627386331bce0f92158c2cd05613bfe0e381749dfb13ac1824efb88da145a77cc10501d53bde05b809c9deb034c779c5730afd3bc624585229ddf136428a4eed8ac615da774ce051dd13bae26f851e9dd317f41ba4ee789a611141c54ee58cf219ac290851f0872132c2884ee392ee0c4c4b54ee189be0c1276fc48b0a41151e12a85c70a8d3b26764824c9dbb06cc0e641fd836607f276dc20302aa09ca765c46b1d953b66232846d11492eae08d8baa9daf16dc12243058a220c1428f444988920e2a76ac46b139d3b4e29c85309d7f126475f4ed188da1442767c21704f13b3614582f89d1b11ac7464d9b9b363792765c46d10ed16c6277817d1c2216c411a46058c0a147a764c44d071d194624686509c0f381c0ab4ec789b239fa762c10701d53b0e1748a109d8304140724ebf84c614d275ec5730aa53aee26f84d91d613ae63398eb78a96144275ac46509ba1442759c4950a593ac66cd838b087a111428883050a353abe30a86130a96364428884390a353ab66c8838b088a146a755c3f307f2125c754c19d03093a9e18285129d4b0a0c1564dd19cfe0c4c6e8866a9d47125416882df07e5330e6658cc306022d8a750c1a103093a7e6f4838a9d3b0a342ea80469d37333c661834b1845135e30584d69d3301cc04b4e978702140a74ac54b0cad3a4e26d83ff09f13a460c481fe9d1f0d3c2fa86068b5b16b42aa42138aaa16b41094e8d9b9a144a241c19b0326120a745c0df1d1315f42a44e0b80e6382a743c07301313a1610e821b00b93a0e173862c9d03098c24c85329cff11ac288442f862610ba73bc4d91c2711ac6e48dcd0a21383605d809c9ba717ac3044dd18a9e0efa6e4c3391b4b0b9c1c54a73834e10c250ec2e9071519c6111822100b91996173838e8cbf15542d682148cbb0dac27b465b835e093a32cc1a70869194e05c809c8ca306a431742b185060ac2325cd930c49078624681e08c8f12346e94645805a39da2d0c2090b4118f62768e0c8c77122c6e44639874a369231bc25b14e510be242842e89070f1c2414635804e28721f2c3c707c918b62868e1281cf00bc073462384b2374230bc50b0c2d0f3e1e283ce851b0084146428f80420a3a03fc01d00fd020600e80808107007404140df804e037a06ec02701b9038601380e081b7009c06d408d804a0232048c0250121023e012808e812700940494181805206020bfc02902fd035e00f80d68523008414841838052060a06ac01f01a9034e00f80d2854b00ac15242a780560a9a151c02b0545147e285851e87cf0f1c1f3416b8cca05aa2f0c6650bc1186e332861a8b2f19c42cb46198ce2188a2a2c63d0a89174e31e85d28b3b18f42ce45638c7a158a2d5c63d0b5515b631e856c8be318f42f845db8c7a176a2a1c6530a851746329862c8b97194c2e8459b8ca6166a2c0c6530b0115d632985748b67172c2d945e58c321792317c6470c6d187632386448ab7196c2ad46118cb619622e4c65b0c390cfe2e4833e8bab17242ea46018b9218022eec5c90bb9183e308862e8b8f18442e345ad8c2216b22e7c65f0b9d162632f85888a8319742a045f38cba183a2ccc65d0b31135e32884d68b2f192c26b444f8c76113a2cac639089d157631a844e867f17cc19f416b8b2a05aa2adc59702d5011e2ae80468aab156c02345538aaa011a2a4c553008d004e2a480128a8b151400945478a8e004a2a1c5430025170e2e185cb0cf6148a6f9c50b1be5092e287824a849f143c127424d8a1e0932288c5090a21145e28485168a47142c291438f8a1a0e3a1c5c50d07150e36286838c872314341c843d1878a)) (q (ReplayFast.packedGroup 6 0x3a2674480dca0cf0aac7505065892a0fca831d04d01b9099e24c83ab04ce14d2830cebb0241417e058905085ef0c3c17b444b950e112c125505d8592155a82dc48d0c5d16762ce8592a0b300c401983faa0af05fc2ce8582a08311ec820505580b6062a829c47b080213841f34e3d9c7a0562828c0cd1ee9413e6e08158a09b15142c1504b890a18c26edc1df1bb60f9a824c49507e91176230845d13b9411e17182f8a08b02fc044504388de18ba175c28505d537de23f8df6a0831004251503f906a1f5c0be87c2855700cc155801a8c33186431f4153805e00b40a94f6f86ba39041b24e9f9ede10d41ef45bd8b7a0ce41d18e9f0ce540f6112903b88e6131281cc61f07a140de223854ca06b119426e83d0a067006c019902c9ab3101c6ac87409bb311f422e8741080e3762818c3ff1c213a9e0d9847308b110ae753854c800f03e40034391867a0e42214c429085518ce28586329ed7117c7b545f981fa17e27bac0f91ee93d4e1cb8f529e8f03ec7a3467b89d619ea1bac2bd06e9172e16585ca9e9703fc7a5502f85aa0cba2d0c4810b4140b624a8ea0a02f0af480b44b1834e12c2715c02f1c5540ae07d8f1c9f57029c7d54fb1814e3ec2789c0a11e253a4e2708e9282d70f2c0b5455b8796156a7f0c1a51fc13c8e0d28f229e530b647944f4f88ba3d3a79fc2d31e7d18f6242863c9eb311c47ac4f1b859e3c6a78ac0a11e293bfe0d18efe9e0f029c7834f0381663c0a241c4e709053b2e22f8eca9db3117c76c50298a72140a31ac0f10c690f9627383e48c47143c3114377804a0dda7c0c0b51f0107ae16681ea8cf7096c33d8e18a04f06ac70c4633878e36543194f6b9d723daa76ec2191db940961d2838ea0470e3c1998522a04310e421f8f0ea03f0eac365501d92b2269c12c890e9eef069c21b437581ee0a041a5828f1eee0dd280dc2c70166152280cc2cf05653f8616c8fe08df31be41b95017868e0bfc1514f9d87be05d273ac0b901363e7473a44b1896207241154091801e02420dbc1b703ee39d280ac0bb027e3a1a2e5c19b0206155a146c0210b96155c004828c9b7f36fc6de45678b1a002c2b3501384c207e2808c5ab0b25368e060808880f7069c6d1407980f601e422c44bb818e069c25d822aa01f031419b500d87ba0a62805c0bb065d0bce23582e705e538ae0828e2aa01314dc6fd41e583ca191605c8644a00f0b8c1795005859e0aba801c81310160e8440e4a479e0a033c52350019c7615f40478f398016036a0ffc0551e7107e60ff845703f1360e334861f07ad35ee0d78636970f2e1c6c183011af53ffe08a85870ae13e4e0658f929ffb03c47934ffb86b603aa7fcc53b1ca53c6678c84109fef018405080809feb071422c4fd785fe3f5a7f9c021058238127f8c2d100b93eae0328faa9fdf00740588fed81e63eea7f5c1451e213fa60998f109fcf17740234fe58af23f8e2dd8244948f291c06d45f98bf20dd27f0c3db08653e961538fa5051d3f7e16782ac9e833d040ab4fdd816e02627edc0ad05de02027ecc06301013f5e15d82a29fab16ec2c24f9381e23bd47c94fd380c202840474fd1884611c42604fcf81963f32121c1571c06090a7e6c0d31f9715cc7e4c58f02ad3f1e29b8e528d5f1abc02e4fc5869a135a7e1c2db07093f0600a805c9f7f04ec7d14f219c663c827dec0fb1b663d0e7a180d69f77009c7034fb985b63de27dbc28505313ed607c8f1c9f6701bc0388458800f007c0b0858f0b2215cc2ab800701a53ec6181808e9f5f07740464fad8b22055a7d5c301011d156600f85589f53007c07e82c70ab13a6609e8e989f4f0b6c19b4fa58b9e17620f2c1e503e211627c8c1931f2139c616983ef1ce13c8e16c8f229f47041c1ab80ea8aab15547d0c5bb047d36c606680fd01a636c41b94f9f86f60d0a26bc0f11de50e4606784d707213e7603a81e501353a961668ea49b47031c6d14f9b83d2062a7ccc0650119186e1e8861b0c49020e17780ad01053e5e07d80d29f2b03c47c9c0cb01b53e46116823e9f1f0b6c79d4f8d816a01ac04b4f8b9c0a13d42dc82449f1302a47c3c06300fd3e167c185529e4315cc7904f838ae6035a7c0c06b01353dfe2c180dc94c3117453045f781ba17dc1b94f7d814238127a0cf410b193dce07980dc9ee30ce41c64f198c1e155271fc2d51b8b030419b49f78b3215223c7c51913ea27da3bfc21909811dae16e84bb1e751d0623e84df0a990dde0138377169d1c466e283728df3176c2fe4601820e0d64074437780522da40158b8101b218041bb835b06b22e243a08189031a06847408b8d16f213d437c87110f1e1dfc275825b047238fc319474180562e041bb802916d20d645c4835b171618041f78eb3171a2de427a87410f1e0e7c3b5437780522da40158b8106ee03a40838f7316f22e241f784f517190dde003803701d20ddc5a185f99e3217e21bbc037007604140838b6317123dc41bb460180522da40158b81000e00dc2798b4301a615ec3008f7d1b7203a408385069efb00ac5c0803700760d141ac837517113dee16683429ef303141974f778ba617f27bac15f1e32163a7b9c05703113dc60158b81077a0ee45c28b8b059e0d6c78b80e8869f0ce41a74ea187f63a841f94f6f834a0f7a46ac31f063223527a7c4db1e9d104e209860f0af1) (q (ReplayFast.packedGroup 6 0x5cc4ee425586263d7a11bc173041e07342728255148627241e2846707aa08dc47d8677085643321eac20f04aa14642fb881a84ab06ec10781cd04b61464272850f0732388484d86770cea19cc33c833b067a0ce430f85af0c22367c2a786c1088e04441c483d70bee09542e287f506ce0d0c1458f4f07aa08d427c90631d2605dc1fe890f1ca2242a2e2c6dd12061cba1eac7f50eda0d9c1ea854385160d0a12ac4e504b61b04107877b120e06bc1c682550b8a150c0bc816a87af139436086ab105e1fe43fa846706ce0d0c14583d68bef085c279816304c217dc29f8278887f397c710442b85c627fa11bce2121420e6447d420f84b6139426c864d0caa3dac2159039039a083c21f845b087211ac232854d0c6e1adc35a86b310de21cc76586750cf20434068811107323a3419d85af0a9e1e7c3fa886d02c60d9c1b88121068621c414b8e2510d63cb443f8875046e10ac81c86b30d6a08ec139863b04c2210a43fc48f20d521c60b190b4846f08dc11a80dd02f641323fac4e509ee1db427d420f841e0c141cf887e8edb13d41e083bf01620b24865442b82e610aa32ac6570caa152c6c88f0a8e8302bc10a8605a022055a215c88d09b2073412d84e50856119410786051cfe0c14330839f1b22428485888e5140e1ff232fc07d1d991816272825b039a13642158465041e0c141cf89ac885713640e6825b09ca10ac4e2846b13f20c12215c25b09ca1364326888d207210ac0e68605206e044408783991d1a083c19d810d04921c9c39289d90fea38844dc843902c619d409085af0c2202142fb88db20c608f411d89af0c7642944eb463b9c4219dc31485a704b613940be8e11080a18ec0ef808b0cbd17de1128a28841f0e6418241cd8bee28ec2fb825b039a1d04438889f08fa06ac31b876d09ca19d42d786c10c2219dc30e8111021e209c0b189d305ce431c266820e911b096c44648718bee28ec2fb876d09ca096c0e687410cea16bc360887114b917de12d84d91ed6073221dc0f70bed083e1e583c9087613942a285410b26056c5528aa704da2a8454f823d0476083c80d840d0a91151e35f85468d8300a401382388a8f1b042a3488d89b23daa438c25b0e8219d430886770c3e139428783c509b637646ac8a611e9e3d7432780b3047a08ec16183390e21073612d84e5039a13644388a37206e273a438c1cd09b2096c272888d206e21c447a87f3140f08944e1c163145123d627281cd111a096c26c903710e22364503846502e62732438c1cd111a139412d84d9206e40e4438488d839a136412d851909ca22344e188f520e60c1247ac22502c6281c47a8a2984c209ca503ceb9214122360e69039111907360e68a6892070f1423390cc839b13942878a3b140e08942398d9712062fd40d986770cea073430f8a5d13a6124c1e284db2186193c1fe83ff0672130c5328a29215a0aa47964d97940e28ec6cb8a5d82e629726cbc4e5214219d46bd86770a1e0f1426d864f0712433423389d2940f28ec272889f04b6274c8118a0697eb2fd4710433f84b6143c6cb90a080270cfc009503788d60c1473f864d070e19846c88a87206d365e6cb8d7b0cea0e24327503984a210aa231c4db04b61d0433b846320714336287848b035e18ba4fcc39f13f1418e2728235046e13ec0bc80f720c542c612d90b0a19708f411d8e06a19313541c490c78a1e06ac231862e9ebb136c7ae509986320c7c4d75075873e37ca811c4891c32113484c8676889b38641d29074888f093c223844d2045426626a9098a18b093c31181ab1091430e26d846707a143061658556a17f07ac1a1442b89ca136421550bd873236926cec39f1b3942ee1cf8319077d386624483a50a450e9e24483a70a45053e130814e8857096c81085131c3210aa85cc49707e9070e0e181c908b140de81b824ea037128c250901b09ed42de13e8dc304ed0fde24783f6a16b038c085441f883e123c15483f2a167087c13450b18a9a12244fd50af829a053c1308f809af7122c6bd442ba04210aa70cc661088e2a1c70c45a1880205f42d050ad892e0fca855c48f082e0fca84ac55104953d3624790948c9b193421d84411e9a144281cc40720710aae15583faa153117c28850a780a208aa852c48f20cd428e017802d0295428612f907688930c544b9415d8cce19843278df50891056e0ad803d02b942562389094a13f0b741974f6b88fa3daa84ec1af2125426e7108f0f0cea110432749c388d6270a84cc50f0356410e1719042a0a705f4829464d8a12193432786730cce3c2a83cc4690b293c3e286851b0cea41e43394dfd843e37f21c6c25d091606bc787433386660e3284bc64f0c0e0e2a84ac4170981424e24682e30c6142461fe83e6a0b70ba482d508f875e14c271bc22504f107e610f81f881c338dc070508d8162422e0cd8e06a113115c0e6508788e20f7a785cf0b0a21420613b908104e542163308d91150e3d6a841c4730399412e1e3904aa103087c29f480f8746203a52bc40714ad3e6e0cf8f9aa0ff3b64288507d892a116283dcd5b1abe13d469c45a3878e121c0be85a287d305f41f450798c9e37a42245077891615327a6cf4d0cc141d61998a1ca0e720a440a83a50ffd3a9e2498ea6a0e30f1c174904aa0df01e408c506d875614c2835c417098541a60a585290299) (ReplayFast.packedGroup 6 0x5f472a81de92a706cc4a94981834a05d24bed05b140925e62428dd692eb0ce41d184e91d6125a6174902492a7126470d45c389a609742e1865a927b0ba451c491793ea288a0bbce1502ed242e0668fcc90d718bc43549079c2a397232ec4e30cb923ee11284c691eb123c7504895878a2252479c4731db923b6287909c91bf11cc7b643e587fe0f9246dc987002624f228ecd910a3916167d08584919b25e40098932915f37d4756489f92b2004c4d3489588d21942446c0ff02c2222e701823e90ff27dc0c1487b84ba148243ac1af20b5148e275852290df032c0788ef490d719a475a4865819a03e47e6484984c63fe2421c23f0b6e3eb23fac2651ff11f9623988728f3f124c10f84c2816f138422f84011d29025e05b80968eff12241d2851a894b0ba4252477b844a420a109c213032e066427c476d8b7e3b9428f860b09a642f23b0c4230a011cbe7768ffc8e1b01cc08c470b8a760eca299c30118b5076e0ed87e4894b12242de4461873a13a46ff41db9342263429989a303b625f4274839d0e1a1c2c397836706d60da41b6899f0ec211844ce8dff0cee19cc33c861d0a96153c75a84a5078511864d085331346076c4be876d132e3ad423086608edb14f473544a588fa117c25284a1033202bc78c47618ec22632397c98d0a66268c0ed897d09d20e74397899d1bfe19e42a790bb12e91cbe4d0898d0a66268c0ed897d09d20e7439783bf0ec325d4189896888c33644230472f8c263abc6c884d909ba146c4cf899708f2122c29e8fd1043e2332299c9a1131a076c4be872f133e0dac1328761087a117c236899d10ca124429d903d0a66260418783930c0618b23b0c72f133e13640ed897d131a14443b0839b12e91d86397899f03b625f426c898d06d6199c308866b0a9e245c386870b0fe9198e18c845f077e198c288472f931a14240ed897d04ca39ec29c8ed31ff214bc4668393133a11e44c089750632117c19c82e90d7e3734304860b099a17ac30e86470b2918c61328fc68bcf0e8470944619bc625d2186c4df0a35076e4d08969061a268c1d5838d03b50c364ba8def1301076e1d5826512ea099c466899d0e5e1c34385898d063225a4196846105c626844c0839703b6177c309863f05e6283c1e183bf02d6128416280ab0202066470341db8bce14341cb8d65158a0c340ed86308e8b133c288472f8e5e267423e84811346099c466472f88f21cbc466848b13460eac29d852c8e5f099c4d1848912e91b762c0859b1e6d192e030808c8b17192c70845458a8a162c08946c38cd239fa360c0ad1f511afe19c83a114391ade81a8e4b1d691ad66e080d68d67094414c85128d57032c2ac467585ce18ba32fc50d20e119361cc8e8c8c7711c443f43a789d20e9a22ec45f08b918ce0b182611be117de16d832e8b8b114422a82008b5f058c13b455b8a7619ba2a3c2651c45118e6f4862c86a700ac0138352887f09643df438d8a7637ea19fc313200d0b9630a83be8533385472b423788fe0c64250420f9d6a3d9481841cd84ce205a0bdc265203d05e6132906c82ef06bc125416b88c237da087ce4b0a210346141829880d311cc249877e80270734107843f0026043c26d84e5078a05e42348177041e0cfc1c688de8027096c3398d9f02f206ac127850f0cea043c26d84e5078a193c068846908c605dc2d786c10cf2153c3088677041e07343b088fb13922934866806905ca004c510839d06d61fd2009c761068a05ac009410f82ee096c3398d9f02f206ac127810d09ca19d46f485f5046e083c0e6851902f60e6408785470ff226fc0b1836b1c02048406c8ebb075a05322a3c3991d063664479410f84b605ec272820f068a0e344ee810f089a26d2087c25b0ce6367c0bc81ab049e083c0bb88df09161cbc0878111039a0e6427286750b5e1b0433c854f0c2219dc31484cf0676432483187f513ca13d41b38e1106863aa44f083db1ca10e3612d8179039a0e640bb84e5041e408c6cc88ec82f7083c521820f071a27220bbc50f0cea156c1e284e509b6193c0bc846904b619cc6cf81ab049e19dc1078177071218bc2448547136905de0bc81ab0a1e156c1e28677041e272421589fe82d719dc30f867302d6430c0bb817b07fa3944524455b841e1464279855b0ff2058c13090808ab7096c0bc820f09ca0e34521902314190e3612d86731b3e05e40d5824f1bd2083c0e684f30a1e397c1c6855b13fe151c2678da48ab711bc3398de90cee17ac244842b06260b8c31984d50612369414d90ab1491151e0e6820f1cbe05e4237825b0ce6367c0d5824f021a139433a85af0d8219e42a786110cee178c4ff874505ce20243fa816306ce048432f8342871b397c0d586731bd219dc28c850f0a7e0cb42e289ff1426369423e90c882f319cc6cf8237041e073412d84e5112a0e642fb90c51092044408781af071a21ec33a86731bd2369419d854702f2156a2fbc237041e19dc30f85f7115239f40ba81a5217222bc1ff90c310f517de11b820f039a22541cc86c30d7e139412d86750b5e1b0433c854f0ce637a4308887b1d06369444584cf0f5e1fd40b1826106ce0d0c43882971d0a09ca2e2c42b06262b1a223c0a91c0d10ae244904287af0c644f243d5873e254a11bc20f039a08dc26784db07aa05cc52143d5873238843398de91b4a)))) (q (q (ReplayFast.packedGroup 6 0x35ec3674d83806600bc1bd83609ab30d2c5c34c5398a60c0462b4d539d06374c217441d9b56107403487611cf910862108e16945f06f45174c5d947641cc1cb881c94930b5c78f456d81462922151c56d0bb6023c00782a2989f0a0415c828e97c70074050854896730a841a7480397c62ef459c8be907c6200a616c0a91fb12fd600f801d15ad2e3641487cd04b61f82577c0f701b9112618f8448958f01740d38500958b029c1808092954f08bc7ca490780420bbc1608e9c8497241c1254aa589b2377a550c5390a012a7e12885168aa306a42a84a8d971a35b40ee8d08951701847224945835e2512541c17d0a992276247889c927b094449e4a05976a2ff41de8c028d57009c35544ff883a13fa394c4dd1cfd1b860138e8a8d3f19cc2a58eb48c970e7c18644c9873e1224264456986d6138c27d447581fe2f5a157c4d91ecd0a1e2368a0483ef018405085690c95034634e83a50d3d01de0148c2d01a201dc0fb84711cf907de0128b4b0dc207dc62b80bb1b5d07de1438c5d055e07da143c28707b201da1f8c0b9045507de14381f715de01dc39482ef07ba313a143c0d1005239f461640d183ee2bbc03b8029185a1b84239847507e2317406882cf050e315c157872881a301dc23a8473004a2d2c37080d1189e2a0c62b80bb06612a0e3708029185a01dc239847507e231740fb8aef055e1a96177872887e3068416983ef08610a1e16782cd18ae0bbc62741f7804a2d2c03b81cb1d7507ce16680d080ef00945a58029185a1b8403b80b90176315c14381f303ee025422c8e7118ba130c15786a4850f01dc0298029030a30b203bc025169600a461686e1050e01da157c3f1093e30e203bc09b003201d403b8db720aa0aba143c025169600a461681f303ee06dc22c86e1050e008c00d43f1893600a46168025169607a40cf80b9045600945a58029185a1b840e481e91f360fc473a4a77803a00947be421183aa0842537c0a71fe510ee1a4843a94db0a041514a67a0ae036a0b0c0af02c129967768fd894c70aec7024a61857e381252ed04f01ad288e05c8a2294b7007c7c24a4b9f02085c75d4a499c7a3e6221dc0cf087503562ba80d49487032c1188f4694770e7c83946ab81e21aaa4f7c2510a251e3e4f7878e821f1374232810e8ad315a403f4a3981e6033c7a049dd8afa2772517c063015601fa514c4671ead289e030807e944707b474c4a218142192a508c029032a154a075c12f01d505fe0c9823102fd181607f80af0c0a0842506c0af02ad281e03185a8940b06ac84a49ff814627e64f0808c93ef01842d449e39f32278671d89dd8b1a055a4ebc27d04ea058c13449d388ca13746c18eb48f0f1bfc3c3817d0dc527460d0818a879f11ac28b410f821e0f3a4e4c0af111927160d18174936b140c16f8430935f02a44d6c0f902ad269616d8e2693470dec27f49978672354a4c8c46b09b210047b18e7e92f325e4384498d970a0c1c6bc40b789b202da4c3cd891afe0c045c549798e2e1c1c4bc870092fb012c0279009104a0e124bcc3670e060b961cb831305ca255e6f4854b1b4a24362678e7e861b122418648b1892a416244ec41d07e520de41b839d074628da41bca250732287a412c02f00660d9232fc73f0035179e0198ff08123024452545dd827239022cac2e90c5a391c2a6409185f602441cb8a108aa314347a984d520b502464d2809111622a2c2a885dd0b2a2a322eec83715160244458855104ae09440d5846d113a19846fa85e70d962a0c32f8a108aa309440d5889d0cc22a1c1254091951602442ee8a8d0aa216fc4f145dd934a20dc04881631516209413285dd121a06bc5088979145e0eac13286cb12ae09ca4bcc3390a1a0ba46e686bf091a13346ea49578406255c486850d15063b0c2d145e7875628bc35f8a108123095c4d288370bba024448645dd82c62a2c0b98ecf13c629dc29f8a1109ba099c2f38a2e812309644ab4047808e155c2ee856b01220a924a2c487130d240612881ab04ba122c49e489d8a2e209623589e28b2b096c4ab45519be628422a6c4ed12f10bee51c82fb14d9112e28785130cd21984225887488ff198428b424d8aa2093217dc9d10a9a264423f825105f6227223fc82508d6264423f85130cc22634513826702f624045028a63078e23b223fc46b132211fc30584cd09ba296c0b9889d035625142ca8a26928b264428782671202251472b897d0b81263623f860b0b2b1afc50242fb904a1654235847f0c1626441e284dd140a1afc5138267120223b4330851085eb0bec21e82f48a9b153423589d08a9b26442a68251113a05cc4c6451d8a3a19824c6c99114b61374537894509d626344e89037147126364d689908a9b29bc4c889ad14de26345378991127a265c3308d91134615324cbc9910356265c44e493d9e1a15342658dca8feb0944813447f94da264423f8251113a19ac75a859488ff11fc44e8a6d0cd6265a2cac17314b511fe4c881ab0fea299c536845f0cd6143c2898a05099a11fc49e8594935b096c4a249a389d625124d0c4eb1eb5265e0b98e5d14b51fd64cb87f50c6620924cfc46709ba144a4cec3c50a1e06ac83c47f5933a29bc3fa8824933b240451c86791322251412c84eb1c3228124cbc53b14de19e44c8894509d6096c2a6898d891228124c3c2591cae) (q (ReplayFast.packedGroup 6 0x474139827d0a7e0994293811920de00643028c21135e2bc2302ce4101ca0d0c02c900c8b5b2f045cb8bb717be00a405780ff0c0a0394720805900a2301408e833702322b8c5ff8073003a06f416385ad16811816101813904e506de00881970406126c75481b701ea18147fe85790b76091427983f28c0b03d40e78bb7015e181408e8ce5173e07d44f18b408c0b2f7c0e7819715c606f430241b780223aa40cb81b701f6035c2bc85bb048a13cc101849b07e527de1ad80ec87e709cc13e82630a7d06de75481cf1b8e36ac1f98031172e18041a1828303e6006c1ee81b71f6627da008c17f002127de0cb8bdf15c62d040de89f699cb2fa45cf8c2f819e377a0bfc03102d2059c6d58dc7033a0fcc02e85e71ef50046617801117b633940bf8d3b04de352a0bfc2331f250046617820319ae0044621822f046233c41378d08802330bc5e0801117d209bc605401181ea08c46d985b50b32074c0bf80111bbd30be6178b97189704140b180e481ab03542b04c4381f63d1406b4c2f82c6059c0728c2f18c2310c1378fbd045a312a757c0cb1de93ab61c2834509ad3a8635a81569d3f12e427e853e98bb05a402e47fd8ffa3174405456585820a042b24e9d86023eac2b78a6c9d27071c8224cdf805200945a94c89805600a46444cd799be335c0cc819119c9335e66f8cd7032a344266fc1930336065c66f4c85832a066c6424e8f9922064c6554e8d9952064c6474afd95fa064c5804e8b858201842b24e719e5e313a023c02506020aec0234e6b83364172711c1e90b8f067c0c242539e3a091c2bc85c704a51616078822f0b0a2a9a6c6c091063e0c644d9400d83aa0032151c307054527c61a382ff13e11cbe397807e9b0f261c18182ff17012fe65a1830117f13596160828c901f2d0c5fc8c09060e1d865ee8b4317422e645e180f5101d169e1cb836b0c061afa216c46d03521424174848d085a18bc3048669143a133c768442d89aa13346e642d3885a0b4c0f58e9e893b0ce474786be83c314dc3b041df835e121c12c84ef0c4617040f085a70c52077c24e8e10927b06ac49e49a1950e364412d89a0920311b4480467b8356094433d4c8186f20d0a4d2c02d134931fe16a8f3a947703f40808103174d0a961808fab0ade0a9248bc3db02e9240e060902e91ff040471c41c3827641ba0c3c18705b20f6c73e8fb70385239e0658f7291570d2c06585f89153015c85348a781f603fc5c748a5875a1e3c6b2416582ca042a451c0b900b9226644c8adf01562f2244cc0ad01662b62407c231148d0e761ce880f1051068601881a100b9093e0d5824e901f203c40a488f9b1a3622443c8ff062a239a409c05500b608aa224c4491dc6263a224c44912ca0c644af480d98ea31fc24f8c80873b0e7440e839510250e761ce8399101922061dd83b91b0d21ce439899512920964482487390e6232c12f891490e7097412d88bc90c7096c3e2485584ba09643ec484581a2400a3c7c9f50f1d1ff651d83990ff9053e0a6814f01351e3e3c7891714791e9e17389028cc710f4267838a8a8f185c30590bc816f215443180b71156096c4548873113202dc455876d111d02de44c8e6b0a8e14ec4548539114e136483f86690c3a3b6445280b7110e220411b8401114605ec3d340b78a8e14ec4548539114e1364452836b016e228c36583930cc622022a3c5471b4e21122a3c8551c461e9c1d58899110e223c4408e710a8e228a738c17d0b29027604e80530309388e42a8e23114e39ac7694e239c4619bc735c2650f4d388e2798e81108a3acc451817d114a10b4200818d1a110fa624383e88f171ccc3c5831f0ee12ef65de826f174526d67298e23136a14021bfc0e506fe1412722ce7d1c8a36aa72fc3bf078602bc1b683691c0d39762358f511d053956161828e9c9741643c04e478a7a140a722c417210d389e07981569c3f0dec17d44a79e463f8425383fa9c3706cc0c24e1781963e5a70ac0a11f0d380e00e80ab1c09299e0568fd88883111422090968acb3f6c17785648a430e6430b851f0a42182c77346dd833640d2006c1910dba15ac046800b001a299a700c303012537fe0508e3d144137de12e8ef092670b3c8054617873219e433586171be6147c29084cb087214444994617873219e430b45af84c216ba6f3cfb3011119d62868674953f08c451c477782d2059c21444bf884612fa35ec77702e61af2198c2d506611e0e31e8de71bc51dce05f822a8a9b097c2a646bb8f062a7c3b986bb04a2076a54fca9f0cd2167c3b986bb08da00740e081ab03b52a7e3b986bb08da2a7c0ed47738042274c0b987729be3007401090469bbf03d411780db1faa36ca089c0cf0225372e0eb8dca9bb308c47c94dd7815e28e22a6c17d0a99338e0c8819719c515362a68de7074d374e16d8e1e81b703d406d4a638056298a20ec41d1d51084605282108edb0e643b648758a1a21d2537c02514dd27be23689ee9477146451d45c38916170a536c2b914d9372e0518f9892a7098c4a947e588e21f9203bc02700ed0576286815c872314341c8442b8a1610aa6dbc50d20b5367e16f81a71c61241e7d883bb1c790a36177828d0ac20204002800f120d298e0588a629b330bbc61642a381e2032c1a682a31efd147628e8e7e9b2f085c4e145ad832216b41084d7b8dd6) (ReplayFast.packedGroup 6 0x28457f4acb95a22b2c5be47ef863e0c643f74acb815a029c5654b7d960a02845ad4ad1815202c40518ad096ef2fe43b04b619a5228346914b499932327c60a8b4585921aaa597c025003e2ba46108c17144203ec735856a963b2ddc5a48aa716f92bde56f8a5780c227e24e6c19b0bc1238e00f8b5716b62d145b080fb004e3ff40cd82c91d7923565828c1b14423cac7fe489981fe03cc5c94887805a02d402e480f9d7e3e023dec0a317091c967838f0316dd1b062008a56880f36342039098886302a40518acc87a731b46388c67173631bc6068af70052064c06586c0841708b47c9420984621552008c011139a3aa41e988871cc21c941c180e909e6126c0d282df040609f439388d502c600b421883db023e046c3488209040600fc44c85e10f790826019802d09e60ebc4dc880f0412238c36a42098412082c2f089d693e32f5458e8b7714ba30fa4ebcbdd188a2c7c52e8b78939b0f4c4438e610e4a126c00881a505be080c13e8e7b13861c9c016803311b210c41ed811f07620e7434889b99ade35fc5c58d89165e0a0474548d9892e4162443c49b00221c940d282df07a6080c21a888711ab1c9c45889d6910f126c00881a50e4a0b7c21a83d30406125c82c872784fa042462e472587a6140c24d80111e460d0a324c49500f240ca2f0c0fb1e8609121e9c3d30022080c24d81a50bc20b7c27e8437086a14fc1ec84950c860484084816907d9190e08d906f04ca09ca2f0c49b002206941e9820306863ca400b80190bc205a40908273023204f419680c88bc30b6410185b900b917265ec8bd717a60edc4f845b982ce0484085827302720462250c49b11aa221c46c445d814a2d6a1e9c0110406126c1e980b303890fb621a88b100b907160d2811f08ba047c0d2834307b63c8c16c89171e523edc21884f3010e07140e5801708b238241f68495092e03bc085827304d221c40a3878f0942035c2bc85730b76163c0ab8ca91d1a0912250ccc117b216e45da43d38022080c24d81a5023e0f4c22ec2df09fa10dc21a853f02e60f641398263092a3aa47d98de7055607fa1e9c49b0022047c5cf81a500fa0ff4101834305160f6c16c8f29122e11747db8431002e021c0e281cb1c12116423c83ed092a125c2508ce30c86190432482730b9217842a7826907a60bd443887250e4e27344dc878f1cbd2e7e16e8dc4973b0aec6be4b9780660b3402e46b597fe1ad45964b4d97f62fc45df810100560f8c35d8e06961f03e47e5470d827e1c32567c03100352a2e05280ab1595298606580de94bb018439749e199a233342068c20935f278404741b785960afc5f940d59682018457140118936004424f81b7135e046c08f869117aa31dc58e8d37019a035451749af836e004424f89af17aa329407c80d70ae6163c73c8156935f126c19646b581f21ad44d74a0d805629823dec0a501562b3a206c34909ad0dfe07c8a5c866f2bc45748b03041b0b1435541b786fe00440cc849f0406126c0db80fb01ae310c2bc85bb048a13cc2008009013e08342068c4b02fe0cdc406440d84e609f41f9853f1d52099482487bc801303ec06b85790b76091420684f5080e13cc2bb85d30ae6007c24d890b1c0a2844004828f141a312c0bf8c2b0682309a506c27304fa0fcc29f8ea904ca304c7208c8c901b2034117823119da09bc680480d9852316c116826f189106de1bf8011093e080c24d8a0d101a06dc04f83371131203613e8c010d2305a419b41b7941a06dc0908169189609bc4068691066f3e9c19b4691973a30bc5f244098d22102415b8554901b05a45ca880d066f0cdc16a8342941b047c5a68bb0836f080c0cc811b023a2ec41398ba915ae2fd40db81bd171e009c07a89e317660d047d38bad01760b145458b3293c70b2c7c544098d221a4c2aa805d081205c43e749c9845e08c45de480d9f4e2e521bfc0ff015e05540088199093e126c1bf890b101a04845a68b9d019e2a7c6ef8157177e2f942c68ea91c76073c0fa8f991679242e06b86ab0af210347f1480d823a009c07f80af0332127c24d81570b2216dc196823f048a2b7c206801d219516e607f826502ae14fc2c884f31dad0dfe07f80af02aa004424f820309360dfc0908b4d0b722e544858c0e8b73126c0aa8121169a03fc2d6880d121630022d6caf10a7e09cc1f982650a52149c75483f5172d0dfe07f80af1d42004424f849b1db606dc1968b94836f04e40db80e506fe016402883370232300400c853f0c0a149c03c41b7827203b2008c011036e32ac5ed80af042303e475041b78022065c0db85ad01ea08442dc8c431ffa08c42b98c910b1e28322dccbc1176e2e7c1188dd68423065c08e821118863ff4118857319222c3c2c789ae842303d4013819709362f045db8bdf13922b8c11880af037a00746d985550b720adc19185ab17fe084419b80bb168127260cb8bc1176e08c44e445ad836e004424d85ad13c52d366e28e3f05b60d0a4f1c121032e080c139827d13c603ec06b85790ae616ec2c7824509e60fcc29f8265209214a47c68b97169a3d2c6104b979c8203b41a181eb1edd278e5e08b97176e2e7c07f89e315e314141c1837b01d1278e5db80af040609f413983f30a7e09947c68b4103aa278a2d6c1b70022065c101849b0b5a03ec06b85790ae616ec2c7824509e6))) (q (ReplayFast.packedGroup 6 0xe744528c7d048e3552037c2df0936369c46c865906f6211406a403d8106003c625826b0236047c0b4805503460d0424d817f00de08ac0dd803d15ca2f9459e8bbf03ba07da01ec03d13e203ec57680d71e4215dc2bf8563144e2c7201ec03d15ce035c2b885770afa158c58e8e15164a094c5904083801e059c0d181690bce09ac08f816300aa0d0424d808305be367c068822b02e610dc4da837b075e0e744dc40d185be126c6d388d90f161964068837b01ab0ed44dc4083801e059c0d181690bce312c135811b023e01541a0849b02fe01bc11581bb01062ddc041801f16e6102a047c7ef0d41020e056820a80df085c2e28f9c801f015473681a3068242dc13b806f02422b2c2ee80d504fe0a240f88899001e2b7c5ea8b95177e36f40c982311115003e2ee889905be068c24d81df04ca05040ab858d0b1e38ec71985cf07ea003c1e681750376020c570843706f61e3a007c2c1052229d41778315001e023c56443f595ba2cec5f6833780c23ec20efc1a3093604641348019002a0cdc086849b1cc619c44e284190fde128422487cd1042077c3ff41f1a16e09dc2ee81f105110cde21b843507b21922144cacb17ea337c1448b8f17622e9c5d68ba301ea08c416081930aa90a2652e80d70aee0cdc1448c8b1836376465243379832328c6ec8c868513174c2b182c11fe62c1c57e427f842e16bc0f789c507b241ba06ac2770bba2b2c85b80d503e22b9444c90b718022f746058bef1786064c5cf42018fde0bec3e69053104107c6565821083bf05f40ef40d595962fd45dc8a5d01ae15cc06a406fa16e126c08e81c7017e08ac0e785af1c8201bc07781f11742300444c876116860c642b641f1842203be05887bc80df308c5dc8cad1bb2324a02ac1a30682126c138826d00de048402a802d1c4601cc386801b023201c46cb8ebf03e214fc1bd83811d3e3e741fa845305660a22038c0b901350156138849b034609b40378121068200440388223043a05d402a8f9d01de11445788fbf0a6a14fa02ac05509fa196474f83d903fe12548168e4920dd03be1118175079a08740c28271159639b47ce845b01de2d4444c8ad502ae295c2c6858f1c7638cc2e78201167a2c0459d420180c23f4c7fb807f02d60c540d4863f1532424a077c2711596007c52e80d70ae6084406accbb19be0ab42a9407184e2126c0d1826d00de2b2c090834101aa01c416f84fd0cb23a7c21b849507da22c41e6817307b201e4077822b0036073c13f8201066e055c2c6858f1c76173c2018b3d14ea2cea201ca2115ee29d456e433797622b5c5d68e8b1665080656580d7042215c42bb8e3b0ba608045ad8a7516b1080646a8a2114ea2c0a06ac02f020e03a41bc805c80e309c424d81a304da01bc5658341066e01c415b83810a7e3a8c1008b5115aa226400e8dbd14ae163c0e78e33045606ec0b9807f000a03542018e06840309c4565820114bb03ec07c80f1182d0cde138849b034609b40378acb068203bc1c1853f066e2d4456a8dbd14ae163c2c981cf1c6622a40c281bb02e6412403f800501aa01842018b3d1fe62cea19bc0ef04e22b2c100c2010422238a100c211004a035c2b9801f1976154c1008185055b32147474201839e2cba038cacb093601c45a88ad51132055c52b858f039e38cc11581bb00fe018459e8083167501c62f38acb093608444538cb911c62cbc0e7822b0376297419b8af91d5a2ba2037c341038e3bfc7498ebb017e08ac00c807100de080416f84fd0cb23a7c1ec907c84033e7422882011b563aac16885e706fa0ab257fcaff04222b6253ac2c1051d275e6958d131a422f4458d8c75205602b41778a64841b2f246948d1f1a16083461a428d81ea0a32205c37713ae03ec06b85770ac638140cd8b048807103c205840314e92c1659880831ae12bb65968b29041a2bb252ecbb1160a238c52e8c1a914700b4451433799762d4445383370aee158c0418cbd18322e2c6514b0785de36d47ed4b0185820bbc1484ae397922f3c56c8bc5176a2f1a508c01f05921aac5088c2495b72b4464c8c97197632545d28dbb15b62bfa537cc99192e32545d28dbb18c62d5407d902b14de15da56dc0fb0519295e56d8a5716792b6e56d8b3716762ea45a04adb9bfe0c6418f8f1295ab226456d8add15aa2b8c0cd8021058a3eea106c19b0419229e7fe80d7114e305a57ac5710aee38ec2b18af51e290cde5838b0103360cda597c8d5165e3ff43558af9160e066c5804bb581fe2ea60cd8b9f858a0a325a8cbb119762e9c5c78ad7176e2eb407a8b50968b218c46145e18bc234446858b4518652e6e56c85e1162509061188240968b02b45a24b939bb233625b9cb731b160afc6bc4b7385920aec6c0420b95ca2c7c5938b1104162bca5b6c011159a05fc66b4b4796de2dcc5a28b4696d702840568b6e95d72c645758571168e2dac5b6857d154d2bae58c8af915d634a40cd8d0a9717066c3554b7d9ffa035c07e8c3696a3066c146443b97962e6c5c88bcf179a0b2c21d4aeb8aee00740508af915d52c667fe80d701f630ca57cc5710aee38ec2b18fd315eb0c547fb4acd959a2b62575cc3501e22d82566cacd16322c5c57580a716892b9e57c8af515cd2be605080ad16a12bd657a8dd915f12b4656880a901622c5a568caff015a3262218c43116aa) (q (ReplayFast.packedGroup 6 0xb1c06588ab0bf23494041c3451d4901c6004803d001e00440388ad1010501c6004803d001e004408e8d2f19422f446958c75077a417a004c073007a003c24d8071065a0022038c53f036e03240f84009807a003c008849b0a72070c0aa811f023609bc1a18f2302fe335c1e980091792342c066880d1e8d002601e800f002207dc0048bcb15b22e445e28bcf003a009c07b8070801300f466b800f00222df42b98009058e03f43558a111875002601e800f002234340048d2c838701cc01e849b03be14e4090827307e609947c640c9805a02d475d810b0a0a05b4704834280e701cc625807309361a440648073023e00f400780111a562f445ba8b1b15f22df2064c073001e126c0db8c4b019106de29f834302ce05a428280d7834a03467928f28819301cc08f8155007a003c008849b04de059c0b181690a720d0c3488f2302fe2db406480d119ae2bac5e58bc5166a2e445e781031392009420440d1972e05c40f940c9807e2dac566407389360cb40078343002200f400780730e4a020e6978ca11a562f441de837e80e700f4007849b00e60324041853f0a0a3ca40d28017003216e47044083807a020c13982631d51020e01e82730a7201cc090810d002200f4392849b04ae098c29382650c86046479183dd0032017c66b904908ee181456681bb00fe15842ba8b1901ae2f22039c011007a1c94007849b023a01cc29f81c50a0901ce29c8725038a09cc1f985ad1d5214a4068821117962f241de843a80df2204447403d801e126c01e811f0186068c1a1869102ce058c135827118962e5c28183611e4605fc847806e808f03ec07e8d46807b003c24d81a3068631fc041812100e62b2c01e85031e46011c5728bb9003a01541bb8c0b180e01c45ee40d789361124250865b0b8218a41004047a16e08440f78cdf055a332452d403d8936003c0d18343010631fc0908073159609b406b804700aa06dc0b98217044607cc754803d1e460b647949029002e006402e8119021621c409d878f18062ff45f383bd10e500f628283f9007a2b7c5fd8b3d17aa2ffc00e802500e100f601e84a117d22d040ee8bc0836f003c0d183430936020c090807301ae31fc136804700aa2b2c0ba8917052a0f74282853f036e082c6e381c317b6064c5e0420b80f22b3c0ab85910b6e070c5f48bdb1f222f020e1c19b032a2eea0dbc1a302ea0f7448b826d093631fc0e18ea9045622a432480490036045c03c80e50a4a0d7c0f5880304161ad40db8b4c8417126c3f784490942172412c888c8387073c24c8ebf20de01e41d5801b1d4a055c01185910b26082c2ab81c3036e1ad2105c01d000227e456441c38aae298c0db8bf6808f2b2c5fa8bb117562ccc5d98ba7004a28ec0388bb705b2061c1ed8a73174607cc1f0819303ba011c5d74073805a01cc08c801b026e0a4c08588a281af126c00781a30686020c63f8acb038606ec0b9821703e63aa41088acb197e32240f780d714b615dc57e856300fe01845a9819316ad07be51d80fb194d070e24d800f03460d0c0418c7f159605d448b829507ba141429f82111596007c09081a3093633240e18ea9045622a466f80490036045c03c80e50a4a29744f088a7190a3af20e1cacb039e126475f81c3165e238a041c0bf038e3bfc115891707ba14146f381ef093214fc13b40718336278a02aca3b08e9003e24d832d001e004402a808300e22f2468581f101f6312c06b8c350ae215f45538d1904de34aa068cba51906327c0ca8b48810701c402a802d001e07c40b381690106023e16f81a500b9020e007805500e207c408d83410022275c007805500e207c40bf8cd71896046c0b4816302ce055401683410022126c13781f7011e020c02e82b70416034456c420b801e00443558c3b001230ca047c53f011e13cc5cd408380b6020a0fbc0ad064a0c845898b0b162a08b449141f18242077e13980d580e604f408c407180aa003c03580b51f02270c04c4055801e004402a8b6f17920d0468580fb01ae15cc2c78071162e2dac06a816702d2312c1068c3505be06845c940d59792084464c4071823e3d2c64c4055801e0d04008849b00e201540b38169023603540d289d705be13f41f6853e81ab015408d849b0022003c038834113ae015424d8011001e01c46258b6d015a05fc66b811b02d2058c0b3834104de023c04182b705a22bac068cbc5178e0a345c8408f8a7e13cc1bd85e1075e0e745e64083801e004424d8aa120921124041803d02e2023c02e408398e634541238d1a80ab126c008800f00e209f4139812100aa0b7c0d284fd086e14fc1ec852704ca41ba02ac0110936003c0388ad104e604842ee8aff06822b6c02a8ae31d522c6452e837f19ae15dc1918a77168d01c61a0811f023a1c9413e81c514de16b402a8ea919ae08445e78bc717220b240108fec80ab09cc4e183f304c613cc1bd839d076234c468789cd1799003e24d8f8f001d00f624d84070d820bea007c1a309360154007802d1c4600f40b1811f04d6312c6cf8e3106f201c4037c39d076201bc6c440719b4e194a037c39d0762082c6a48d8f18be302405680fb0336242a01ec0b9034609dc0f68a2300e208ac0428120801f01540d183410936003c0b3816302d2047c08d826b0bce020c01e82df1b3e25e4037822b02e610dc4da837b075e) (ReplayFast.packedGroup 6 0xbba0c2c5c70309059607181648433031c19841fd843207f2120c0f5048117be26f89928887040444544419e1e110c220449d87421272195c46d127909060c9824085df0bbc0568fdb0bde0caa22ec45d0a910a1e12882869237013c024832e9223051c85947bd9236244471641cb83961ef2506c807141a1f2250bc05d083e06224f8c49113e112be6b483bd1ad5071625781c4846f136411b4a1181ea03fc6114a0d8fba004c405443f8fa610fc3f347d98fb21394275883e8fb31f5426f87d893f303146d749f1898e3cf4262478b8f1627b24f4c2c9058e2e720e2c1c51045278e72983b28bcf1e743d8879b00261eb21afc3650bce0d7a4f0c1951419264e272899293af08cc67344bd864a12f4584442185aa32020c2c421030927566db8668884310840c649d187de27420b2c37d02c927361fe810e9183244c46088d2932713844aa44639962264c23149c986063c12001c0270b1a16442be80030aad26f660f8c9d1952323c1448b5e80ab015451d8ca701f603fc5d949b9832a066466d472f803e00845f6431f863e1cba4dac397085926be85f835c93270ee41db8cae87b70f6c2824991820a03a2439c3ad10e526360d5850f209508de20090a91bba08da231cd55077a32ca157c65d055e195c21e846293170ff414d906503b513de1df84f7061e0ff43cf43d786260f5a25fc471097d261e712827489a70f1c2438674889b06a4174850d089a134c26a8d951c311136174850d143a113430484d10ca124ae43c80131095244671786c091df136427b48bf84ba22fa460c8c100262442466c8cd142d23ae26f9076917723bc47580131175102e18a840a917f096c45f4917937a004c49046198c324102485c2650ab5241e1748dd50d7d0d266ad8c4706923572471d09f00d1236e29e8fd091b3124c10c903a8cb737dc6d0865a91570e8450148738f1e35723f7c38307023a12144c0a5051115b64398d4c8abf028452344bd864a02845b144b785063ca20b7c1f302de2e5a19ac05906690cc625e8330895f1fbc2b6406f895e01bc45544af80de333a213c0ab032e157a212c427084a01720f2ce6f096e12bc0f2455f837a157c51748d585b2068245ec029004a2d9a45ac45f1da922ae66983b71995229e0668fff1e39030625780c0914b08bc06d4899802624da447c96513aa004c491433580a20cd2406c80d19362d746538c1d05123232445c0ff01e63102060c4b7044a030232dc25d0cb521c6438883a910322d412889a8863f0c7c34847258e4a20ea438c7d304b61f9a431c2510fd9211615f8d728e4b1c94048480d901a02bc0518b70901b326c0528b5c9007028c4d747ff968a1ed23fec8131e75161623685848f7b11647d981b88f1725bc4f4801312551d8626c8ee08e1b1c3441e472f863e29aa259c0591e2d12ae25584b2836f028c0db44b3896603060608de68bc317844c946638956198a392c7e700261f4a386c7eb00261f5a360c9131c6a26aa13fcb831a4e350c67e827f18ad1ad652f898b002625022f0c5e114e11aae535898f0026250a348c9e706262852331c4b308b1196662a8c6107c630c2324cd7f1b1e0f8c683464388da06ac126463f94a2236c52a463985b6402a302c2df05b6131a2f0c013128d174e0678e8882f314e40bc45c9902e0e5c40245c5930623dc72b893a8b73145c331851483fb124c04a81fc8b5f16fc70745ad9bd614543308df51b2218e22c2c465016d15b63fb83131009154e4c1825b127510264d3825b12b10c7e18f8409063226da293c22f17b910ee21d825f0f690c7e18f84088a4b2dfc0e981d716d113f66898c3d17a2161468e42a585760a92250c013117911ee032844888ef0a0415c82a688eb0eec0ac445d8bae0a9a22dc0cf1ee51156051815888a702b46b244498162241a02ac0f900a910ee12c8862886f029c700423788be08da218c02517c510660788a60881f069448b440b88f62642204ca09062a2752203c7fd20e509ee09c827a8807347461e822f1a25000e0018f7287f716344d643f981623dd21fac0ad14c90fce228845503f50f761ee80b1015e349a1eecc9d0166331a1e9c0b101462e0a1dac25112890ec60668c10873b361c4c6898686ab029c0598b74801b0d540064321864233ea148c29108610dfe07c80ff17b90d5662d8d0104623512192c0a301522b4a190c23118a90ace6568c230462324a156c68f0d4605f43494291815e2a2a070c0f301fe3112038c0e100e100366958d011a8a316c5c280a501ea0032116cc4d186208b4622428d832e381a144c0f504fd07163f781c5062a1ffa13fc2310019090e08380e8841b3ddc824420b834e228a0efc4512111032606481de84030b4415941199f8204620e5c1cb1fe907de6e08fb483e303fc12141ef805600a40128b6483bf29745c780f5174d07163f787f28317063c0c58cd683870d541fd41b780ca26ba0bfc19703222eea07ec0b1004e03cc7f98e4c81c302bc392407180e21c92064c0f9113101ce07980e102ad01c6059845c807b2c3c7fe4009801201cc01e8c4b03e209cc05a806b02860262008c00f2051002601e800f0022126c004832d00e2047c08d8343019234bc5e88c3d1a562c6c63a82c716fa02b403186ab0aee1cbc0c785630376299c48b831f1a6a103c17d40c989e634bc5e88c3d1a56))))) (q (q (q (ReplayFast.packedGroup 6 0x4fc1108c7482df058c650805b187a03cc5e88d1302de34747578aa682df2f440928b75029234cc499805b187a3f14692414d80b630f40928b75029a34ac5e88d1302de2a9c68e89330c6a0524692834d1a6505be02d8c3d17a2032c689857f0ae63e5a0a6c05b187a2f44065816307f2328202dc05b17a104a61a388fe80b704945ba81451a66058c6508129029a016c69783b902b5016e0b18ca100b6041c228414d8252058c4d68ca08253058c650812516ea04dc0fb8c74824b058c650812518ea053409c8128829b058c13c4129987a028c25141278b123f22092c1631942028c5e88b0f17a2058c7da8ca081fb03cc784405b84fa14b461e805b18ea049c2c0405b824a344c029805b0252328407f80fd163602a40a68d3302de24cc69583bb02b2163c2b982219f6a2f420b7cca100c62dd42248694829b053407e8b1b02523284092818f126605146958c3d05823fba0a6c129194203f458d80a9003a344c07f818f06ee381c5ba8ca100a6016c6de81b70b1e38cc1978221185903f60948ca11a26063c07e825317a2219427e80a302922dd207ecd130252328407e8253187903f6699812919420434092818f00ae014c06c814d12663aec69583bb01fa05bc69041299a2614b430c8c3d02522dd40988d1d114a15fc2b9902b17a104a6689852d187a03d430c818f00a6016c08f8b1b025234cc09a8d1d080622942af857f0b0638cc53b832f1fee08861888d2a825314b461e8bd100ca03d4815857109ae229c71d8644824b08846508125023e2c6a092c12518ea018c00e8d131a4a0884650852d187a033c21885830afe162407a83b501422dd409881291a390ed6015818f076a3812218c52d187a03d445280dd1a3a0d3409a8d3284a703fc68b8bd110ca028c2958b750376050c1298d1c8443055413e41258442349408e8b1b0862328409283b5857a0ae41da4431963630f42188d33028216062018f9317a110c60548c3d069a10c409e8b75060e3f4c2b5858111ce2f42218cc3d080601ca110c52d04f504a61108d16824b344c2968c3d01ea063c092812702522dd42018d33014210c418390008d2b0cbc695465382020b2c1dc8f608ca30404860464587423f4a30cc52d187a032c5e8452d84ea04b476041a185ba0682295c0a901462c6c75d8b7488f703e423d42f19fee28847e9806105da0bc4328807e89df0d1447f440d881a30f2251c03d17a1125e2b98ffc88a302c40518d2b134a2dd2160c2c705820ed6697835f8682348204cc09f01310d561aa89c885c3314c5a542d389be366a154c193032a352a100c4ef0401088e24c852e8443091c089420d83ae27fa101c49703d50806243817d1bb5072e136820d1d66099425181cb1cc214b47b7845103d60b4c1ef89c50446088410080e506bd08061be89ae8397128c136820d0552072c346826504c609ac12b865304060ed4111852b04020cb475982e100de208c3dd88210c32209a100ceb3001e3e9c100839d1009168600788048a57398c74b8ac6876b3acc10188a910263cec2959029001e1efc41987ab076a20e2295ceb3070a0b8403788230f761e942d0882089470e34106c2650a56128c132820d075d112e5b48231169d0836135826d04ca095c13181cb0552002441c87bf1cc2024426c82870f5605cc106882b041e20ca170c09105f6003c03742a983960994131825705520b8410187d50f661f2c754844b044a1f4c2408aa507fa100482487d088971f5426c87b30f360944236844b0f91190600487d285c31a34132826d12420b843e945a584a21e6a251c229044a09ac4e2847120de379c09042a984ca1f5a0e5c2650f8e0aa40e5826504da1f9c170c00f0a05070e759849503850aa60e58225044e07840ba41cb8396076c2518227044a098c7549049082e05d20e5c4a3044a1244154850904ca098c136826b0406095c1f08da90fd21ed434a8697127a1e740be8487111e11b46498ce70b4a168c07f823b0c4e0b848188e110fc610142388e070c8a072c19244a38552099413184a28c33117c30c44a38fd21f9c26c845f09463adc32044a384061ed422f861903b6120425183fd1d52412230cc61920a50aa613287ea841b40b485b82a904191a36132869904ca251435682510d1a089400486a6928b0994131820312c22514347496184ca1a4a4a2c8b1128a1a8a490ce631d2e389248bc7770a01235e14e84051e01223e13b827d04ae3962436c02f1ccd1fd61d587f50e3e0bec70f8e468feb002453547f185d211b44c6866113dd1c7e38f83ab07261fc45048a3d14e200245358163111e11ac73f8dcd0cc21354476890504c2087c13947f1802624b400983ab07260c344a389370b7e223a38fc3ab09b21782319c009012118164df860513821fc44b089210e3e002412c89bb11ae14ec319471f92c2058c1328009137614ec6a68e3704a221b2302c9611242245c302886d137e1fd41288e1d0cda3bea23fd021134211fa302c71f001226ec0b68e47044a14f43028726948f03dc779485589b23a523ffc7ff10aa1fb251dc46b08ca2762226c489089928be12e8760925724ac42f4a27844a09f22c5c3c7035e162a4d4c46d08d621f2445c88b01210a0614082a693271b2c4d74295852a05d249ec1af03521e72445ca4f1276004c4c14331935237b44bb42ef8582) (q (ReplayFast.packedGroup 6 0xe035802d027e022c2448257006600c4011802f098e196413580f51986381c0ab867d00060cac2a686e6858300b409f8033042908de12b8471091201ac6fe86b106561b3206fc57d0b323cd406f41f984ae01ac0fc83fd11f508566a283011a8107e6035802d027e00c40178f0106020894006419584ae1d0c77586730a961d1c3a184d91cfe1c7208cc25700d600cc018802d113a04641ce81950e7a19cc324854b08461cec75a87468233146408c41959c1e37cc39e4089854213b424282e90046165435f849d0c12182c1b683690bd618a433583090c7a3ad418c831b032a1a1c20a406b80d6022410a800903f1085604482e10a7614f43c887430ebe37bc39641f9812214e408ccd8307590226170806b0046005400b84f3011214fc08c83ab00121da4343865f0eba0b043a8411989e614fc45881190ed21d9c39c840b0e45046635386a3046e1a72044c2e100d602240a5853b02321c2a0a5c031005a07e208cc4d9072600b401781630296043410a81190e360b4c383421589b21ccc1698720823300bc01681630296043426c839308d639fc3308df5150e046451786230dfd04663718de50da503de38d86e30d8a11b40bb408980d60b84385826d04de095c29d808905c213640358393023203dc26f830508d61c0400986e881ef1dc41b580f6823300b4038849b05c213640358393006200bc406844302ae16442c9811906ca1dc208cc5ab09b200cc018802309be0c1432a836308da11ac27d83fd137208543408e6b16c1022613082570a7613642798393009601240198015009e0d9c1c2834112f223d438f81190bde0224239836307fa0f7c1b28013060a119437943658e923744399436389b223bc42a865508d61cca170c06b05c20d943b784f300960124018802f009a013c3c4853f116214a41f6878506c6100467f8c591ace08cc37d43658e2e14ec3cb80130df50d863b2870704ba1b4a08cc04b00920134027826f0242050408c42e185c21e3429c836086c70c643a343618f121e5c3b78d830eaa11843398de90e62360c3aa876f1d061d8a170c06b072600cc3c6876f0a6e22743cb87851c1e19dc2f58d830eaa1cc4217874681ef00cc01783610ead01ae035869d06ea03dc132811b02a503de016802f070501ae03580f700121d7207bc53b06e901ae019802f00d60e5c1d083650e9901ae1ba8033005a0ed40358b87001225f4019802f06ca1d42035c375076a0e940168033005e0b8417488b100620d9c07b83630eaa1a0c3a783c707d61d4429b875309b20dbc27083910c0a255c18986150cae33f46ba83c307020f4c03584f887d700cc017836706c61d541ba88b10e9e08dc29c8752876b0e940168033005e0b841da8319001e35646ba43b5874a22c41da877d1aa61caa1dac8b1006600b429b897d170e0dac3c08d530e590e9645880330ede1d9c412874d054235d43918e77062a0bec29b87688707058c834437587060ed41f583a5094a00b4019802f07420b8419c877106a2182430585e30cd63ad4399846b1cee0c4c19f82e506ea35d21d2c3b507d60e0c1d287710eae21b41b382e50e650e960168033005e0e0c1da83a505c2135c59f43eb806600bc1c183eb06ca1d521f5c4a50f2d0ed63b183b510da0d9c1c18d830ebe1d943ac84d9073e374439043b58eb20e0c0168033005e1d943c7874b0e420b846f183130cf235d42a7834b1b390e0e01987470e9200bc1c18737076a0d9439a43b5932e14f43a1438380121cfa1c0c031005a0f8c5b3830119f90d7e24888b1005a013410f82631d210d461cb8a1c85330a6428a417784a205da18bcea919dd0b06174862d1bea184c30386110bea0e8419c84d909c60dac2d3865d06a20f0427d80b1062e03cc845422189d6196a0fbc7cb002620620bbc1770a25070e0e1822103ee20a43f086a10f9a09a400982fb0a7a140c1c08383130d08860e1882903ee1f84160822105f50b0610f86a10a7a245c13e422180261f320e1c82703ee1f340e1881f03c20bec26c87e102e61e9411087bb0483096414341c38fe6209c26e84650f9a07dc24887e10a1e2054173824104a21e9429d8473044a40f446f830f04ea0ff41318a290f76061414581c31042094e243858a83873acc1d781c3068509063f0899f0cc22a1c72b87bb044314ec13189e31d0107de0048822827f04fc5bc416f879a053673880d2827f00c40178b4f0896053409f8b42829b00bc5a7814d03ee15dc0b741f780662e045c282bb006200bc225867f169e2da40c980f506ee3814378831b0dd50536018802f169e00cc5c0834b17120d145b4804b1f8613cc0a6416f9ffa2d0a0a6cb431ffa15e42dd8240827f21bc20c406b832608c4370405b80d60d140a68d3300b60eba035cbd100d6328409f8d2f0a5a291c61e414d97a204fc697806b194214b4206413f9a2601ac650852d187a2f446ec8ce10062053406282db027d05360358ca1023e2c6c08d8c7500c62f44689902b0aee158c6958fdb06bd04fe0358ca1021201740c7852d187a03c475684f31a263f9470b40998afa0262035c06b17a102662c68dbc80d708440548b1b00b6028c5ba806b013104961f58f30816b3aec05a8f8111c60cb202dc163194205bc695805b187a03cc092858f0162055a092c573024a2dd40a68163194205bc69583bb1a66) (ReplayFast.packedGroup 6 0x2aec1de80b1028a04a455f41f9834e03420f8c3c9078a39520f2c3c7078a13d40cd82cb082107761e483c5051d06de0588474833f067c00b41b586b22ae401581b1036a0afc7f341b587920f1c1a2835915720afc1534031820e0f241e2828f14ea313c15b82c515762ae456080c5201e0d6401888f08247048c76041b1955e03ec54b41ad83ca0cb207bc0f70b860cca0cac399038505ae26c836b02d505de26c863282d70e6c6e8408591a6232c4648085118a05ac1b3846b0cd2178c4638543067d05ae17288c6810b021476388c4810b02140b5853d11a105ae00488cf0f6a058c468807b80f609f2042c009119d00b600c80850059054e1de88fe80cf019c0d781ad0a89053e41b8a4f072a28ca0a5c53b11bd04fe16382cb1aed0466083804881ef122c43d408f89b20aba044c3c508ca21aa001c003011d01ee001892080d7000c50b405d80061fba027c0030849013600187268097000c3bb40498006374a019c0031b3d00c60018428805f000c03d402d800606d2011c0031d09006e0018670802f000c71840158006006a007c00300b900360e58e528007246c001800d002a005c353802f0cbd0036011806b005a04fc019819502ee00bc006811904661a4a006c04b009a0124027800d005e1abc0358177032a003c1c9802d027e00cc12b8df30cee187410a828902d61a6a017c06b02ee0654006800f072600b409f803302c6330c07780f302ae163471d857d005e0464130803104620852018ca3900e61bfc37386c909d2196a017c2331e723eba011c06b001a003c1c9802d027e00bc3a4869d08fa058c381802321460434375825b0c6e313465b81b101e6200a011c70302c600b409f8031005e098437586cf04420acc07081b6801f01240198015005a00bc1ce87490d3a058c3818153029e09840868d7a801b000c035803111620034011800f1d021cf436786eb02fa33cc132869c801f1cfc0068089001e1ce4019802f0d3a1cd41328163095e3a6a044c3ab0d39008e0358003001a22c4019802d027e065408c826304ca0ab2006c8b1006600b4026804f001a008c279843501121b6436b8401027e36046c583010d9d022602688b1009e008c2798435005a022407b813f03ba0652044c0890e1d008e00680230e1e1b64044c2590ded008e011800d04ae052c34786cf0a620e4c45886d720da1b4436a80890da5052e01181f104b21a4c006802303e206bc12c848108be095c83686ed0dde08dc1e381f9029508de45886f483f3142448341f184ae22c40ed853107261c0c34c906d0e121c1c044870481ef22c407b84010e7903de12b8031005a2a32011c717001a1b7c12c86fa801b095c111400380d6000c07b800d1ca6008a0a5c6eb0d9e096438140238e92008c0a586ce80470974381400d80d6000c72980f70e92000c0358beb000601ac6b480331ac60aec016813f014e00c4679802f189a07c407b849b00960124011804d009e007c15180f11ffa15dc2f889e11c0a0ca41938d6d03221db4235805b0d6e1d84254800d097e1d6a0f8c74701ef01ac0ca802d027e00cc001811903ba03dc0a586de82ef00b409f8033005e05da07bc00300d603da0bbc53318a903de7298195005a04fc019811903ba052c07b81631c6e0d8437186b108da37b208ccd690602358a07bc033005a278c1ce400380d6000c019802d07260e7439c8dfb0e920e6439b400381ee1d1c00180f70f2e22c4035804d009e04640358195000603dc3cb88b102ee23643c286df02fa1bea0ecc1cb098905de035800301ee1e5c24884bf053903de001804b0092013402781d90d5e076407b806b04ae05dc0ca802d027e0d7c346805b03aa1a3a0bbc06b092212fc39d846509ba0d7c81e86cf0e0605dc35c41d981ee18c407b80030e9209840358195006622743c34195805a04fc019803119f60c0468040f78006095c035804b009200cc026804f032a1e4426c86af04c203dc11288f5098e05cc219419580d6013402788b10233072c4f8400d8ebe1cb42df8e0f1c95000e08c806b005a04fc12b8031005e06546f986770ce6000c160800d03b207c41808c5b1a0208c437d41f1806600c401783210df5076630f806b04ae013402781f103b210cc247905883b312242858033006200bc5b983f70d761dd41e284650dba076462d8d0104621bd20ecc02d027e00cc0188023005e029c18082fd18aa33ec1908d9301ea076443f41f18c52142c035802d027e00cc0188023005e013402783e10866196407a81f90d0a07c411b8d79014e39ac2b0856b00d600b409f80331af2029c26383c71dfe0bc4595429d809a05d211bc30107c634020f8c1f11e0107e61ff83e503e30c046c5400d8232000c12b8df30ce6152c3c68eb50ef1000e12b8df30cee18a408c806b005a04fc01980030f1a085412b806b1eb21e1446b847109061a2c019806b005a0e7409f8023005e37f436f808b0d5a04d466180e11c0d000e0358f590232000c3c081db00261bd2001c47100d600b409f80330006085408c806b001a37f436d400d84ae37cc33b862909061a24273803300d600b41ce813f004600bc04586a9026a330c0708e0703e20a741f4400384ae37cc33b862900d6235c0fc82c1046e01ac016813f0116120c12b8033006200bc00183fd0f063c04708830118b60034039826b1985))) (q (ReplayFast.packedGroup 6 0x40c15e801d0056015c7028577010631ec78e8be080af020c63d80631a72010c08281970336009468b8d5f00ae00bc6ab40838236010a02bc5651a9d010e02b8043027603b202bcc7b196a015c4328be0808b03e45f04043996a015c1a2835706b6356c6a8810100560af45f0801f01062c8c02280430e2101166ad82bd005632d40808e73013e32d46ad8e731a722f84080805b008a065c70190150aee3c7463d409f9a722f8400f8d5b0ed6357c83d819b1dd1020e69c8be1003e0d5c6ad835b1aa20af40158cb502020d1402b80831ce6047463d80cd051a345c3b5907b0bf1020e6ad82bd09de32d202bc0a901462c8c7f58b7a802f0b1c00b8f1b1aad01165bd8cb51a72018402d80ff13fe073c0ea8ea919d500c605780a31a2e292c5bd40259a72064c0cb819b19d6345c0c38d5e804307241ec8980802f0af41618d510506353a003c3f51e3900060008a9b152e032c0038abd002e2bbc2bf80011536125c54b4007800e0d0455b4017800e2adc0008a9b068a0d2c0754007955e2a5c003800115360f241e2828f189e3e4c1628ab90462015a003c5d50af6000454d8ffd152d000654b800702462a740008ab700420f2c1e480cd006204ac54a802500ca15042e680168063001c0918a9d019a000455b81b1078e3be41a280310bb211dc55c8359157a3ccc0f84031800e000455b85cf002f07c40188abc800f000455b802107960f245518007152e005c55f814502762a5454e802501460194066854107f5005e022801715460ee41218abc808b005c5518001156e0f241e383c5068a011455f83b9157a180455c82b91f49011654b800700022adc0d883c502760d6c54e8ab9019a053200bc007008a2a7409b8a9500022adc00b8abd05862a8c0d881dd0b9e163c22a404580022adc00b8abd05862a8c54b81dd1e5e3ed200bc10701d22a8c0008ab7078e0d141ab8359157e2ae415c82810bae16340d88159036e027c2fb8aba800f2a8c0e18001156e0f1c7208abd05860ee40ee8abf0b9a175c07689f7068a0a0455c400180022aec0038017008a2a8c1de83bb157a3e8c55f4045800e3b0200bc0071d82005c55681b1154601142c98160808b001c0008abb0792176c0228ec51f460d141ac8abf1fae2ae2022c007152e2a8c00f8017155a06c455e808315720114557408380022aec55e82c70166020c55e8a971b622a72059c007152e007c00b8aad00022aec05981b1024639040768aa3155e2af41a283bd032e0b1c06885ff0bfa183c5318e0503ca2ae40148057958236e45544007802e2ab40008abb016606c40038057024604dc09c813b15462a5455a8abf08c6075c71e843680af001c55e8017155a000455d80b303622a7402b8abf025e05140a38aa3152a2ad41de8e3d1b95015e0008abb000e2af41638017155a06c41db8057025a04ac55a8a9503ae10dc2b585fb06e60d144c8405780ae2ae40008abb000e2af41db801715462aec1638aad016606c40af85910bf6020c1b9405780022aec0038abd076e0b1c0d883c9202e0d1c37c400780ae2a740038a9680af000455d8017155a0f247df85dd048604dc55f8601156a0d1454a8ab903ae3f5c2b78ac4800f007c02b8aa305ae041c00b8aad00022aec05981b1000e00140328063152a2a4c443818f1c0e0aec5248ab8800f033402b8aa3003e000455d81b107960f2405d8a95028a2afc0db858d0a8200ac00340bb80022aec00b8aad036211ec1068abf028e2ad202bc00115760f241e3812302562a7454a82a5000f180455c400180020d0455e4001802e2ab40d88129154602bc0c08001152e2abc0cb804515720a0c78d8abf0772001c16584b7158101160cb80af005601141a280ec80a70ee40e1404587920f1c15e845c8003000456082cb002e2ab40cc805302522a8c05782d500ae2ae41418f1b157e3f7c071800f01762a540128652800304a45518017155a01140008aa91b722ae40c08057032e2aba0c0c01f152d015e01580af036238142c989ad152d00060c88000808b005c5568129154602bc0d88045057a2ae41418f1b157e0ee46dc8aa9036a0f2c1e3818080a7005c5568129154602bc0d883cb078e014c02b818f034e082c56081a11552000415e8ab905063c6c55f83b902be16342cc81818302074c0ea8ab502862a52105c0af03622abc0f285d11f59000605781b107960f1c0008a95028a050c55f8ab50772074c0c081b58b3a057a000c02907960f1c0ea81810b32166c2a4856b000202320d3c05701c904a616a8e2b018a3b040918a9d031e041400b8aad07960f1c096812b156a2a5405281d71f3215ac2cd85d103022aa446a8aaf03ca2b0200bc01704322b0a068c1b106e5005e00b80d102520d145518abb157a0ef416380b1157a2a8c0d88e38825304a454a8025152e007c00b8aa31576034455e83bd058e02c455781b11c8606c42e585571582064c0c38aa88253005c5518abb01a22af416380ed025203ae7528ab881a3005c5518aaf1576041c16b80eb1582069c10580d1152a02fc54980e907920d141ab8359157e2ae419b856f1fad03ae08380b10336068c00780bf152600740da80e8802f03ac55e82d70346005a075c0c3020a2abc55d80eb0346003a075c2c7020a0f241e382d9059a2b0455c81e50c56175c1539017068a03ac55f4129957a) (q (ReplayFast.packedGroup 6 0x2552024c491207a01245138167034a0312078c2650081013616f80410396069402640ed838e1dca075c89f151d031616e80c5001d038e4488173147d034e3d58173105503060e381a301821dca068c0f913ba3e52066c013015d030e26a8440817b3a0c1ca86028177228417d885300262182059c08509422412057c94f015e1f3c05989350012252c05ac3ab121502be0578950816700244a5804b129a253c4a0892502d624ba057c92f127237bc49240ad821a03da053c30f140a0eec1db8bb2814b05c4012800e8143005414a8f9c813f065c0c98cdc812705440e1408d811a27ec1ca89f2811b0e6c1cb8a1e8107096c275847e80f713a419c88af0cc2145c21c843d0b79012e018804b0062015c29e84c71f72141a032c0cb1e8d018e3de86c080af001c0184053857a04fa024c4910295011e22f8a3a808309d40038276806314f403d402188962de2003c00702c600843eb400784e2058c0208007004200c2021c91504a2214a020c1630042089432040338fae00c62d287c6805f1ffc3e3825d0f65009614b804f210d008e01780490a0d00860b180250086059c0118041006209ac1388d3d01f600cc7608c4d0042385c6d58579083616ec6b6819b048900ce021821b042e05d2012c04302ce008c10d8041006209ac1388033004a0b5c0248d3d1ad2358407d80528067059c0208031018609ac1388033005e07e469e80471ad23584029c23b08a6047c5934043808209ac13880431d523b040104043808209ac1388d3c80833b0413880410086171c4eb8c44808b10ec3ff4043843e09ac13882230085010613880411b4e010410f8043801221c2020c22f04d609c47548ec1045900c66258030807b058c0e1403184d609c45f58271173209c4293402180423132012cd3d1ad613d46b64021846233ca00fc79f0a7d005e00f8053000f001c00b8043069200945bd8133004100960038d5b002e311c021834b1aa20d1400f8041007e2f8407880a7014a355c68b89f920321dac24d83e11e4e357c83d841280433c4400f8b23015a02ac02b401f802e311c5f080cb01e2034c0038d5b002e311c021834b1aa20d140128d57058e2f84078801f004e15dc7028d390326065c0cd8ceb1a2e357c1f789d1024a008415a81e308b1009600b8c4717c2032c07880251f9a32d2012c0251aa20b3c7bc4025800e356c00b8c470696010a003c0311aae001c6ae803d03860eec0128cb4807b005c62380071aba00f463d80311aae2f8406580f1008a32d406984d71f2615c41a68e3b0afa35441688d39114a08c46a68ceb0262067c1aa8b7a804b042400b8c47000e35745f08ffd09ae15c41a2834d0afa35447ca82d1070a34e428082310049011606580b107763dd2003c007007b046c01e40078062355c5f08c7b000e32d40588864800f00c46ab836718f6005c6238be1019603c40698f930ae238ec2c38007026604d45bd8d4d00ca011412c8112800f31ec1c981c3002e311c5f080cb01e2034c2b8858709ae055408f83c11646185400380631bd20bb43168114808b029c7cc403d8062355c00b8c4717c232d4058803c80630b6c018804502aa3cb40904045996a34e416d80c50212005c6238be1008a37646754045833a003a018c11b002e311c5f080cb01e232d40188fcc80872f8400b84d7188d00966dc8cea802f020c5f08043196a01146ad8101002e00940468b7b08aa159c7ba408d808632d400b8be10106414463d81370385020e0218053806232d200bc043196a005c6ae83b91ab601161218043196a01146ad8101002e35741dc834500a6355c16383730bf616440218cb50202005c0db8d5c80a7014c6a88043196a01146ad8101002e35741dc893316f6020c2c684548107005c6ae8043196a01146ad83b903862dec0518345004a38ec2f98f0501260ea463d81cf0a3204e42b64053808a005c14d835c808b014c02180451969014e1ac8d51068a00941a08be11a9e29b47c185d8806302a40188b22804b2f840218cb5004a014c63d80cd01060fe46ab408397c202347ba405380a6020c00b8d5d027204dc5bd8873060619bc6ab833501d1020e0298043196a005c6ae81c307723b146ad4053808632d400b8d5d0106027c0298d5a813f005c6ae83591aa20bfc183809f1aad020e0418025808632d400b8d5d07760ee46ab8d5b004a027e31c8b7a8107038c1a28043196a027c6ad80a10106355a050cbe1008632d404688ff1eea0b2c0668d5f18f600bc13d409f97c2010c65a80171aba0d640128d5116f60bfc09b8d5718f64144046c0a901462c8c05a8b7a810702c408082c71c71010e0218083002e2644046811b18f502366ad8be1068a355c1638d5d076e36c2041c0c513221084197404380860b6c715812318f60414072812b025a35345f08b7b00ca068c02d81d7014a02342b58575205634e2021c12318f6010c1ac8d51068a355c720812b16f63a741a08d4e8087058c7624025802e357418386011aa1005e021812f1f46010c0978017004a2c8c05080ad01562dec02bcd57035a345a012c11f0085005e6ad80571646020c63d8be1019a34e408180171aa200ac15e8559032e009468b8d4f02de3bfa00bc08318f6033402180bd1a72040c0828fe9002e0ddc2ac818f033636b46af40578086041409780571ff6354202bcd391ab6) (ReplayFast.packedGroup 6 0x8c4022ce270b1e15cc70b8bc280772e6408e88651821009e01a8f81138a09b4011802701823d640c68c3103262e6408e83b11e8d009e01a8037004609b44e2803b00da368c0038a111eb20634077802701a2389c0398b43178630042c68593068a064c7f9900117de0ac45fc403b818203bc51c80d1174100de003826d184600bc01b803984da005c1308032806f001c1368023006a2ee477f80cb1e8e066c0c98cd51926105c0c6402f9b860aca011c26d000e32b40178023144604e45bc80e1006e3112011c26d18f200bc0118c4502862de40038cad014621945ee402384da31e40178007195a072c079802302922de405181570b1a15f402b402384da001c06c802f004642bc58f40378146055c2c785731ffa2f72017c26d000e32b40118b1f005e2de4051821117b900be0f68f8c804709b403e8007004600e4090402384da001c656802306fe36f42c68e3b039628840e78268804709b40038cad015201f4130802f006e056c6a2858d0b1e38ec719803b0346014401181bb04da001c24d83f10101008e1368007195a00dc6a2802f02b6163471d80510b0e15f401182610396011411486ab012101460a1814716f20cdc6a44045988a01140658bdc808b311465680e101ba0d140228b791446052404d8c791a92017c4fa8114808b351403e80611fa604ec7528214806f09b41308007195a02a4017815b0b1e38cc01d8ea919ce00a40d181bb0b22007425d8d4b05521944022402f84c209b40038cad0152072c01b8d45005e089c0288d49122205040708c4518f2026402bc45b068a0eb2028c3b9008b351c08c8bdd06fe3f3c622402f818e00bc6a483b91f4e351a017c02f03761ff201bccad027e05240a38b7901c202c2011c26d000e32b413081cb00ae00dc58f80a900460dfc0ab4023995a2c7c0548ab31562095c2c6858f1c7638cc01d81bb1152204c0d18023114635145bc82f1066e288433b8edf063d00ee7c3807f18f2018401cca2316f100de02b8261006b068c076402f829205040a38b7918f203846df8e14803301140174005800a006404e801900ee00140fa8ec10069006600280770256050c00c803583d209ca00ccea9000b01dc002801902563bda00cc029191e00140158cf900ee00d470680e719fa0d141ac80191a0500d601480051f022c340158cf900ee00d401b8137028631a467781570b1e38cc0a286cb126607ac67e8d9919e9006601a803b02a50016014800500ee050c677812b191e04dc01c4005805600a467c8f11161a01440028fdd003201d40038cdd03f637e47a482031e7e401467a8d0519fa127c35240058052323c0288cef000a00e66348127048e33a2002c0291e222c340e780050072382c66e85a9037a33a2028c02903da33747888b0d00ee052c6348e8700a203920a5c1cf0072281c0de802919d1049e01a8037024e33120a2c6c7028a1b9412e86fc828b1b1c12f82590e3104fe6a483bb195904ee58f82ef1a7d027e6878bcd1872337404f8a42826b0f5c509400d801a2102099c2510c8504be025812e8263059c0b4800e801b0034097c009107100360e1881b0fd60e3409687d71ff2095c42487c3035e1234025883d09ca14ec00682e90726143424880490f5e04bc2e08e57026220bc1e28469133a364c2f68625206220d4816829b04aa1fe2098c1af08e23d34260883507fa162c0df8200825f1f0c2468629112a20bc2388f4d098220d481f9090825b04bc096880a825f04bc3dc87c9101204c409984dd09b2200440381e10b4240a2099c7dd05322022098c7dd101209443d08009100a14ec024412f84c61264088412d8012201428c804b141904a6306866d0b7104966f08a0e82471d141a8400d801a0eca058c0b102ae163c719806110060c4c7fb411f85f602cc2f080bb122a24044a440818376126c6568b79163e056c070832500c2163c4018e33034602041158315018e351207ac19301e9035e20b80d6822314bc29d81039ed2040c31980090fa61394319883909b21f9c40286cb07260f840e183af102e0d1417481c50fee3b1c172895708d619a4330815d06de0dc42f486150bc637d426a833b0786283c1c788ed1b7a04442c689ff0bae0a9c18541038c6600243e98839100a205c41987e709b2040c12887ab01a605b4107818912a61efa081c83310721f4c14c87f10f7e1eac0b6818912a5014e4f4810300a6361208dc0870ef503e602b88da802300444b8895f12de046c4b3817310be11b407c411b92de11944af801112e203e66f6896281af3aa472840118fb6258c4b780d70c0a0ce44af896506a2182c33580f912da00444b581e11d6a259a07cc33906a2181c2fa808f069e2ce44c540d78756035c485896f12da13644b5845f12be03e430283390742373207cc96f09b2099c04280f912c9035e008900912d5000e0b381690006059c1a1816901ad02360468a371156289207bca3501ee286a089c49103b1042675a90a9145904165348a4d13ca28c45098d531509040e16482cb108901e625684b500f103ee42980b58206041407d80b50f350416428885d109a216c6f7884a81f703ec081c00910ad03ee428884f072a212c42d8e771c26216426e81e1016d03e685486690c3a17ac22f83970632373432384d51b6d03d601380f5041103de489895d15062a22062c8c309a6)))) (q (q (ReplayFast.packedGroup 6 0x1efc24c8102807300a4010887508d61fda01bc2630fa6395c3df4035804200a40e18033006e19a43308df5006a20ec3fb846b0cca369426a87e7049219d423c810304c61efc476812c806f008473f87f6806b00840148df51b22379429082470fcd00ce01380290042136426e809110560dec8148f550fee20ec2d788ac804f00a401080271022070c1ca87e7006620ec326807b09ba09440694033804e20440e1802100520e5401980911cee1fda019c53915420134281402f9d960082013c035011a00cc017809102c6008426c8029006e009c08680391cee1afc4d84039804227cc090807d0c0a11ac0928e7e806f008426c80290c0e182c6fa85f50c2219ac3098eb51da21af401b888902e6042201bc4d90672138c047836b069e15a41a983c1077e0afc07f908c806b00cc0a780351466279c01480211c26397426e8a7b02e6220201ac029004200d44ba80371bde27ca01bc029004200d44ba8604806b00cc0a78021099e136426e8091006e058c014814f004200e401d803504e6095c30b860b071611144ec8011124e19ec0b98876807700a40908011015a237201ccd97138601744e283db068500de26580290042133c4578661079e16fc3b68e0f115a132c28d848b04ae058c1398037117e021201bc02109b2024426e8217006e38844cc805d1ea900de010891904a202d2019c029004228940198339139e00dc53583a309d23694305866b0cf2145c75a851f14b205cc021825b131d00de01489cf144a0ce40468da50c1619ac0108e7f005e05da014c021146e00e450f8029012227ec0b589c6805300e449d8021102e00a40178a4f1306154c12880e308ca137441b8efc8053260c014803b006e293a01dc02f102d00a649d855304b200a201bc93b0072287c2789085006d00e60108983007200ec1288891102e006e1328163003500ee01c80370cc22a1c0e685c48073260c445837b149e24ec01083430516020c12880e3139a141201bc021079e271a019c8b50041002e005827c805f14e4078402991ee39ec5274027871e3dc417489f2804320e40108257134e009c526826504c22a3c48789590916148c33b802914f21e9c4f24029804209945478959004e095c130890f0916148c33b89a714d2293430b860b035e279485e84d50cea11bc0b988b2804300bc487883900520244013802112b203ac80e817b07562a140be831680370eac00d402f907200a4048802104ce03aa014c02100522a3c204802100522a3c5348a4d0c2e1794305883902c6009c4f28665021a04847cf807d051604d417a40298a723982013ca4d14d20e5c509402192b200845478a3114d227944d3825b14260e9c3398de91d062932010c8391462284c1328a69020a12547b48091149a0f5c2d3401b8042047429a86cb03be26bc1be83790035008e50280a717f60ee45d840218042054440781208043156c088800909321b2c0e187bf10661f4c21f817d1d5217246774007844a089c1148007001612d425c84ad0142379c03c81208017002c020401d8f62218c006400b8042002c00e80070272071c0904021800e002c00e8139034600840838261024205d405f80a500690086003800b003a051c136813904c2005c0e582570a0627140908035018201bc7ac82fb017602cc2f089af04a211b43c7899512e611344bf401d8016390413681cb0a0642cc00487248017009c00e81c7042e06ec003826d004600a425e800b16122d8c030807f0ac215d401d400b838e06ec713858f0ae6385c572858f1c6616342be807f0016018406d8ea9004100a6013801d038e085c011826d005200fc01780a91d522c44118806515c900be1368007005200fc0138023005e00da014ca23004e00740e382170376008c1368007005200bc5848c65019e3e1c71480da805300a457d8a9f1d522c42014ce270b1e38cc2c6857d00fe3e2400580db04623aa46354027803a071c0dd800704da008c5088c2315e602a40ab858f1c6601fc7c480611822288c5a7401d804609b401c80451862064c01480071846009c57980a9003a00cc5088157088e163c719857300a22d3c03088031fee0c4462d80c709763184162902f18a101465118c1120562e62022c0331d5100e60198ea9004601140c9819b007e00e4019802704da342458884bb1a0201445b48e2700c2163c7198fdb081e33da028c26d004601140c98033033634240d180b9045612c42548e74808b00e4019802704da008c02882311d522c44054804480a300e4013800704da008c5088051097a210a028c02304da288c11f85b50b6e15f42c880fd1b7a2bea01cc033000e09b4017800704da008c01c81931d52324a01cc00704da008c01bc065177100ce013800704da008c00b81cf043a087c13081e703da00e40288037005e00ca01bc4bd142200dc569802116d200740c9823f01ea16d42cc80df1b5e060c14f8b8080a328440284039800e09b401381ed039e008c508803900a3308c5a78af300c227fa01cc00704da009c0f684bd03ce098410f81cf0046284400b8039005e2c245b18ccb0fa62bd401dce17177100e61bb803715a600845b48b85003a1f4c0c985550646223201bc03313fe08c40308b10804f09b40118037004e073c0f381ed007200840038a1113fe017c8224027806e008c1368f81004e3aa401080a30076) (q (ReplayFast.packedGroup 6 0xbe00b88848057005c44b401b802e2912006c0b1002e00ac018846509ba006c01782fb132a003428886611b2200d2017c0370037006c01740378022000400b803d02da00240208039145600ac53884dd02ca007c48281af0d86005c0158a7108ca0f1401b4039802e00ac0208a7109ba00e473483c509e20ce432786671cfe004201ec0170056010453884dd1142094401e8a2b0f1e3724008403d802e01044508049171a1fd401e825714e209440d5802b08ca1374126810d20c2024a024c017008229c412881ab049600aa020c039002600ba01cc9470082004401c89368083005c4a440399bde24b2015c01701620bec35a8031016200ac01c401b802e006c4bf40398012001c139816702d20292015c017002200ac0b980bb05f6136412b803904c202cc28e811e807311b426c8761050e06544bf402b802e0bec4ca800102c605cc4508009000e136401540379b6e282201ac77f12e500c600b85e1005f02c417d40258a12022200ec01114360c4c51a802506ce0072012ca35004a0dac5488a1b0022002452a8d531512011404640258022286c1898a35003b004405e8a548023004400e801713d900460088017800200240b18265002d00460048011003a00040b1803113d61364003802502e621f4015c28704ae09ca012c01d1396277c01289c311c1009675a866908ca0f1400e8875136d007e003826100f606cc03580a2803b02c400e801f1246004449484df09b20094495825108da132448f4025803e24a400e892302e602bc34f864b123d007e008801304b613ac00e80b105f6020c128887902e6276c26e8465060a0e7c4d9401d8a3202c43c5401b913228f200cc0d520c1005e003803504f1003626f84e51239000e0b180018072006c3f68039003600240068017008a20fc26c80010f8a006440e82870f6205cc41883c508ca3ad433488750259000600d80390012005c022800d107e13640038001007600dc3d8828704ae39f41f94001801a00e400d881d0012005c0228001003a05cc03788310ff601f4232872905ce1adc33483fd0bc60bdc00f40018386003401c801b103a002400b8045107e13643ec85091dde000433486670cc219ac2cb85e30c22153c012810d07120e1c047836706861fec145846b05e60be4187807d0122000c0904025801a00e400d881d0012005c022883f1dde19845438df5080e3b2200bc01b0012001c01c800d002e007401d802d004a05cc034883107fa1ada012c017003a00ec003805b0f8a09a404e8525012e09e200dc009001a00d4036801b004a012400b82510f31006e004801b006a001c02f800d0fc6012435b89d307fa0a2c03c9048804b06bc004801b006a001c02f800d0092005c2c28251016e0f1409687a313aa3ad200dc009009600d400680591b4e04b41c9801b0f82206421680490f59006e004801b04ae00d400684d9004a076c14380490f51009600480ad006a369c096801b001a13640e1800700b601641c984e500561edc107801102fa095c003803500b60104143829900ca0094017906f1d520b741fe8c6b0b62109c7968b10805712141e384d90a1211ac76382e31ba219a4333862f06de0dc42f185eb0c2237c450782551cca02ac01581d1042502b60048035001a01646d3812d07261ecc3e5842d009203ea01cc0ad00721f2c00980b1103100e601c80ad016207dc006851904a202c42f381730fb2065405a87d5015e13642328d9b048e1d8205ac00d0026388434f882c8163002402540ad8fbe0034056879d08da37b409640ad801a05cc3f184651bda1f7201cc039001900ce0108037009e003c0d18032801b04bc006401b9ff2006a003c007003502a606b801a814f046c00d4025804a006a024c04900350296052801a8097012c00d40218042006a051cdf9003500c6018801a8143421c00d406b80d6006a04ec18500350266841801a81231e7c00d408f89ee006a046c4ff0035021607c801a809f013c00d40818cc6006a03fc4ab003501ee0fe801a80f3391400d4077883a006a03ac41f003501ce47a801a80d301a400d406f91e6006a036c849003501963f2801a80c318ec00d405f9e9a006a02ecea7003501666fd801a80af393c00d40519ca2006a026ce5b0035011e211801a808b14f400d40438926006a020c491003500fe247801a807711cc00d403788e2006a01ac53b003500ce261801a805f130400d402989a2030a013c50f04a5009629d8112801b1c34006402180b20092002c0051179006e0138033006a006c010817901221364132817b005e099c0148883126225dc35988e88053008404884d904ce00a401b884712121fc40424037805e00a401080370076144c3348661150e395c4c7855110cd00ee1d5802113260d9c01d889b04a2263a01dc02900420e5c172842d10ed00de0148021128626d407d401b806600d400d8026806b00cc01a853f02c6002a01ac02706f600dc01d83fd0052008401f8041008637b401a8a03126226c412d876c808705cc01740418052008450580471bd900fe0108543021d00ee1bd8504806f0dec5358a15004200a41a1828b13ce1a4423582f30bbe178c6fa8669024500d60148331004100ce0e185c9004200a40e18035006600dc41d80398b5a04b201bc7e7004200a428a86611bea19a40948e1d006e04b41a884d50072) (ReplayFast.packedGroup 5 0x1c012803b02ca05cc016816d0022007c235802b0106024c007803f20cd00ae004800b008a3ad4763807a801f06bc17386690cc2178c0528a870c460434090807d010e0be4007828b19010096004801b003a002c0228011014601bc017808309b23b1c12881ab026619a4086859f02c6048403e81c08037006c006839700220b94189836706860a2c17985df0bc637d4334890d1439006e013801d00ca1234018802b00d206bc0b9801b00220b8c0124031803a0194004800b008a007403684d900be0904034402780120984013401d8012007412b802782c6001c139401d8012001c4e1800d003a1db4008401d804e19cc2a580110012002c0228ec70e5200740b98a40804f0034290800900160114006907513fa23ac47240219d32418200ec9851126240447c40178012009c00b80850012009c00b8057003a01dc026805100420ac40208035002211bc01c83c700b211e40218049015600dc0d4817d0c4e0b8c1508aab0ab900860048047134500760048045002f005c736834500ea016402584e500a200d4013808f01120044237805d003a0124031802100720f1c0be84870b46113c6c98207040a18941f3803d080a16cc70e8235049e08e411e85d280430024054401d8012014401a801108de001c0138043003a0a2c019803900c200dc0108903001a0484050810d067e00c46e78664803b0024013805100f2001c1a1837d003a000404a90128067004402e8051006a11bc7368075006e412c2ef8051006a0044237833f00190086004816702d20084197803280eb014401a81ab00790176171803680a305cc013c00900b20234013803b000e005c00580450096136c0088467005a05b402884570366386c02482ab00720ffc30d903080a300240038027011a0044233800b008a012c26d800d002e026403e805100720ffc1e886210bca283c01b40518012029c0b68007007600b403a8131001e09cc0b2837d015a0d0c175805c8017000c0054017802e0032013c009006a02c4046804b000e11a402c8981007a00440188e7d05ce0144000803913860ffc013804881430e5c0184029899a00a2027c0cd1335007602780a0802f005c00e40ad802e09a2055c01701ed029600b80c48147005c4d4409d802e18fa04bc0171181024e00b88ba80c7005c0314091802e1e3a047c0170f29023600b8a808113005c3c94083802e25ea03dc01714fd01be00b8a1880db005c529406b802e0eb2034c0171311019600b88fc80bf005c49f405b802e280202cc01712b9012e00b8a908093005c4894041802e28d201ec017135500e600b8a88806f005c50d4035802e22e2018c01714a9))) (q (ReplayFast.packedGroup 4 0x2c001826f00aa003c003800d03de024400880e90966005e011805300e2296a002c0090016000c1308ea9001e01140ff82430bee0012008c0090192001c04f874113790016004800b04de0324022800f03fe09840098011000e00340488005013e0f7400b8021068226f413f872f04220c740bf8e06802f00240648007037600ec016809b137a08440bf87408027003c03540038012001c0018272801f0004004800b008a003c00d8013004e018c04b801d004a002400b800b001a0e6476f86770c2e182c0228029003e25a4466401f802e00442a3833b002e151c3d3833d0e2a007a012c017009e29f200fc0170916119c3d386750e26019a00ec017001a0e6401380630c2e17b42f2854f0c1600442a386650676002400883cd001601140dd8017012e2334245800d0626399412a8d9d07aa022c15e810102ae163c71985cf1c2a0a3c17a40138012003400b8399001601140088013003a2332009c009001a005c1cc81630016011433b86730bc637a4332810d024201f400f88b7002621a200fc009002e002c022800d08de283c46640138012005c00686731bd242f426a86770016011400980fb035610ac466401d8012005c244800b008a0c3428d84eb12b5006e004800f0016011404e400f803a006c02d8009003600740b1800b008a) (q (ReplayFast.packedGroup 2 0x1540088019081e335c75281ef002a048403f8016802b00241a1800b081e09bc00c805504c2004c003800d022e04740dc801505220a14040802300a6296a008c009000a0d0c005800304c23aa4009826f008a001c0dd803b005a05cc0b6801503e60a4c03984a70316004409e81430242042c44340118012) (ReplayFast.packedGroup 0 0x2002400180130016003c1378007001a098475480050686))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21781 : (runProg 6 (evenMask 217) (s21781,get4 s21781 0) p21781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h64 h78 h90 h92 h96 h103 h106 h110
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u74 := (R u106 (R u90 (R u78 Z485 78) 90) 106)
  have u14 := (R u78 Z652 78)
  have u26 := (R u90 Z1288 90)
  have u94 := (R u96 (R u90 (R u78 Z1538 78) 90) 96)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u78 Z2381 78) 106) 110)
  have u112 := (R u110 (R u106 (R u78 Z2387 78) 106) 110)
  have u102 := (R u110 (R u106 (R u78 Z2392 78) 106) 110)
  have u126 := (R u110 (R u106 (R u78 Z2393 78) 106) 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u106 (R u90 Z2982 90) 106) 121)
  have u89 := (R (R (R (R u90 (R Z1337 u74 74) 90) u92 92) u94 94) u122 122)
  have u82 := (R (R (R (R u90 (R Z1340 u74 74) 90) u92 92) u94 94) u122 122)
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u66 := (R u82 (R u68 (R u65 Z64 65) 68) 82)
  have u81 := (R u89 (R u82 (R u65 Z845 65) 82) 89)
  have u18 := (R u82 Z864 82)
  have u25 := (R u89 Z1235 89)
  have u91 := (R u121 (R u90 (R u89 Z1265 89) 90) 121)
  have u93 := (R u121 (R u90 (R u89 Z1268 89) 90) 121)
  have u73 := (R u121 (R u90 (R u89 Z1271 89) 90) 121)
  have good : Claims4 f s21781 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5006 u15 15) u103 103),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1181,(R (R Z5731 u103 103) u109 109),Z1181,Z1181⟩,⟨Z2671,(R (R Z7162 u64 64) u74 74),Z2671,Z2671⟩,Z3732⟩,⟨⟨(R Z250 u14 14),(R Z5142 u103 103),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u1 Z1663 1),(R Z5862 u126 126),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2810 53),(R Z7397 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R Z3926 u102 102)⟩,⟨⟨(R u4 Z564 4),(R Z5295 u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1984,(R Z6782 u92 92),Z1984,Z1984⟩,⟨(R (R (R Z3100 u92 92) u122 122) u123 123),(R Z7622 u64 64),(R (R (R Z3100 u92 92) u122 122) u123 123),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,(R (R Z4376 u93 93) u102 102)⟩,⟨⟨Z940,(R (R Z5561 u93 93) u109 109),Z940,Z940⟩,⟨(R u106 Z2282 106),(R Z7021 u64 64),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3425,(R Z7832 u64 64),Z3425,Z3425⟩,Z4700⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5037 u15 15) u112 112),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u96 Z1219 96),(R (R Z5794 u109 109) u126 126),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2699,Z7200,Z2699,Z2699⟩,Z3782⟩,⟨⟨(R u4 Z335 4),(R Z5177 u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1782,(R Z6305 u92 92),Z1782,Z1782⟩,⟨(R Z2880 u64 64),(R Z7433 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R (R Z4096 u15 15) u112 112)⟩,⟨⟨(R (R u78 (R Z699 u74 74) 78) u94 94),(R (R Z5445 u91 91) u102 102),(R (R u78 (R Z699 u74 74) 78) u94 94),(R (R u78 (R Z699 u74 74) 78) u94 94)⟩,⟨Z2046,(R Z6842 u94 94),Z2046,Z2046⟩,⟨(R Z3235 u64 64),(R Z7666 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩,(R (R Z4484 u102 102) u109 109)⟩,⟨⟨(R u68 Z1006 68),(R (R Z5579 u93 93) u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2412,(R (R Z7067 u64 64) u74 74),Z2412,Z2412⟩,Z3536,(R (R Z4910 u15 15) u103 103)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z5056 u15 15) u126 126),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1418 u26 26),(R Z5825 u109 109),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u53 Z2726 53),(R Z7243 u92 92),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3827⟩,⟨⟨(R u68 Z373 68),(R (R Z5220 u91 91) u126 126),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u4 Z1831 4),(R Z6561 u94 94),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2907,Z7469,Z2907,Z2907⟩,(R Z4183 u126 126)⟩,⟨⟨Z747,(R (R Z5488 u91 91) u112 112),Z747,Z747⟩,⟨(R u110 (R u106 Z2173 106) 110),(R Z6899 u74 74),(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨Z3317,(R (R Z7717 u64 64) u92 92),Z3317,Z3317⟩,(R Z4543 u103 103)⟩,⟨⟨(R Z1101 u18 18),(R Z5679 u102 102),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7105 u74 74),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3594,(R Z4934 u15 15)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5108 u93 93) u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1587 96),(R Z5843 u112 112),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R u53 Z2756 53),(R Z7292 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3873⟩,⟨⟨(R Z518 u15 15),(R Z5257 u102 102),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1871,(R Z6745 u74 74),Z1871,Z1871⟩,⟨(R u57 Z3001 57),(R Z7577 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩,Z4251⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z5523 u93 93) u102 102),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R (R Z2239 u105 105) u123 123),Z6944,(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩,⟨Z3375,(R Z7775 u64 64),Z3375,Z3375⟩,(R (R Z4641 u109 109) u126 126)⟩,⟨⟨Z1155,(R (R Z5700 u102 102) u126 126),Z1155,Z1155⟩,⟨Z2613,(R (R (R Z7136 u64 64) u74 74) u94 94),Z2613,Z2613⟩,Z3672,(R (R (R Z4972 u15 15) u93 93) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z5010 u15 15) u103 103) u126 126),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1186,(R (R Z5737 u103 103) u112 112),Z1186,Z1186⟩,⟨Z2678,(R (R Z7171 u64 64) u74 74),Z2678,Z2678⟩,Z3738⟩,⟨⟨(R (R Z277 u66 66) u102 102),Z5161,(R (R Z277 u66 66) u102 102),(R (R Z277 u66 66) u102 102)⟩,⟨(R (R Z1706 u105 105) u113 113),(R Z5868 u126 126),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨(R u53 Z2820 53),Z7416,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3962⟩,⟨⟨(R u68 Z590 68),Z5303,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1998,(R Z6792 u64 64),Z1998,Z1998⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7632 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩,(R (R Z4396 u93 93) u112 112)⟩,⟨⟨(R (R Z967 u81 81) u91 91),(R (R Z5565 u93 93) u109 109),(R (R Z967 u81 81) u91 91),(R (R Z967 u81 81) u91 91)⟩,⟨Z2313,(R Z7030 u64 64),Z2313,Z2313⟩,⟨Z3443,(R Z7841 u64 64),Z3443,Z3443⟩,(R Z4716 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5041 u15 15) u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u96 Z1228 96),(R (R Z5800 u112 112) u126 126),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2709,Z7221,Z2709,Z2709⟩,Z3789⟩,⟨⟨(R u4 Z345 4),(R Z5181 u126 126),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1799,(R Z6409 u94 94),Z1799,Z1799⟩,⟨Z2892,(R Z7441 u92 92),Z2892,Z2892⟩,(R Z4112 u15 15)⟩,⟨⟨Z735,(R (R Z5451 u91 91) u102 102),Z735,Z735⟩,⟨Z2055,Z6857,Z2055,Z2055⟩,⟨Z3247,Z7676,Z3247,Z3247⟩,(R Z4499 u102 102)⟩,⟨⟨(R u53 Z1027 53),(R Z5583 u93 93),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z2426 u15 15),(R (R Z7072 u74 74) u94 94),(R Z2426 u15 15),(R Z2426 u15 15)⟩,Z3546,(R Z4916 u15 15)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5071 u126 126),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1455,(R (R Z5830 u109 109) u126 126),Z1455,Z1455⟩,⟨(R u53 Z2731 53),Z7259,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3831⟩,⟨⟨Z384,(R (R Z5227 u93 93) u109 109),Z384,Z384⟩,⟨(R u4 Z1837 4),(R Z6713 u74 74),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2911,Z7477,Z2911,Z2911⟩,(R Z4196 u91 91)⟩,⟨⟨Z751,(R (R Z5493 u91 91) u112 112),Z751,Z751⟩,⟨Z2196,Z6911,Z2196,Z2196⟩,⟨Z3327,(R (R Z7731 u64 64) u92 92),Z3327,Z3327⟩,(R Z4552 u103 103)⟩,⟨⟨(R u82 Z1115 82),(R (R (R Z5685 u102 102) u109 109) u126 126),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7112 u74 74),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3613,(R (R (R Z4955 u15 15) u91 91) u103 103)⟩⟩,⟨⟨⟨(R u1 Z193 1),(R (R Z5113 u93 93) u126 126),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R (R Z1605 u91 91) u93 93),(R (R Z5848 u112 112) u126 126),(R (R Z1605 u91 91) u93 93),(R (R Z1605 u91 91) u93 93)⟩,⟨(R u53 Z2760 53),Z7329,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3877⟩,⟨⟨(R (R Z543 u73 73) u91 91),(R Z5264 u103 103),(R (R Z543 u73 73) u91 91),(R (R Z543 u73 73) u91 91)⟩,⟨(R u53 Z1885 53),Z6749,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z3011 57),(R Z7594 u94 94),(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R (R Z4324 u91 91) u102 102)⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R Z5527 u93 93) u102 102),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z2247,(R Z6970 u64 64),Z2247,Z2247⟩,⟨Z3384,(R Z7786 u64 64),Z3384,Z3384⟩,(R Z4660 u112 112)⟩,⟨⟨Z1161,(R (R Z5705 u102 102) u126 126),Z1161,Z1161⟩,⟨Z2639,(R Z7143 u74 74),Z2639,Z2639⟩,Z3682,(R (R Z4976 u15 15) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5025 u15 15),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1203 u32 32),(R Z5747 u103 103),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2690,(R Z7187 u64 64),Z2690,Z2690⟩,Z3756⟩,⟨⟨Z304,(R Z5168 u109 109),Z304,Z304⟩,⟨(R Z1738 u42 42),(R Z5872 u126 126),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u117 Z2834 117),Z7421,(R u117 Z2834 117),(R u117 Z2834 117)⟩,(R (R Z4061 u15 15) u91 91)⟩,⟨⟨Z619,(R Z5310 u126 126),Z619,Z619⟩,⟨Z2031,(R Z6817 u64 64),Z2031,Z2031⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7641 u92 92),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩,(R Z4411 u93 93)⟩,⟨⟨(R u4 Z976 4),(R (R Z5569 u93 93) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2320 u46 46),(R Z7041 u74 74),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3471,Z4728⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5046 u15 15),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1349,(R Z5812 u126 126),Z1349,Z1349⟩,⟨Z2715,(R Z7226 u64 64),Z2715,Z2715⟩,Z3801⟩,⟨⟨(R u4 Z352 4),Z5187,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1815,(R (R Z6529 u64 64) u92 92),Z1815,Z1815⟩,⟨Z2898,(R Z7448 u94 94),Z2898,Z2898⟩,Z4124⟩,⟨⟨Z739,(R (R Z5460 u91 91) u103 103),Z739,Z739⟩,⟨(R (R Z2079 u102 102) u103 103),(R Z6883 u64 64),(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R (R Z3260 u123 123) u125 125),Z7685,(R (R Z3260 u123 123) u125 125),(R (R Z3260 u123 123) u125 125)⟩,(R (R Z4508 u102 102) u126 126)⟩,⟨⟨(R u53 Z1043 53),(R (R Z5659 u102 102) u103 103),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R (R Z2450 u109 109) u112 112),(R Z7076 u74 74),(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,Z3577,(R Z4920 u15 15)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5094 u91 91) u109 109),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1509,(R (R Z5835 u109 109) u126 126),Z1509,Z1509⟩,⟨(R u117 Z2737 117),(R Z7271 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3840⟩,⟨⟨(R u1 Z405 1),(R Z5232 u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u68 Z1853 68),Z6725,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z2920 57),Z7486,(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z4220⟩,⟨⟨Z755,(R Z5498 u91 91),Z755,Z755⟩,⟨Z2212,Z6926,Z2212,Z2212⟩,⟨Z3341,(R (R Z7753 u64 64) u94 94),Z3341,Z3341⟩,Z4608⟩,⟨⟨Z1132,(R (R Z5690 u102 102) u112 112),Z1132,Z1132⟩,⟨(R Z2582 u18 18),(R (R Z7117 u64 64) u74 74),(R Z2582 u18 18),(R Z2582 u18 18)⟩,Z3635,(R (R Z4961 u15 15) u91 91)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5131 u102 102) u112 112),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 Z1652 96),(R (R Z5852 u112 112) u126 126),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u117 Z2780 117),Z7338,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3881⟩,⟨⟨(R u4 Z548 4),(R Z5277 u109 109),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1940,Z6762,Z1940,Z1940⟩,⟨(R u57 Z3015 57),Z7603,(R u57 Z3015 57),(R u57 Z3015 57)⟩,(R (R Z4344 u91 91) u112 112)⟩,⟨⟨(R u90 (R u82 Z905 82) 90),(R (R Z5531 u93 93) u102 102),(R u90 (R u82 Z905 82) 90),(R u90 (R u82 Z905 82) 90)⟩,⟨Z2261,Z6977,Z2261,Z2261⟩,⟨Z3412,(R Z7817 u64 64),Z3412,Z3412⟩,(R Z4672 u112 112)⟩,⟨⟨Z1165,(R (R Z5718 u103 103) u112 112),Z1165,Z1165⟩,⟨Z2658,(R Z7152 u74 74),Z2658,Z2658⟩,Z3692,(R (R Z4993 u15 15) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5033 u15 15) u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1212,(R Z5751 u103 103),Z1212,Z1212⟩,⟨Z2694,Z7194,Z2694,Z2694⟩,Z3763⟩,⟨⟨(R Z329 u103 103),(R Z5172 u112 112),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨(R (R Z1761 u66 66) u102 102),(R Z6145 u74 74),(R (R Z1761 u66 66) u102 102),(R (R Z1761 u66 66) u102 102)⟩,⟨(R u117 Z2847 117),Z7428,(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R (R Z4068 u15 15) u93 93)⟩,⟨⟨(R (R (R Z651 u73 73) u93 93) u109 109),(R (R Z5427 u91 91) u93 93),(R (R (R Z651 u73 73) u93 93) u109 109),(R (R (R Z651 u73 73) u93 93) u109 109)⟩,⟨Z2038,Z6827,Z2038,Z2038⟩,⟨Z3211,Z7654,Z3211,Z3211⟩,(R Z4419 u93 93)⟩,⟨⟨(R u4 Z989 4),(R Z5573 u93 93),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2404,(R (R Z7052 u64 64) u74 74),Z2404,Z2404⟩,Z3498,(R Z4904 u15 15)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z5052 u15 15) u126 126),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R Z1367 u25 25),(R (R Z5820 u109 109) u112 112),(R Z1367 u25 25),(R Z1367 u25 25)⟩,⟨(R u53 Z2721 53),Z7235,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3808⟩,⟨⟨(R u68 Z366 68),(R Z5192 u126 126),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u4 Z1822 4),(R Z6541 u94 94),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2903,Z7461,Z2903,Z2903⟩,(R Z4148 u103 103)⟩,⟨⟨Z743,(R (R Z5482 u91 91) u109 109),Z743,Z743⟩,⟨(R u57 Z2095 57),(R Z6892 u74 74),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u96 Z3297 96),(R (R (R Z7696 u64 64) u92 92) u94 94),(R u96 Z3297 96),(R u96 Z3297 96)⟩,(R (R Z4528 u103 103) u112 112)⟩,⟨⟨(R (R Z1070 u81 81) u93 93),(R Z5674 u102 102),(R (R Z1070 u81 81) u93 93),(R (R Z1070 u81 81) u93 93)⟩,⟨Z2461,(R (R Z7081 u64 64) u74 74),Z2461,Z2461⟩,Z3585,(R (R Z4926 u15 15) u103 103)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5099 u91 91),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1564,(R Z5839 u112 112),Z1564,Z1564⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),Z7281,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,Z3860⟩,⟨⟨Z493,(R (R Z5251 u102 102) u112 112),Z493,Z493⟩,⟨(R u68 Z1860 68),(R Z6736 u74 74),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z2947 57),Z7572,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4240⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z5504 u91 91) u126 126),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z2224,Z6938,Z2224,Z2224⟩,⟨Z3355,(R Z7760 u94 94),Z3355,Z3355⟩,(R (R Z4624 u109 109) u112 112)⟩,⟨⟨Z1141,(R Z5694 u102 102),Z1141,Z1141⟩,⟨(R u82 Z2599 82),(R (R Z7125 u74 74) u92 92),(R u82 Z2599 82),(R u82 Z2599 82)⟩,Z3644,(R (R Z4965 u15 15) u91 91)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z5135 u102 102),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 (R Z1656 u94 94) 96),(R Z5858 u126 126),(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨Z2806,(R (R Z7352 u64 64) u92 92),Z2806,Z2806⟩,Z3885⟩,⟨⟨(R u4 Z557 4),(R Z5289 u109 109),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1949 u46 46),(R Z6768 u92 92),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z3074 u64 64),Z7615,(R Z3074 u64 64),(R Z3074 u64 64)⟩,(R Z4359 u91 91)⟩,⟨⟨Z928,(R (R (R Z5540 u93 93) u103 103) u126 126),Z928,Z928⟩,⟨(R u106 Z2270 106),(R (R Z6991 u64 64) u92 92),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3418,(R Z7822 u64 64),Z3418,Z3418⟩,Z4684⟩,⟨⟨Z1176,(R (R Z5726 u103 103) u109 109),Z1176,Z1176⟩,⟨(R (R Z2663 u113 113) u123 123),(R (R Z7157 u64 64) u74 74),(R (R Z2663 u113 113) u123 123),(R (R Z2663 u113 113) u123 123)⟩,Z3726,(R (R (R Z5000 u15 15) u102 102) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5007 u15 15) u103 103),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1182,(R (R Z5734 u103 103) u112 112),Z1182,Z1182⟩,⟨Z2673,(R Z7164 u74 74),Z2673,Z2673⟩,Z3733⟩,⟨⟨(R Z254 u14 14),(R Z5144 u103 103),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u65 Z1689 65),Z5863,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2817 53),Z7411,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3938⟩,⟨⟨(R u4 Z566 4),(R (R Z5296 u112 112) u126 126),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1986,Z6785,Z1986,Z1986⟩,⟨(R (R (R Z3101 u92 92) u122 122) u123 123),Z7624,(R (R (R Z3101 u92 92) u122 122) u123 123),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,(R (R Z4380 u93 93) u103 103)⟩,⟨⟨Z942,(R (R Z5562 u93 93) u109 109),Z942,Z942⟩,⟨(R u106 Z2284 106),Z7024,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3427,Z7834,Z3427,Z3427⟩,(R Z4701 u126 126)⟩⟩,⟨⟨⟨Z88,(R (R Z5038 u15 15) u112 112),Z88,Z88⟩,⟨(R u96 Z1222 96),(R Z5795 u109 109),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2703,(R Z7201 u64 64),Z2703,Z2703⟩,Z3784⟩,⟨⟨(R u4 Z339 4),Z5178,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1787,(R Z6309 u94 94),Z1787,Z1787⟩,⟨(R Z2881 u64 64),(R Z7436 u92 92),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R Z4104 u15 15)⟩,⟨⟨Z732,(R (R (R Z5447 u91 91) u102 102) u112 112),Z732,Z732⟩,⟨Z2047,(R (R Z6847 u64 64) u94 94),Z2047,Z2047⟩,⟨Z3237,Z7667,Z3237,Z3237⟩,(R (R Z4488 u102 102) u112 112)⟩,⟨⟨(R u82 (R u68 Z1008 68) 82),(R Z5580 u93 93),(R u82 (R u68 Z1008 68) 82),(R u82 (R u68 Z1008 68) 82)⟩,⟨Z2413,(R Z7069 u74 74),Z2413,Z2413⟩,Z3538,(R (R Z4913 u15 15) u109 109)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z5061 u102 102),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1419 u32 32),(R (R Z5826 u109 109) u126 126),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u53 Z2727 53),(R Z7246 u92 92),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3828⟩,⟨⟨(R u68 Z377 68),(R Z5221 u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u4 Z1833 4),(R (R Z6565 u64 64) u94 94),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2908,(R Z7473 u64 64),Z2908,Z2908⟩,(R Z4184 u126 126)⟩,⟨⟨Z748,(R (R Z5490 u91 91) u112 112),Z748,Z748⟩,⟨(R (R u106 (R (R Z2186 u74 74) u105 105) 106) u122 122),(R (R Z6900 u64 64) u74 74),(R (R u106 (R (R Z2186 u74 74) u105 105) 106) u122 122),(R (R u106 (R (R Z2186 u74 74) u105 105) 106) u122 122)⟩,⟨Z3321,(R Z7720 u92 92),Z3321,Z3321⟩,(R Z4544 u103 103)⟩,⟨⟨(R u82 Z1103 82),(R (R (R Z5680 u102 102) u109 109) u112 112),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z7106 u64 64) u74 74),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3596,(R (R Z4935 u15 15) u126 126)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5109 u93 93),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 Z1588 96),(R Z5844 u112 112),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u53 Z2757 53),Z7295,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3874⟩,⟨⟨Z526,(R Z5259 u103 103),Z526,Z526⟩,⟨(R u53 Z1874 53),(R Z6746 u74 74),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z3002 57),(R Z7582 u92 92),(R u57 Z3002 57),(R u57 Z3002 57)⟩,Z4252⟩,⟨⟨(R u96 (R u78 Z787 78) 96),(R (R (R Z5524 u93 93) u102 102) u109 109),(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨(R Z2240 u123 123),(R Z6945 u64 64),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3376,(R Z7781 u64 64),Z3376,Z3376⟩,(R (R Z4644 u109 109) u126 126)⟩,⟨⟨Z1156,(R Z5702 u102 102),Z1156,Z1156⟩,⟨Z2623,(R Z7138 u74 74),Z2623,Z2623⟩,Z3675,(R (R Z4973 u15 15) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5011 u15 15) u103 103),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1189,(R Z5739 u103 103),Z1189,Z1189⟩,⟨Z2679,(R (R Z7172 u64 64) u74 74),Z2679,Z2679⟩,Z3739⟩,⟨⟨Z291,(R Z5163 u126 126),Z291,Z291⟩,⟨Z1712,(R Z5869 u126 126),Z1712,Z1712⟩,⟨(R u53 Z2821 53),Z7417,(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z3966 u126 126)⟩,⟨⟨(R (R Z595 u74 74) u92 92),(R Z5305 u126 126),(R (R Z595 u74 74) u92 92),(R (R Z595 u74 74) u92 92)⟩,⟨Z1999,Z6806,Z1999,Z1999⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7637 u92 92),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩,(R Z4401 u93 93)⟩,⟨⟨(R Z968 u91 91),(R (R Z5566 u93 93) u112 112),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z2316 u46 46),(R Z7035 u64 64),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3446,(R Z7842 u64 64),Z3446,Z3446⟩,Z4720⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5043 u15 15),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1231,(R Z5801 u112 112),Z1231,Z1231⟩,⟨Z2710,Z7222,Z2710,Z2710⟩,Z3793⟩,⟨⟨(R u4 Z346 4),Z5182,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1805,Z6423,Z1805,Z1805⟩,⟨Z2893,(R Z7442 u92 92),Z2893,Z2893⟩,(R (R Z4113 u15 15) u126 126)⟩,⟨⟨Z736,(R (R (R Z5452 u91 91) u102 102) u126 126),Z736,Z736⟩,⟨Z2056,(R Z6868 u64 64),Z2056,Z2056⟩,⟨Z3257,(R Z7677 u64 64),Z3257,Z3257⟩,(R Z4500 u102 102)⟩,⟨⟨(R u53 Z1032 53),(R (R Z5586 u93 93) u126 126),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2446,(R Z7073 u74 74),Z2446,Z2446⟩,Z3548,(R Z4917 u15 15)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5090 u91 91) u102 102),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1469 u25 25),(R Z5832 u109 109),(R Z1469 u25 25),(R Z1469 u25 25)⟩,⟨(R u53 Z2732 53),Z7263,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3833⟩,⟨⟨(R u1 Z389 1),(R (R Z5228 u93 93) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u4 Z1838 4),Z6716,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 Z2914 57),(R Z7478 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z4199 u93 93)⟩,⟨⟨Z752,(R Z5495 u91 91),Z752,Z752⟩,⟨Z2198,Z6914,Z2198,Z2198⟩,⟨Z3331,(R (R Z7732 u64 64) u92 92),Z3331,Z3331⟩,(R Z4592 u109 109)⟩,⟨⟨(R u82 Z1121 82),(R (R Z5686 u102 102) u109 109),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7113 u74 74),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3620,(R (R (R Z4958 u15 15) u91 91) u109 109)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5127 u102 102) u103 103),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 Z1640 96),(R Z5849 u112 112),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u53 Z2761 53),(R Z7331 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3878⟩,⟨⟨(R Z544 u91 91),(R Z5265 u103 103),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R (R (R Z1919 u102 102) u103 103) u109 109),Z6752,(R (R (R Z1919 u102 102) u103 103) u109 109),(R (R (R Z1919 u102 102) u103 103) u109 109)⟩,⟨(R u57 Z3012 57),(R (R Z7596 u64 64) u94 94),(R u57 Z3012 57),(R u57 Z3012 57)⟩,(R (R Z4328 u91 91) u103 103)⟩,⟨⟨(R (R Z833 u18 18) u25 25),(R (R Z5528 u93 93) u102 102),(R (R Z833 u18 18) u25 25),(R (R Z833 u18 18) u25 25)⟩,⟨Z2248,(R Z6971 u92 92),Z2248,Z2248⟩,⟨Z3385,(R Z7790 u64 64),Z3385,Z3385⟩,(R Z4663 u112 112)⟩,⟨⟨Z1162,(R Z5706 u102 102),Z1162,Z1162⟩,⟨Z2645,(R (R Z7144 u64 64) u74 74),Z2645,Z2645⟩,Z3684,(R (R (R Z4977 u15 15) u93 93) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5028 u15 15),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1207 u32 32),(R (R Z5748 u103 103) u126 126),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2691,Z7189,Z2691,Z2691⟩,Z3758⟩,⟨⟨(R Z306 u15 15),(R Z5169 u109 109),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u106 Z1740 106),(R Z5989 u94 94),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u117 Z2836 117),(R Z7422 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩,(R (R Z4064 u15 15) u91 91)⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z5312 u126 126),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z2032,(R Z6818 u92 92),Z2032,Z2032⟩,⟨(R Z3180 u64 64),(R (R Z7642 u64 64) u92 92),(R Z3180 u64 64),(R Z3180 u64 64)⟩,(R (R Z4413 u93 93) u126 126)⟩,⟨⟨(R u4 Z978 4),(R (R (R Z5570 u93 93) u112 112) u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2401,(R (R Z7042 u74 74) u92 92),Z2401,Z2401⟩,Z3472,(R Z4729 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5047 u15 15),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1358,Z5813,Z1358,Z1358⟩,⟨Z2716,(R Z7227 u92 92),Z2716,Z2716⟩,Z3803⟩,⟨⟨(R u4 Z353 4),(R Z5188 u126 126),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1816 u103 103),(R (R Z6531 u64 64) u92 92),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2899,(R Z7450 u94 94),Z2899,Z2899⟩,(R Z4141 u102 102)⟩,⟨⟨Z740,(R (R (R Z5462 u91 91) u103 103) u126 126),Z740,Z740⟩,⟨(R (R (R Z2080 u102 102) u103 103) u112 112),(R Z6886 u74 74),(R (R (R Z2080 u102 102) u103 103) u112 112),(R (R (R Z2080 u102 102) u103 103) u112 112)⟩,⟨(R Z3261 u125 125),(R Z7686 u64 64),(R Z3261 u125 125),(R Z3261 u125 125)⟩,(R Z4512 u102 102)⟩,⟨⟨(R u117 Z1053 117),(R (R Z5660 u102 102) u103 103),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R (R Z2451 u103 103) u109 109) u112 112),(R Z7077 u74 74),(R (R (R Z2451 u103 103) u109 109) u112 112),(R (R (R Z2451 u103 103) u109 109) u112 112)⟩,Z3579,(R (R Z4922 u15 15) u91 91)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5095 u91 91) u112 112),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R (R (R Z1521 u14 14) u26 26) u32 32),(R Z5836 u109 109),(R (R (R Z1521 u14 14) u26 26) u32 32),(R (R (R Z1521 u14 14) u26 26) u32 32)⟩,⟨(R u117 Z2740 117),Z7275,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3854⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z5233 u93 93) u126 126),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u68 Z1854 68),(R Z6730 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u57 Z2921 57),(R Z7487 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R Z4224 u109 109)⟩,⟨⟨Z756,(R Z5499 u91 91),Z756,Z756⟩,⟨Z2213,Z6933,Z2213,Z2213⟩,⟨Z3351,(R Z7754 u94 94),Z3351,Z3351⟩,Z4612⟩,⟨⟨Z1134,(R (R (R Z5691 u102 102) u112 112) u126 126),Z1134,Z1134⟩,⟨(R Z2583 u18 18),(R (R Z7121 u74 74) u92 92),(R Z2583 u18 18),(R Z2583 u18 18)⟩,Z3637,(R (R Z4962 u15 15) u91 91)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z5132 u102 102),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z5853,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨(R u117 Z2783 117),Z7341,(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3882⟩,⟨⟨(R u4 Z551 4),(R Z5283 u126 126),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1945 u46 46),(R Z6763 u64 64),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z3052,(R Z7604 u64 64),Z3052,Z3052⟩,(R Z4348 u91 91)⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R (R (R Z5535 u93 93) u103 103) u112 112),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R Z2264 u42 42),Z6980,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3413,Z7818,Z3413,Z3413⟩,Z4673⟩,⟨⟨Z1167,(R Z5721 u103 103),Z1167,Z1167⟩,⟨(R (R Z2660 u113 113) u123 123),(R Z7153 u74 74),(R (R Z2660 u113 113) u123 123),(R (R Z2660 u113 113) u123 123)⟩,Z3706,(R (R (R Z4995 u15 15) u102 102) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81),(R (R (R Z5034 u15 15) u109 109) u126 126),(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81),(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81)⟩,⟨(R u96 Z1213 96),(R (R Z5752 u103 103) u126 126),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2695,Z7196,Z2695,Z2695⟩,Z3776⟩,⟨⟨(R Z330 u103 103),(R Z5174 u112 112),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1765,(R Z6193 u94 94),Z1765,Z1765⟩,⟨Z2859,Z7429,Z2859,Z2859⟩,(R (R Z4076 u15 15) u102 102)⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R (R (R Z5429 u91 91) u93 93) u126 126),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨Z2039,(R Z6828 u64 64),Z2039,Z2039⟩,⟨(R Z3232 u64 64),Z7658,(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R Z4420 u93 93)⟩,⟨⟨(R u4 Z990 4),(R (R Z5575 u93 93) u126 126),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2406,(R Z7056 u74 74),Z2406,Z2406⟩,Z3501,(R (R Z4906 u15 15) u91 91)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z5053 u15 15),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1403,(R (R (R Z5821 u109 109) u112 112) u126 126),Z1403,Z1403⟩,⟨(R u53 Z2722 53),Z7236,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3809⟩,⟨⟨(R u68 Z367 68),(R (R Z5211 u91 91) u103 103),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u4 Z1825 4),(R Z6545 u94 94),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2904,Z7462,Z2904,Z2904⟩,Z4169⟩,⟨⟨Z744,(R (R Z5484 u91 91) u109 109),Z744,Z744⟩,⟨(R u57 Z2100 57),(R Z6893 u74 74),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u96 Z3299 96),(R Z7703 u92 92),(R u96 Z3299 96),(R u96 Z3299 96)⟩,(R Z4532 u103 103)⟩,⟨⟨Z1076,(R Z5676 u102 102),Z1076,Z1076⟩,⟨Z2463,(R (R Z7096 u74 74) u92 92),Z2463,Z2463⟩,Z3586,(R (R Z4930 u15 15) u112 112)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5100 u91 91) u126 126),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1566,(R Z5840 u112 112),Z1566,Z1566⟩,⟨Z2753,(R Z7282 u64 64),Z2753,Z2753⟩,Z3861⟩,⟨⟨(R Z514 u15 15),(R Z5252 u102 102),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u68 Z1862 68),(R (R Z6737 u74 74) u92 92),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 Z2948 57),Z7573,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4244⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R (R Z5506 u91 91) u126 126),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z2233,Z6940,Z2233,Z2233⟩,⟨Z3357,(R (R Z7762 u64 64) u94 94),Z3357,Z3357⟩,(R Z4628 u109 109)⟩,⟨⟨Z1143,(R Z5695 u102 102),Z1143,Z1143⟩,⟨(R u82 Z2602 82),(R (R Z7126 u74 74) u92 92),(R u82 Z2602 82),(R u82 Z2602 82)⟩,Z3647,(R (R (R Z4967 u15 15) u93 93) u102 102)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z5136 u102 102) u126 126),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 (R Z1657 u92 92) 96),Z5859,(R u96 (R Z1657 u92 92) 96),(R u96 (R Z1657 u92 92) 96)⟩,⟨(R u53 Z2807 53),(R (R Z7361 u64 64) u94 94),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3886⟩,⟨⟨(R u4 Z560 4),(R (R Z5290 u109 109) u126 126),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1950 u46 46),(R Z6778 u64 64),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z3075 u64 64),(R Z7617 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩,(R (R Z4364 u91 91) u126 126)⟩,⟨⟨Z932,(R (R Z5541 u93 93) u103 103),Z932,Z932⟩,⟨(R u106 Z2271 106),(R (R Z7000 u64 64) u94 94),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3420,Z7824,Z3420,Z3420⟩,(R Z4685 u126 126)⟩,⟨⟨Z1177,(R (R Z5728 u103 103) u109 109),Z1177,Z1177⟩,⟨(R (R Z2665 u113 113) u123 123),(R Z7158 u74 74),(R (R Z2665 u113 113) u123 123),(R (R Z2665 u113 113) u123 123)⟩,Z3727,(R (R Z5001 u15 15) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5008 u15 15) u103 103),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1183,(R (R Z5735 u103 103) u112 112),Z1183,Z1183⟩,⟨Z2674,(R Z7165 u74 74),Z2674,Z2674⟩,Z3735⟩,⟨⟨(R u78 Z262 78),(R Z5147 u103 103),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u65 Z1692 65),(R Z5864 u126 126),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2818 53),(R Z7412 u92 92),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3950⟩,⟨⟨(R u68 Z577 68),(R Z5297 u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1990,Z6787,Z1990,Z1990⟩,⟨(R (R (R Z3102 u92 92) u122 122) u123 123),Z7630,(R (R (R Z3102 u92 92) u122 122) u123 123),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,(R Z4388 u93 93)⟩,⟨⟨(R (R Z964 u81 81) u91 91),(R (R Z5563 u93 93) u109 109),(R (R Z964 u81 81) u91 91),(R (R Z964 u81 81) u91 91)⟩,⟨(R Z2293 u112 112),(R Z7026 u64 64),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3428,Z7835,Z3428,Z3428⟩,(R Z4704 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5039 u15 15) u112 112),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u96 Z1223 96),(R Z5798 u112 112),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2704,Z7215,Z2704,Z2704⟩,Z3786⟩,⟨⟨(R u4 Z340 4),Z5179,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1788,Z6313,Z1788,Z1788⟩,⟨(R Z2883 u64 64),(R Z7438 u92 92),(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R Z4107 u15 15)⟩,⟨⟨Z733,(R (R Z5448 u91 91) u102 102),Z733,Z733⟩,⟨Z2050,Z6850,Z2050,Z2050⟩,⟨Z3245,(R Z7672 u64 64),Z3245,Z3245⟩,(R Z4489 u102 102)⟩,⟨⟨(R u82 (R u68 Z1012 68) 82),(R Z5581 u93 93),(R u82 (R u68 Z1012 68) 82),(R u82 (R u68 Z1012 68) 82)⟩,⟨Z2415,(R Z7070 u74 74),Z2415,Z2415⟩,Z3539,(R (R Z4914 u15 15) u112 112)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z5067,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R (R Z1420 u26 26) u32 32),(R Z5827 u109 109),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R u53 Z2728 53),(R (R Z7247 u64 64) u92 92),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3829⟩,⟨⟨(R u68 Z378 68),(R (R Z5223 u93 93) u102 102),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u4 Z1834 4),Z6661,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2909,Z7474,Z2909,Z2909⟩,Z4188⟩,⟨⟨Z749,(R (R Z5491 u91 91) u112 112),Z749,Z749⟩,⟨Z2189,Z6902,Z2189,Z2189⟩,⟨Z3323,(R (R Z7722 u64 64) u92 92),Z3323,Z3323⟩,(R (R Z4545 u103 103) u126 126)⟩,⟨⟨(R u82 Z1108 82),(R (R Z5681 u102 102) u109 109),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7107 u74 74) u92 92),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3601,(R Z4936 u15 15)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z5110 u93 93),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u96 Z1589 96),(R (R Z5845 u112 112) u126 126),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u53 Z2758 53),(R Z7306 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3875⟩,⟨⟨(R (R Z540 u73 73) u91 91),(R (R Z5260 u103 103) u109 109),(R (R Z540 u73 73) u91 91),(R (R Z540 u73 73) u91 91)⟩,⟨(R u53 Z1877 53),(R (R Z6747 u64 64) u74 74),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u57 Z3003 57),(R Z7586 u92 92),(R u57 Z3003 57),(R u57 Z3003 57)⟩,(R (R Z4315 u91 91) u93 93)⟩,⟨⟨(R u96 Z790 96),(R (R (R Z5525 u93 93) u102 102) u112 112),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R (R Z2241 u105 105) u123 123),Z6964,(R (R Z2241 u105 105) u123 123),(R (R Z2241 u105 105) u123 123)⟩,⟨Z3380,Z7784,Z3380,Z3380⟩,(R Z4648 u109 109)⟩,⟨⟨Z1158,(R (R Z5703 u102 102) u126 126),Z1158,Z1158⟩,⟨Z2634,(R Z7139 u74 74),Z2634,Z2634⟩,Z3677,(R (R Z4974 u15 15) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5021 u15 15) u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1192,(R (R Z5741 u103 103) u126 126),Z1192,Z1192⟩,⟨Z2683,Z7176,Z2683,Z2683⟩,Z3741⟩,⟨⟨(R Z302 u15 15),(R (R Z5165 u109 109) u112 112),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R Z1734 u42 42),Z5870,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2822 53),Z7418,(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R Z4052 u15 15)⟩,⟨⟨Z599,Z5307,Z599,Z599⟩,⟨Z2001,Z6815,Z2001,Z2001⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7638 u92 92),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩,(R Z4403 u93 93)⟩,⟨⟨(R (R Z969 u81 81) u91 91),(R (R Z5567 u93 93) u112 112),(R (R Z969 u81 81) u91 91),(R (R Z969 u81 81) u91 91)⟩,⟨(R Z2318 u46 46),(R Z7036 u64 64),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3469,(R Z7847 u64 64),Z3469,Z3469⟩,(R Z4724 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5044 u15 15),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1346,Z5803,Z1346,Z1346⟩,⟨Z2713,Z7224,Z2713,Z2713⟩,Z3795⟩,⟨⟨(R u4 Z347 4),Z5183,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1813 u103 103),(R Z6453 u94 94),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2894,(R (R Z7443 u64 64) u92 92),Z2894,Z2894⟩,(R (R Z4116 u15 15) u126 126)⟩,⟨⟨Z737,(R (R (R Z5457 u91 91) u103 103) u112 112),Z737,Z737⟩,⟨(R (R (R Z2077 u102 102) u103 103) u112 112),Z6872,(R (R (R Z2077 u102 102) u103 103) u112 112),(R (R (R Z2077 u102 102) u103 103) u112 112)⟩,⟨(R (R Z3258 u123 123) u125 125),Z7680,(R (R Z3258 u123 123) u125 125),(R (R Z3258 u123 123) u125 125)⟩,(R Z4504 u102 102)⟩,⟨⟨(R u53 Z1036 53),(R (R (R Z5655 u102 102) u103 103) u109 109),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R (R (R Z2448 u103 103) u109 109) u112 112),(R Z7074 u74 74),(R (R (R Z2448 u103 103) u109 109) u112 112),(R (R (R Z2448 u103 103) u109 109) u112 112)⟩,Z3550,(R Z4918 u15 15)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5091 u91 91) u103 103),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1472 u25 25),(R (R Z5833 u109 109) u126 126),(R Z1472 u25 25),(R Z1472 u25 25)⟩,⟨(R u53 Z2735 53),(R Z7264 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3835⟩,⟨⟨(R u1 Z392 1),(R Z5230 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u68 Z1848 68),Z6719,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 Z2916 57),Z7481,(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z4200 u93 93)⟩,⟨⟨Z753,(R Z5496 u91 91),Z753,Z753⟩,⟨Z2207,Z6915,Z2207,Z2207⟩,⟨Z3335,(R (R Z7740 u64 64) u94 94),Z3335,Z3335⟩,(R Z4596 u112 112)⟩,⟨⟨(R Z1126 u94 94),(R (R Z5687 u102 102) u112 112),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2560,(R Z7115 u74 74),Z2560,Z2560⟩,Z3632,(R (R (R Z4959 u15 15) u91 91) u112 112)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z5129 u102 102),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 Z1641 96),(R (R Z5850 u112 112) u126 126),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u53 Z2762 53),(R Z7332 u92 92),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3879⟩,⟨⟨(R (R Z545 u73 73) u91 91),(R (R Z5266 u103 103) u126 126),(R (R Z545 u73 73) u91 91),(R (R Z545 u73 73) u91 91)⟩,⟨Z1928,Z6758,Z1928,Z1928⟩,⟨(R u57 Z3013 57),Z7599,(R u57 Z3013 57),(R u57 Z3013 57)⟩,(R Z4336 u91 91)⟩,⟨⟨(R u90 (R u82 Z901 82) 90),(R (R Z5529 u93 93) u102 102),(R u90 (R u82 Z901 82) 90),(R u90 (R u82 Z901 82) 90)⟩,⟨Z2249,Z6973,Z2249,Z2249⟩,⟨Z3386,(R Z7796 u64 64),Z3386,Z3386⟩,(R (R Z4665 u112 112) u126 126)⟩,⟨⟨Z1163,(R (R Z5707 u102 102) u126 126),Z1163,Z1163⟩,⟨Z2646,(R Z7149 u74 74),Z2646,Z2646⟩,Z3686,(R (R Z4978 u15 15) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5029 u15 15) u109 109) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1208 u32 32),(R Z5749 u103 103),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2692,Z7190,Z2692,Z2692⟩,Z3759⟩,⟨⟨Z315,(R (R Z5170 u109 109) u126 126),Z315,Z315⟩,⟨(R u106 Z1746 106),(R Z6061 u94 94),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2843 117),(R Z7423 u92 92),(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R (R Z4065 u15 15) u93 93)⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R (R Z5424 u91 91) u93 93) u112 112),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z2033,Z6820,Z2033,Z2033⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7650 u94 94),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩,(R (R Z4415 u93 93) u126 126)⟩,⟨⟨(R u4 Z980 4),(R (R Z5571 u93 93) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2402,(R Z7047 u74 74),Z2402,Z2402⟩,Z3479,(R Z4731 u126 126)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z5049 u15 15) u126 126),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R Z1363 u25 25),(R Z5816 u126 126),(R Z1363 u25 25),(R Z1363 u25 25)⟩,⟨Z2717,Z7232,Z2717,Z2717⟩,Z3805⟩,⟨⟨(R u68 Z361 68),Z5189,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1817 u103 103),(R Z6533 u94 94),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2900,(R (R Z7452 u64 64) u94 94),Z2900,Z2900⟩,(R Z4143 u102 102)⟩,⟨⟨Z741,(R Z5475 u91 91),Z741,Z741⟩,⟨(R (R Z2081 u103 103) u112 112),(R Z6889 u74 74),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R (R Z3263 u123 123) u125 125),(R Z7687 u64 64),(R (R Z3263 u123 123) u125 125),(R (R Z3263 u123 123) u125 125)⟩,(R Z4520 u103 103)⟩,⟨⟨(R u117 Z1059 117),(R (R (R Z5661 u102 102) u103 103) u126 126),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R (R Z2452 u103 103) u112 112),(R Z7079 u74 74),(R (R Z2452 u103 103) u112 112),(R (R Z2452 u103 103) u112 112)⟩,Z3581,(R (R Z4923 u15 15) u93 93)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5096 u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R (R (R Z1526 u14 14) u26 26) u32 32),(R (R Z5837 u109 109) u126 126),(R (R (R Z1526 u14 14) u26 26) u32 32),(R (R (R Z1526 u14 14) u26 26) u32 32)⟩,⟨(R u117 Z2741 117),(R Z7277 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3858⟩,⟨⟨(R (R (R Z465 u14 14) u26 26) u42 42),(R (R Z5247 u102 102) u103 103),(R (R (R Z465 u14 14) u26 26) u42 42),(R (R (R Z465 u14 14) u26 26) u42 42)⟩,⟨(R u68 Z1857 68),(R Z6731 u74 74),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u57 Z2926 57),(R Z7488 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z4228 u112 112)⟩,⟨⟨Z758,(R Z5502 u91 91),Z758,Z758⟩,⟨Z2220,Z6934,Z2220,Z2220⟩,⟨Z3352,(R Z7756 u94 94),Z3352,Z3352⟩,(R Z4616 u126 126)⟩,⟨⟨Z1135,(R (R Z5692 u102 102) u112 112),Z1135,Z1135⟩,⟨(R Z2584 u18 18),(R (R Z7122 u74 74) u92 92),(R Z2584 u18 18),(R Z2584 u18 18)⟩,Z3641,(R (R Z4963 u15 15) u91 91)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z5133 u102 102),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z5854,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨(R u117 Z2786 117),(R Z7342 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3883⟩,⟨⟨(R u4 Z554 4),(R (R Z5285 u109 109) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1946 u46 46),Z6766,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z3072,Z7609,Z3072,Z3072⟩,(R Z4352 u91 91)⟩,⟨⟨(R u82 (R (R Z913 u66 66) u81 81) 82),(R (R Z5537 u93 93) u103 103),(R u82 (R (R Z913 u66 66) u81 81) 82),(R u82 (R (R Z913 u66 66) u81 81) 82)⟩,⟨(R Z2266 u42 42),(R Z6981 u64 64),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3415,Z7820,Z3415,Z3415⟩,Z4676⟩,⟨⟨Z1172,(R Z5724 u103 103),Z1172,Z1172⟩,⟨(R (R Z2661 u113 113) u123 123),(R Z7155 u74 74),(R (R Z2661 u113 113) u123 123),(R (R Z2661 u113 113) u123 123)⟩,Z3719,(R (R Z4996 u15 15) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5035 u15 15) u109 109),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u96 Z1216 96),(R (R Z5789 u109 109) u112 112),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2697,Z7197,Z2697,Z2697⟩,Z3778⟩,⟨⟨(R Z332 u103 103),(R Z5175 u112 112),(R Z332 u103 103),(R Z332 u103 103)⟩,⟨Z1771,(R Z6253 u94 94),Z1771,Z1771⟩,⟨Z2872,Z7431,Z2872,Z2872⟩,(R (R Z4080 u15 15) u103 103)⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R (R Z5430 u91 91) u93 93),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨Z2041,(R Z6833 u92 92),Z2041,Z2041⟩,⟨(R Z3233 u64 64),(R Z7659 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R (R Z4472 u102 102) u103 103)⟩,⟨⟨(R u82 (R u68 Z999 68) 82),(R Z5577 u93 93),(R u82 (R u68 Z999 68) 82),(R u82 (R u68 Z999 68) 82)⟩,⟨Z2407,(R Z7062 u74 74),Z2407,Z2407⟩,Z3503,(R (R Z4907 u15 15) u93 93)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z5054 u15 15) u126 126),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1404,(R (R Z5822 u109 109) u112 112),Z1404,Z1404⟩,⟨(R u53 Z2724 53),(R Z7237 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3823⟩,⟨⟨(R u68 Z371 68),(R (R Z5215 u91 91) u112 112),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u4 Z1827 4),(R Z6549 u94 94),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2905,Z7466,Z2905,Z2905⟩,Z4173⟩,⟨⟨Z745,(R (R (R Z5486 u91 91) u109 109) u126 126),Z745,Z745⟩,⟨(R u57 Z2102 57),(R Z6895 u74 74),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u96 Z3308 96),(R (R Z7704 u64 64) u92 92),(R u96 Z3308 96),(R u96 Z3308 96)⟩,(R Z4536 u103 103)⟩,⟨⟨Z1090,(R Z5677 u102 102),Z1090,Z1090⟩,⟨Z2472,(R Z7098 u74 74),Z2472,Z2472⟩,Z3589,(R Z4932 u15 15)⟩⟩,⟨⟨⟨(R u68 (R Z174 u66 66) 68),(R Z5101 u91 91),(R u68 (R Z174 u66 66) 68),(R u68 (R Z174 u66 66) 68)⟩,⟨Z1568,(R (R Z5841 u112 112) u126 126),Z1568,Z1568⟩,⟨(R u53 Z2754 53),Z7290,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3866⟩,⟨⟨(R Z515 u15 15),(R Z5254 u102 102),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u68 Z1863 68),(R Z6740 u74 74),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 Z2951 57),Z7575,(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4245 u126 126)⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R Z5508 u91 91) u126 126),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R (R Z2236 u105 105) u123 123),Z6941,(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,⟨Z3359,(R (R Z7767 u64 64) u94 94),Z3359,Z3359⟩,(R Z4636 u109 109)⟩,⟨⟨Z1146,(R (R Z5696 u102 102) u126 126),Z1146,Z1146⟩,⟨(R u82 Z2605 82),(R (R (R Z7127 u64 64) u74 74) u92 92),(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3651,(R (R (R Z4968 u15 15) u93 93) u103 103)⟩⟩,⟨⟨⟨Z228,(R Z5137 u102 102),Z228,Z228⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),(R Z5860 u126 126),(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,⟨(R u53 Z2808 53),Z7385,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3902⟩,⟨⟨(R u4 Z561 4),(R Z5291 u109 109),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1981,Z6780,Z1981,Z1981⟩,⟨Z3095,Z7620,Z3095,Z3095⟩,(R Z4367 u91 91)⟩,⟨⟨Z935,(R Z5554 u93 93),Z935,Z935⟩,⟨(R u106 Z2272 106),Z7003,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3422,Z7825,Z3422,Z3422⟩,Z4696⟩,⟨⟨Z1179,(R (R Z5729 u103 103) u109 109),Z1179,Z1179⟩,⟨Z2666,(R Z7160 u74 74),Z2666,Z2666⟩,Z3729,(R (R (R Z5004 u15 15) u103 103) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5009 u15 15) u103 103),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1185,(R (R (R Z5736 u103 103) u112 112) u126 126),Z1185,Z1185⟩,⟨Z2677,(R (R Z7166 u64 64) u74 74),Z2677,Z2677⟩,Z3737⟩,⟨⟨(R u78 Z268 78),Z5159,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u65 Z1698 65),Z5865,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2819 53),Z7415,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3958⟩,⟨⟨(R u68 Z581 68),(R Z5301 u126 126),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1995,Z6791,Z1995,Z1995⟩,⟨(R (R Z3104 u92 92) u122 122),(R Z7631 u64 64),(R (R Z3104 u92 92) u122 122),(R (R Z3104 u92 92) u122 122)⟩,(R (R Z4392 u93 93) u109 109)⟩,⟨⟨(R Z966 u81 81),(R (R (R Z5564 u93 93) u109 109) u126 126),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2308,Z7028,Z2308,Z2308⟩,⟨Z3441,(R Z7836 u64 64),Z3441,Z3441⟩,Z4708⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z5040 u15 15) u112 112) u126 126),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u96 Z1226 96),(R Z5799 u112 112),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2705,Z7219,Z2705,Z2705⟩,Z3787⟩,⟨⟨(R u4 Z341 4),Z5180,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1789,(R Z6345 u64 64),Z1789,Z1789⟩,⟨Z2890,(R Z7439 u92 92),Z2890,Z2890⟩,(R Z4108 u15 15)⟩,⟨⟨Z734,(R (R Z5450 u91 91) u102 102),Z734,Z734⟩,⟨Z2053,(R Z6855 u64 64),Z2053,Z2053⟩,⟨Z3246,Z7675,Z3246,Z3246⟩,(R Z4491 u102 102)⟩,⟨⟨(R u68 Z1015 68),(R (R Z5582 u93 93) u126 126),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2418,(R (R Z7071 u74 74) u92 92),Z2418,Z2418⟩,Z3540,(R Z4915 u15 15)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z5069,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1450,(R Z5828 u109 109),Z1450,Z1450⟩,⟨(R u53 Z2729 53),(R (R Z7256 u64 64) u94 94),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3830⟩,⟨⟨(R u68 Z379 68),(R (R Z5224 u93 93) u103 103),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u4 Z1836 4),(R Z6669 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2910,Z7476,Z2910,Z2910⟩,(R Z4195 u91 91)⟩,⟨⟨Z750,(R (R (R Z5492 u91 91) u112 112) u126 126),Z750,Z750⟩,⟨Z2194,Z6905,Z2194,Z2194⟩,⟨Z3325,(R (R Z7726 u64 64) u92 92),Z3325,Z3325⟩,(R (R Z4548 u103 103) u126 126)⟩,⟨⟨(R u82 Z1114 82),(R (R Z5683 u102 102) u109 109),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7110 u74 74),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3603,(R (R (R Z4952 u15 15) u91 91) u93 93)⟩⟩,⟨⟨⟨(R u1 Z192 1),(R Z5111 u93 93),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1599,(R Z5847 u112 112),Z1599,Z1599⟩,⟨(R u53 Z2759 53),Z7320,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3876⟩,⟨⟨(R Z541 u73 73),(R (R Z5261 u103 103) u112 112),(R Z541 u73 73),(R Z541 u73 73)⟩,⟨(R u53 Z1879 53),Z6748,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z3010 57),(R (R Z7587 u64 64) u92 92),(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R (R Z4316 u91 91) u93 93)⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R (R Z5526 u93 93) u102 102),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z2242,Z6968,Z2242,Z2242⟩,⟨Z3382,Z7785,Z3382,Z3382⟩,(R Z4656 u112 112)⟩,⟨⟨Z1160,(R Z5704 u102 102),Z1160,Z1160⟩,⟨Z2635,(R Z7142 u74 74),Z2635,Z2635⟩,Z3680,(R (R Z4975 u15 15) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5022 u15 15) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1198,(R Z5743 u103 103),Z1198,Z1198⟩,⟨Z2684,Z7182,Z2684,Z2684⟩,Z3750⟩,⟨⟨(R Z303 u15 15),(R Z5166 u109 109),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R Z1736 u42 42),(R Z5871 u126 126),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2833 117),Z7420,(R u117 Z2833 117),(R u117 Z2833 117)⟩,(R Z4056 u15 15)⟩,⟨⟨Z618,(R Z5308 u126 126),Z618,Z618⟩,⟨Z2030,Z6816,Z2030,Z2030⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7640 u92 92),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩,(R Z4408 u93 93)⟩,⟨⟨Z970,(R (R Z5568 u93 93) u112 112),Z970,Z970⟩,⟨(R Z2319 u46 46),(R Z7038 u74 74),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3470,(R Z7852 u64 64),Z3470,Z3470⟩,Z4727⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5045 u15 15) u126 126),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1347,Z5811,Z1347,Z1347⟩,⟨Z2714,Z7225,Z2714,Z2714⟩,Z3799⟩,⟨⟨(R u4 Z351 4),(R Z5185 u126 126),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1814 u103 103),(R (R Z6493 u92 92) u94 94),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2895,(R Z7447 u94 94),Z2895,Z2895⟩,(R Z4120 u15 15)⟩,⟨⟨Z738,(R (R Z5458 u91 91) u103 103),Z738,Z738⟩,⟨(R (R (R Z2078 u102 102) u103 103) u112 112),(R Z6882 u64 64),(R (R (R Z2078 u102 102) u103 103) u112 112),(R (R (R Z2078 u102 102) u103 103) u112 112)⟩,⟨(R (R Z3259 u123 123) u125 125),(R Z7681 u64 64),(R (R Z3259 u123 123) u125 125),(R (R Z3259 u123 123) u125 125)⟩,(R (R Z4505 u102 102) u126 126)⟩,⟨⟨(R u53 Z1038 53),(R (R Z5657 u102 102) u103 103),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R (R Z2449 u103 103) u109 109) u112 112),(R Z7075 u74 74),(R (R (R Z2449 u103 103) u109 109) u112 112),(R (R (R Z2449 u103 103) u109 109) u112 112)⟩,Z3575,(R (R Z4919 u15 15) u126 126)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5093 u91 91),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1473 u25 25),(R Z5834 u109 109),(R Z1473 u25 25),(R Z1473 u25 25)⟩,⟨(R u53 Z2736 53),Z7269,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3837⟩,⟨⟨(R u1 Z398 1),(R Z5231 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u68 Z1851 68),(R Z6720 u92 92),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u57 Z2917 57),(R Z7482 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4212 u103 103)⟩,⟨⟨Z754,(R (R Z5497 u91 91) u126 126),Z754,Z754⟩,⟨Z2210,(R Z6916 u64 64),Z2210,Z2210⟩,⟨Z3337,(R (R Z7747 u64 64) u94 94),Z3337,Z3337⟩,Z4604⟩,⟨⟨Z1129,(R (R Z5689 u102 102) u112 112),Z1129,Z1129⟩,⟨Z2581,(R Z7116 u74 74),Z2581,Z2581⟩,Z3633,(R (R Z4960 u15 15) u91 91)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5130 u102 102) u109 109),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 Z1642 96),(R Z5851 u112 112),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u53 Z2763 53),Z7337,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3880⟩,⟨⟨Z546,(R Z5267 u103 103),Z546,Z546⟩,⟨Z1937,Z6761,Z1937,Z1937⟩,⟨(R u57 Z3014 57),Z7602,(R u57 Z3014 57),(R u57 Z3014 57)⟩,(R (R Z4340 u91 91) u109 109)⟩,⟨⟨(R u82 Z903 82),(R (R (R Z5530 u93 93) u102 102) u126 126),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z2259,Z6976,Z2259,Z2259⟩,⟨Z3390,(R Z7816 u64 64),Z3390,Z3390⟩,(R (R Z4668 u112 112) u126 126)⟩,⟨⟨Z1164,(R (R Z5717 u103 103) u109 109),Z1164,Z1164⟩,⟨Z2649,(R (R Z7151 u64 64) u74 74),Z2649,Z2649⟩,Z3690,(R (R (R Z4991 u15 15) u102 102) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5032 u15 15) u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u96 Z1210 96),(R (R Z5750 u103 103) u126 126),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2693,(R Z7191 u92 92),Z2693,Z2693⟩,Z3762⟩,⟨⟨Z328,(R Z5171 u109 109),Z328,Z328⟩,⟨(R u106 Z1752 106),(R (R Z6129 u74 74) u94 94),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u117 Z2845 117),Z7426,(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R (R Z4067 u15 15) u93 93)⟩,⟨⟨(R u78 Z627 78),(R (R Z5426 u91 91) u93 93),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z2035,Z6823,Z2035,Z2035⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z7651 u64 64) u94 94),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩,(R (R Z4416 u93 93) u126 126)⟩,⟨⟨(R u4 Z987 4),(R Z5572 u93 93),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2403,(R Z7051 u74 74),Z2403,Z2403⟩,Z3481,(R Z4732 u126 126)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z5051 u15 15),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R Z1364 u25 25),(R (R Z5819 u109 109) u112 112),(R Z1364 u25 25),(R Z1364 u25 25)⟩,⟨Z2718,Z7233,Z2718,Z2718⟩,Z3806⟩,⟨⟨(R u68 Z365 68),(R Z5190 u126 126),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1818,(R Z6537 u94 94),Z1818,Z1818⟩,⟨Z2901,(R Z7460 u64 64),Z2901,Z2901⟩,(R Z4144 u102 102)⟩,⟨⟨Z742,(R (R (R Z5481 u91 91) u109 109) u112 112),Z742,Z742⟩,⟨(R (R Z2082 u102 102) u112 112),(R (R Z6890 u74 74) u92 92),(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨Z3295,(R (R Z7691 u92 92) u94 94),Z3295,Z3295⟩,(R (R Z4524 u103 103) u109 109)⟩,⟨⟨(R u117 Z1065 117),(R (R Z5662 u102 102) u103 103),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2459,(R Z7080 u74 74),Z2459,Z2459⟩,Z3583,(R (R Z4925 u15 15) u102 102)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5098 u91 91),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1553,(R Z5838 u112 112),Z1553,Z1553⟩,⟨(R u117 Z2745 117),Z7280,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3859⟩,⟨⟨(R (R (R Z466 u14 14) u26 26) u42 42),(R Z5249 u102 102),(R (R (R Z466 u14 14) u26 26) u42 42),(R (R (R Z466 u14 14) u26 26) u42 42)⟩,⟨(R u68 Z1859 68),(R Z6733 u74 74),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 (R Z2929 u25 25) 57),(R Z7567 u92 92),(R u57 (R Z2929 u25 25) 57),(R u57 (R Z2929 u25 25) 57)⟩,Z4236⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z5503 u91 91),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z2222,(R Z6935 u92 92),Z2222,Z2222⟩,⟨Z3353,(R (R Z7758 u64 64) u94 94),Z3353,Z3353⟩,Z4620⟩,⟨⟨Z1137,(R Z5693 u102 102),Z1137,Z1137⟩,⟨(R Z2585 u18 18),(R (R Z7123 u74 74) u92 92),(R Z2585 u18 18),(R Z2585 u18 18)⟩,Z3642,(R (R (R Z4964 u15 15) u91 91) u126 126)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z5134 u102 102),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),Z5857,(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,⟨(R (R Z2805 u102 102) u126 126),(R Z7347 u92 92),(R (R Z2805 u102 102) u126 126),(R (R Z2805 u102 102) u126 126)⟩,Z3884⟩,⟨⟨(R u4 Z555 4),(R Z5288 u109 109),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1948 u46 46),Z6767,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z3073 u64 64),(R Z7611 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩,(R Z4356 u91 91)⟩,⟨⟨Z917,(R (R Z5538 u93 93) u103 103),Z917,Z917⟩,⟨(R Z2268 u42 42),(R Z6986 u92 92),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3417,Z7821,Z3417,Z3417⟩,Z4677⟩,⟨⟨Z1174,(R (R (R Z5725 u103 103) u109 109) u112 112),Z1174,Z1174⟩,⟨(R Z2662 u113 113),(R Z7156 u74 74),(R Z2662 u113 113),(R Z2662 u113 113)⟩,Z3725,(R (R Z4998 u15 15) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5036 u15 15) u112 112),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u96 Z1217 96),(R Z5792 u109 109),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2698,Z7199,Z2698,Z2698⟩,Z3780⟩,⟨⟨Z334,(R (R Z5176 u112 112) u126 126),Z334,Z334⟩,⟨Z1773,Z6301,Z1773,Z1773⟩,⟨Z2878,Z7432,Z2878,Z2878⟩,(R (R Z4092 u15 15) u109 109)⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R (R (R Z5443 u91 91) u102 102) u103 103),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨Z2044,(R (R Z6838 u64 64) u92 92),Z2044,Z2044⟩,⟨(R Z3234 u64 64),Z7661,(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R Z4480 u102 102)⟩,⟨⟨(R u68 Z1002 68),(R Z5578 u93 93),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2409,(R Z7066 u74 74),Z2409,Z2409⟩,Z3531,(R (R Z4909 u15 15) u102 102)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z5055 u15 15),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R (R Z1415 u26 26) u32 32),(R Z5824 u109 109),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R u53 Z2725 53),(R Z7242 u92 92),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3826⟩,⟨⟨(R u68 Z372 68),(R Z5218 u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u4 Z1828 4),(R Z6557 u94 94),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2906,Z7468,Z2906,Z2906⟩,(R Z4181 u126 126)⟩,⟨⟨Z746,(R (R Z5487 u91 91) u109 109),Z746,Z746⟩,⟨(R Z2105 u42 42),(R Z6898 u74 74),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R Z3311 u112 112) u126 126),(R (R Z7711 u64 64) u92 92),(R (R Z3311 u112 112) u126 126),(R (R Z3311 u112 112) u126 126)⟩,(R Z4540 u103 103)⟩,⟨⟨Z1091,(R (R Z5678 u102 102) u126 126),Z1091,Z1091⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7101 u74 74),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3591,(R Z4933 u15 15)⟩⟩,⟨⟨⟨Z175,(R (R Z5103 u93 93) u102 102),Z175,Z175⟩,⟨Z1571,(R Z5842 u112 112),Z1571,Z1571⟩,⟨(R u53 Z2755 53),(R Z7291 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3868⟩,⟨⟨Z517,(R (R Z5256 u102 102) u126 126),Z517,Z517⟩,⟨(R u68 Z1864 68),(R Z6742 u74 74),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z3000 57),Z7576,(R u57 Z3000 57),(R u57 Z3000 57)⟩,(R Z4248 u126 126)⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R (R Z5521 u93 93) u102 102) u103 103),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R (R Z2238 u105 105) u123 123),Z6943,(R (R Z2238 u105 105) u123 123),(R (R Z2238 u105 105) u123 123)⟩,⟨Z3373,(R (R Z7768 u64 64) u94 94),Z3373,Z3373⟩,(R Z4640 u109 109)⟩,⟨⟨Z1151,(R Z5697 u102 102),Z1151,Z1151⟩,⟨(R (R Z2607 u113 113) u122 122),(R (R Z7135 u74 74) u94 94),(R (R Z2607 u113 113) u122 122),(R (R Z2607 u113 113) u122 122)⟩,Z3671,(R (R (R Z4971 u15 15) u93 93) u109 109)⟩⟩,⟨⟨⟨(R Z249 u14 14),(R (R Z5140 u103 103) u109 109),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1659,Z5861,Z1659,Z1659⟩,⟨(R u53 Z2809 53),(R Z7387 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R Z3914 u91 91)⟩,⟨⟨(R u4 Z563 4),(R Z5294 u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1982,Z6781,Z1982,Z1982⟩,⟨(R (R Z3099 u122 122) u123 123),Z7621,(R (R Z3099 u122 122) u123 123),(R (R Z3099 u122 122) u123 123)⟩,(R Z4368 u91 91)⟩,⟨⟨Z938,(R (R (R Z5559 u93 93) u109 109) u112 112),Z938,Z938⟩,⟨Z2278,(R Z7008 u64 64),Z2278,Z2278⟩,⟨Z3424,(R Z7831 u64 64),Z3424,Z3424⟩,Z4699⟩,⟨⟨Z1180,(R (R (R Z5730 u103 103) u109 109) u126 126),Z1180,Z1180⟩,⟨Z2668,(R Z7161 u74 74),Z2668,Z2668⟩,Z3730,(R (R (R Z5005 u15 15) u103 103) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21781 ok21781)
