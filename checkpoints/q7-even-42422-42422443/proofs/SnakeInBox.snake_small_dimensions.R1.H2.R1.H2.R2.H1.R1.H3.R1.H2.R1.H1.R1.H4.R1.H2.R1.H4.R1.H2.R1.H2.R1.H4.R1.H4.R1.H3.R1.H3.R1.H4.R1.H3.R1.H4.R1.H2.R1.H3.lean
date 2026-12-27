import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1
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
private def s32289 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326221) (lf 8117540254620284813338) (lf 90117)) (node (lf 127005875314855) (lf 1135019265209892940) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412670172895966150788) (lf 9298194941127789690934) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 59930430971941) (lf 1022421580829409328) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 1812045835) (lf 3162439) (lf 8560118003799113007142) (lf 1812045835)) (node (lf 62125695688749) (lf 7084369473998944649260) (lf 62125695688749) (lf 62125695688749)) (node (lf 8707854107422429315212) (lf 8855419045659984740416) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 109412288176133264657432618) (lf 8117243009348296425484) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10182981044251920580612) (lf 3375481) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076653869361651925158) (lf 981886979388424238) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510599237781) (lf 9298185951520720978006) (lf 121510599237781) (lf 121510599237781)) (node (lf 8892402629997261095088) (lf 8117288046444081840142) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1220749) (lf 864790093561856052) (lf 1220749) (lf 1220749)) (node (lf 4228341815) (lf 9371864822732938641460) (lf 4228341815) (lf 4228341815)) (node (lf 68725718605909) (lf 1022413882368851988) (lf 68725718605909) (lf 68725718605909)) (node (lf 974905) (lf 7231844335302459260950) (lf 974905) (lf 974905)))) (node (node (node (lf 1597575) (lf 3195173) (lf 7231952427191074488352) (lf 1597575)) (node (lf 7046832169) (lf 1144030862645379156) (lf 7046832169) (lf 7046832169)) (node (lf 7047028807) (lf 8486421110491804434490) (lf 7047028807) (lf 7047028807)) (node (lf 65428391796839) (lf 990893081346408504) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 11610988683) (lf 3473749) (lf 8117504237917893689392) (lf 11610988683)) (node (lf 1080969475564863656) (lf 9298023798844391161900) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1071978771065159822) (lf 8855392030659290234956) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7584194661) (lf 7231916387398939181068) (lf 7584194661) (lf 7584194661))) (node (node (lf 963853893275631750) (lf 3441023) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101717107974313) (lf 1144026463994478638) (lf 101717107974313) (lf 101717107974313)) (node (lf 52232641372183) (lf 8855473108646722584676) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056439) (lf 8117450176030667472910) (lf 2056439) (lf 2056439))) (node (node (lf 4228079639) (lf 981884783251111990) (lf 4228079639) (lf 4228079639)) (node (lf 139650863194298) (lf 9298185932829023305780) (lf 139650863194298) (lf 139650863194298)) (node (lf 1810645) (lf 1022431474689376278) (lf 1810645) (lf 1810645)) (node (lf 2089211) (lf 8560081966206000955414) (lf 2089211) (lf 2089211)))) (node (node (node (lf 122887) (lf 3522863) (lf 8117504229121800667168) (lf 122887)) (node (lf 3959808043) (lf 1035953267547095140) (lf 3959808043) (lf 3959808043)) (node (lf 15638143177) (lf 8855419042361449857082) (lf 15638143177) (lf 15638143177)) (node (lf 62129454243941) (lf 1022439174492110918) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 3288604689) (lf 3490139) (lf 8191237175415384080440) (lf 3288604689)) (node (lf 12282388627) (lf 9371909854331165917228) (lf 12282388627) (lf 12282388627)) (node (lf 16174948553) (lf 8855473095452583051340) (lf 16174948553) (lf 16174948553)) (node (lf 16980484301) (lf 6051198666989325418510) (lf 16980484301) (lf 16980484301))) (node (node (lf 10805780631) (lf 1026915279751708677) (lf 10805780631) (lf 10805780631)) (node (lf 12819325083) (lf 1144046255204073518) (lf 12819325083) (lf 12819325083)) (node (lf 9076798002144061571222) (lf 1022407284762116108) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389566565) (lf 6493992585651732906004) (lf 8389566565) (lf 8389566565))) (node (node (lf 2617548835) (lf 1080966174076698682) (lf 2617548835) (lf 2617548835)) (node (lf 106115691389105) (lf 7896071254737473241142) (lf 106115691389105) (lf 106115691389105)) (node (lf 1827031) (lf 1022407286104293408) (lf 1827031) (lf 1827031)) (node (lf 1148555360443547838) (lf 8191246163922941165590) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1253511) (lf 3309881) (lf 8191183121224739258404) (lf 1253511)) (node (lf 11879686285) (lf 1135039055815114759) (lf 11879686285) (lf 11879686285)) (node (lf 51132458688525) (lf 8412634137495366893632) (lf 51132458688525) (lf 51132458688525)) (node (lf 1080992019110461608) (lf 6493893502061884063756) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 3422724115) (lf 3539303) (lf 8560181070686570725444) (lf 3422724115)) (node (lf 34638307581975) (lf 864790088797028398) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698569875) (lf 8486529211176512684116) (lf 14698569875) (lf 14698569875)) (node (lf 1974385) (lf 8559964868217642598414) (lf 1974385) (lf 1974385))) (node (node (lf 14698373275) (lf 105562176487470) (lf 14698373275) (lf 14698373275)) (node (lf 1482925) (lf 8043618184630142189620) (lf 1482925) (lf 1482925)) (node (lf 52232909905947) (lf 1022408384407977998) (lf 52232909905947) (lf 52232909905947)) (node (lf 974935) (lf 8117540251321749930004) (lf 974935) (lf 974935))) (node (node (lf 99517145063587) (lf 1026926277217255488) (lf 99517145063587) (lf 99517145063587)) (node (lf 8338874188302428700867) (lf 8855392018564662329398) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 122060556402896) (lf 1022424878559035428) (lf 122060556402896) (lf 122060556402896)) (node (lf 3227907) (lf 8191075029336124031002) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 155659) (lf 3277077) (lf 6493992592248802672672) (lf 155659)) (node (lf 8486322021408760414342) (lf 1144026464598868044) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12027736542807803314182) (lf 9372080996614564446262) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 107598678076771388835266596) (lf 972874283179769904) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 11476770955) (lf 3375437) (lf 8560289140584953397286) (lf 11476770955)) (node (lf 35737416605713) (lf 9371765739143089799212) (lf 35737416605713) (lf 35737416605713)) (node (lf 14027415695) (lf 8855464081656258527296) (lf 14027415695) (lf 14027415695)) (node (lf 1941707) (lf 7305604284502109274124) (lf 1941707) (lf 1941707))) (node (node (lf 14295408787) (lf 3187075) (lf 14295408787) (lf 14295408787)) (node (lf 9076653868811560468630) (lf 1144016568389681198) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002018649834406084) (lf 9298239994716249522262) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 958547) (lf 8117360104038119899150) (lf 958547) (lf 958547))) (node (node (lf 990879889287708812) (lf 1026919680013271092) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 8523341883) (lf 8486457135990288580660) (lf 8523341883) (lf 8523341883)) (node (lf 1567320846287716436) (lf 1022431474555158548) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 958553) (lf 8117288050842128351254) (lf 958553) (lf 958553)))) (node (node (node (lf 1335443) (lf 3162407) (lf 7231979448788838760480) (lf 1335443)) (node (lf 12416524455) (lf 1080981567239487574) (lf 12416524455) (lf 12416524455)) (node (lf 5973352521) (lf 7896161328929044070458) (lf 5973352521) (lf 5973352521)) (node (lf 57731273252903) (lf 1022431477373730878) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7527046280383705464964) (lf 3424599) (lf 8560262124484747264048) (lf 7527046280383705464964)) (node (lf 8855301943827363070096) (lf 8043699245025388494892) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 62127843418185) (lf 8412679180088710447180) (lf 62127843418185) (lf 62127843418185)) (node (lf 7315693645) (lf 8560081960708442816524) (lf 7315693645) (lf 7315693645))) (node (node (lf 1253401) (lf 3309953) (lf 1253401) (lf 1253401)) (node (lf 106115288703129) (lf 1144030862041055278) (lf 106115288703129) (lf 106115288703129)) (node (lf 103367511432038389123694614) (lf 9372026978707803340900) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056419) (lf 8191327224318187470862) (lf 2056419) (lf 2056419))) (node (node (lf 6375858203) (lf 1080963975053443126) (lf 6375858203) (lf 6375858203)) (node (lf 35738356228145) (lf 9371981916323250487348) (lf 35738356228145) (lf 35738356228145)) (node (lf 139103053717709) (lf 1022439171270885398) (lf 139103053717709) (lf 139103053717709)) (node (lf 8389566557) (lf 7969822184643240591382) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 1171591) (lf 3375413) (lf 8560262115688654241824) (lf 1171591)) (node (lf 12550774955) (lf 1080989263955099748) (lf 12550774955) (lf 12550774955)) (node (lf 1679563) (lf 8855464078357723643962) (lf 1679563) (lf 1679563)) (node (lf 7584161893) (lf 1022439175163199568) (lf 7584161893) (lf 7584161893))) (node (node (lf 10805715087) (lf 3318163) (lf 8191291218610912624696) (lf 10805715087)) (node (lf 11363716797751741530132) (lf 9371927868729675431980) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 6107603027) (lf 9372026965513663807564) (lf 6107603027) (lf 6107603027)) (node (lf 7584211047) (lf 5682272792713718054926) (lf 7584211047) (lf 7584211047))) (node (node (lf 14563877013) (lf 1080958477495304236) (lf 14563877013) (lf 14563877013)) (node (lf 1581243) (lf 7822239241346715402292) (lf 1581243) (lf 1581243)) (node (lf 1777753) (lf 1022424876948422668) (lf 1777753) (lf 1777753)) (node (lf 7852564533) (lf 7305703368091958116372) (lf 7852564533) (lf 7852564533))) (node (node (lf 11476967587) (lf 1144016568389681157) (lf 11476967587) (lf 11476967587)) (node (lf 12953526433) (lf 9298023804341949300790) (lf 12953526433) (lf 12953526433)) (node (lf 17114587355) (lf 1022418281220735008) (lf 17114587355) (lf 17114587355)) (node (lf 8523849841) (lf 8560226081394077073430) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 1253509) (lf 3473723) (lf 8117504231320823922724) (lf 1253509)) (node (lf 8707655931444491223180) (lf 1144046255204073479) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 51132458639373) (lf 8043735284817523802176) (lf 51132458639373) (lf 51132458639373)) (node (lf 1080992018976014504) (lf 6051198665889813790732) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 12013707411) (lf 3457387) (lf 8560289163674697580624) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 1144013269854748718) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51132995625029) (lf 8855473099850629562452) (lf 51132995625029) (lf 51132995625029)) (node (lf 7584161841) (lf 7010456380421731205134) (lf 7584161841) (lf 7584161841))) (node (node (lf 1319067) (lf 126452897726510) (lf 1319067) (lf 1319067)) (node (lf 1564735) (lf 9371783757939645825076) (lf 1564735) (lf 1564735)) (node (lf 104576584816600607743361050) (lf 1022424877082640398) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8523800631) (lf 6493947550754970746902) (lf 8523800631) (lf 8523800631))) (node (node (lf 6641602578041397330052) (lf 1080969472745799744) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 55530505183301) (lf 8855401025763917086774) (lf 55530505183301) (lf 55530505183301)) (node (lf 122060287901856) (lf 1044959919126413348) (lf 122060287901856) (lf 122060287901856)) (node (lf 3547567) (lf 8191147086930162090010) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548899) (lf 3211543) (lf 6789149504627947126816) (lf 548899)) (node (lf 2751782949) (lf 1035944471454072916) (lf 2751782949) (lf 2751782949)) (node (lf 15503794375) (lf 8412580091001303466042) (lf 15503794375) (lf 15503794375)) (node (lf 128108474179749) (lf 1044959919931719728) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 13624270987) (lf 3178833) (lf 7969822198936891752496) (lf 13624270987)) (node (lf 91882494649641645491159056) (lf 9297996777246626889772) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14966988943) (lf 9298194946625347829824) (lf 14966988943) (lf 14966988943)) (node (lf 1958091) (lf 7231844329804901122060) (lf 1958091) (lf 1958091))) (node (node (lf 7822230218758660702340) (lf 3416479) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362543159) (lf 981890277923356718) (lf 4362543159) (lf 4362543159)) (node (lf 9003002017000365523092) (lf 9298185953719744233562) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 811059) (lf 8117396132835138928654) (lf 811059) (lf 811059))) (node (node (lf 6375612443) (lf 1144013269854748677) (lf 6375612443) (lf 6375612443)) (node (lf 8523341871) (lf 8486466143189543338036) (lf 8523341871) (lf 8523341871)) (node (lf 16980353243) (lf 1022401787874983958) (lf 16980353243) (lf 16980353243)) (node (lf 729145) (lf 6789149499130388987926) (lf 729145) (lf 729145)))) (node (node (node (lf 106501) (lf 3162411) (lf 8191210140623480274976) (lf 106501)) (node (lf 15637749925) (lf 1135024762902249558) (lf 15637749925) (lf 15637749925)) (node (lf 14027399367) (lf 9298113878533520130106) (lf 14027399367) (lf 14027399367)) (node (lf 135805324288167) (lf 1022431477776384068) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1187857) (lf 3178841) (lf 7674701319752812838968) (lf 1187857)) (node (lf 3557187619) (lf 8043735273822407524396) (lf 3557187619) (lf 3557187619)) (node (lf 1712333) (lf 9371909871923351961676) (lf 1712333) (lf 1712333)) (node (lf 7315497005) (lf 8117396131735627300876) (lf 7315497005) (lf 7315497005))) (node (node (lf 5972893719) (lf 837764097616855084) (lf 5972893719) (lf 5972893719)) (node (lf 864792845495894168) (lf 1135026961187029038) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 135804250415303) (lf 9372081023002843512934) (lf 135804250415303) (lf 135804250415303)) (node (lf 1859763) (lf 6493929535256949604372) (lf 1859763) (lf 1859763))) (node (node (lf 6375858191) (lf 1135007170716205110) (lf 6375858191) (lf 6375858191)) (node (lf 35737953509409) (lf 7084387493895012302902) (lf 35737953509409) (lf 35737953509409)) (node (lf 1826911) (lf 1022407285701640218) (lf 1826911) (lf 1826911)) (node (lf 8523735103) (lf 7674701301061115166742) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 335879) (lf 3522869) (lf 6789149506826970382372) (lf 335879)) (node (lf 24741897609229) (lf 1144039658738401380) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663171) (lf 9298194943326812946490) (lf 1663171) (lf 1663171)) (node (lf 7047258153) (lf 1022439175700070488) (lf 7047258153) (lf 7047258153))) (node (node (lf 11879456909) (lf 3424613) (lf 8560262128882793775160) (lf 11879456909)) (node (lf 12416622741) (lf 9371972904725949218860) (lf 12416622741) (lf 12416622741)) (node (lf 14430150867) (lf 8486466160781729382484) (lf 14430150867) (lf 14430150867)) (node (lf 7449927727) (lf 6789077437138304417806) (lf 7449927727) (lf 7449927727))) (node (node (lf 1269787) (lf 1144008871808172037) (lf 1269787) (lf 1269787)) (node (lf 16980074677) (lf 8486322028001467220020) (lf 16980074677) (lf 16980074677)) (node (lf 14564384969) (lf 1022438071088152588) (lf 14564384969) (lf 14564384969)) (node (lf 16980549813) (lf 8191147083631627206676) (lf 16980549813) (lf 16980549813))) (node (node (lf 1351717) (lf 918839886025949248) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 8043699250522946633782) (lf 1597507) (lf 1597507)) (node (lf 14967087265) (lf 1022431475360464928) (lf 14967087265) (lf 14967087265)) (node (lf 8523751489) (lf 8191345243114743496726) (lf 8523751489) (lf 8523751489)))) (node (node (node (lf 1384593) (lf 3473729) (lf 6789194543922755797030) (lf 1384593)) (node (lf 61027123601455) (lf 1144052852877934716) (lf 61027123601455) (lf 61027123601455)) (node (lf 121510062301381) (lf 9371900858127027437632) (lf 121510062301381) (lf 121510062301381)) (node (lf 892971) (lf 8117234002149041668108) (lf 892971) (lf 892971))) (node (node (lf 14161207443) (lf 3482023) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091735) (lf 1026920777309929518) (lf 105015777091735) (lf 105015777091735)) (node (lf 48933972254741) (lf 9372026969911710318676) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192074417) (lf 8191048001141289992206) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14832328845) (lf 138547391594542) (lf 14832328845) (lf 14832328845)) (node (lf 69823350956091) (lf 8043645206227906461748) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610245001371) (lf 1022438071222370318) (lf 122610245001371) (lf 122610245001371)) (node (lf 17114783975) (lf 7674539171474529533974) (lf 17114783975) (lf 17114783975))) (node (node (lf 8412526040113757855876) (lf 1144019866924613639) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 97926681115941660810297348) (lf 8855419040162426601526) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843875) (lf 1022424878693253158) (lf 843875) (lf 843875)) (node (lf 3227913) (lf 8191183115727181119514) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335429) (lf 3293473) (lf 7674638256163890004000) (lf 1335429)) (node (lf 3288670245) (lf 1135023663390621780) (lf 3288670245) (lf 3288670245)) (node (lf 8486466154191170060422) (lf 9371810782835944980538) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8707908163813707907236) (lf 1022431476971077688) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 9887652990688889487364) (lf 3342673) (lf 7674728336952530599984) (lf 9887652990688889487364)) (node (lf 132503030833297) (lf 7896071249239915102252) (lf 132503030833297) (lf 132503030833297)) (node (lf 16040648847) (lf 9372081002112122585152) (lf 16040648847) (lf 16040648847)) (node (lf 2056363) (lf 7231862344203410636812) (lf 2056363) (lf 2056363))) (node (node (lf 84023517546404981246148614) (lf 3539325) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825639465) (lf 1144019866924613678) (lf 3825639465) (lf 3825639465)) (node (lf 52232775720983) (lf 9371981937213971415130) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056437) (lf 8117423154432903200782) (lf 2056437) (lf 2056437))) (node (node (lf 4228128783) (lf 837769595174993974) (lf 4228128783) (lf 4228128783)) (node (lf 140200551866551) (lf 8855419039062914973748) (lf 140200551866551) (lf 140200551866551)) (node (lf 14832853197) (lf 1022418280549646358) (lf 14832853197) (lf 14832853197)) (node (lf 1040507) (lf 7674638250666331865110) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1155205) (lf 3522861) (lf 8117450185926272122912) (lf 1155205)) (node (lf 1400875) (lf 1135026961791287386) (lf 1400875) (lf 1400875)) (node (lf 14564270277) (lf 9298122885732774887482) (lf 14564270277) (lf 14564270277)) (node (lf 9076870068535266394310) (lf 1044959921273897028) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5435957263) (lf 3359067) (lf 8560145035292481929272) (lf 5435957263)) (node (lf 12148170915) (lf 8043744281021662281772) (lf 12148170915) (lf 12148170915)) (node (lf 1974481) (lf 9371927886321861476428) (lf 1974481) (lf 1974481)) (node (lf 16175177901) (lf 7969876222341210996748) (lf 16175177901) (lf 16175177901))) (node (node (lf 3825475609) (lf 918828890909671468) (lf 3825475609) (lf 3825475609)) (node (lf 11585104751532957909018) (lf 1080990361923141678) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122609976533143) (lf 1022398488668962828) (lf 122609976533143) (lf 122609976533143)) (node (lf 1024117) (lf 6493974571253223391252) (lf 1024117) (lf 1024117))) (node (node (lf 1319057) (lf 864793392096739386) (lf 1319057) (lf 1319057)) (node (lf 11806208975238511067168) (lf 8855274924974350483510) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 8523604055) (lf 1022424877887946778) (lf 8523604055) (lf 8523604055)) (node (lf 140204310388927) (lf 7674728322658879438870) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 598041) (lf 3473719) (lf 8560081973902582349860) (lf 598041)) (node (lf 11879686315) (lf 1135033558995271782) (lf 11879686315) (lf 11879686315)) (node (lf 14698504331) (lf 9372080998813587701818) (lf 14698504331) (lf 14698504331)) (node (lf 132506789404841) (lf 1044959923018727518) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7674638256168252850316) (lf 3359079) (lf 8191237178713918963774) (lf 7674638256168252850316)) (node (lf 1499191) (lf 9298239971626505338924) (lf 1499191) (lf 1499191)) (node (lf 14698602707) (lf 8412697198885266473044) (lf 14698602707) (lf 14698602707)) (node (lf 1974511) (lf 7674521152677973508110) (lf 1974511) (lf 1974511))) (node (node (lf 12550627475) (lf 98964972404782) (lf 12550627475) (lf 12550627475)) (node (lf 1581237) (lf 7084387492795500675124) (lf 1581237) (lf 1581237)) (node (lf 977398781112287384) (lf 1022399588314824718) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 1135041811574325428) (lf 7969822183543728963604) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 55528894341157) (lf 963875882433953856) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624713411) (lf 9298077847537477845046) (lf 13624713411) (lf 13624713411)) (node (lf 14832836817) (lf 1044959918857977888) (lf 14832836817) (lf 14832836817)) (node (lf 925761) (lf 7010483408616565243930) (lf 925761) (lf 925761)))) (node (node (node (lf 1646761) (lf 3227973) (lf 7231952430489609371686) (lf 1646761)) (node (lf 91277957943850287122169870) (lf 1135001672419229740) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898132676) (lf 8855401031261475225664) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909355) (lf 7010438364923710062604) (lf 909355) (lf 909355))) (node (node (lf 1220629) (lf 3473779) (lf 1220629) (lf 1220629)) (node (lf 135802102669463) (lf 864793387331960878) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762974726246480931749908) (lf 9298140915524447191126) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507057660081) (lf 7010483402019495477262) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14832378005) (lf 819754097153851444) (lf 14832378005) (lf 14832378005)) (node (lf 4362592303) (lf 9371810779537410097204) (lf 4362592303) (lf 4362592303)) (node (lf 9224362949183415074970) (lf 1022401787740766228) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 16577781943) (lf 6051252714582900473878) (lf 16577781943) (lf 16577781943))) (node (node (lf 88858040197222780681601030) (lf 1026932871938015239) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125908377247941) (lf 8855464076158700388406) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892579) (lf 1022438072832983078) (lf 1892579) (lf 1892579)) (node (lf 3178765) (lf 8191237158922709663770) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 90119) (lf 3178773) (lf 8191327230915257237530) (lf 90119)) (node (lf 127005875298467) (lf 1135019265344110668) (lf 127005875298467) (lf 127005875298467)) (node (lf 8412670172896167501956) (lf 9371981917422762115126) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 57731139018789) (lf 1022424879364341808) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 2885787659) (lf 3211591) (lf 8560145025396877279270) (lf 2885787659)) (node (lf 62126769446959) (lf 8412535047308448284716) (lf 62126769446959) (lf 62126769446959)) (node (lf 8707854109071898083468) (lf 9298140903429819285568) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958125) (lf 8191029985643268849676) (lf 1958125) (lf 1958125))) (node (node (lf 10182981059645083369476) (lf 3408249) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9076653869361651925142) (lf 1026922976333217838) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704738771141) (lf 9371972927815693402198) (lf 134704738771141) (lf 134704738771141)) (node (lf 1085498367919390896) (lf 8191075022739054264334) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14832279693) (lf 918833288956182580) (lf 14832279693) (lf 14832279693)) (node (lf 69823216705591) (lf 7896161325630509187124) (lf 69823216705591) (lf 69823216705591)) (node (lf 68725718605901) (lf 1022418280415428628) (lf 68725718605901) (lf 68725718605901)) (node (lf 7986815065) (lf 7305631311597431685142) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 1204363) (lf 3227941) (lf 7674674284960909033504) (lf 1204363)) (node (lf 7046897705) (lf 981902375571374166) (lf 7046897705) (lf 7046897705)) (node (lf 5436416069) (lf 8855355991966666555450) (lf 5436416069) (lf 5436416069)) (node (lf 61029942616103) (lf 1044936275599843384) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 13758472331) (lf 3490133) (lf 8191291214212866113584) (lf 13758472331)) (node (lf 1080961228892078224) (lf 9371810775139363586092) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1071978771065127054) (lf 9298113888429124780108) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 7584194637) (lf 7674638245168773726220) (lf 7584194637) (lf 7584194637))) (node (node (lf 7896026202252887867526) (lf 3473791) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107974297) (lf 981901273039798318) (lf 101717107974297) (lf 101717107974297)) (node (lf 103367511432038939215151174) (lf 9298194966416557129828) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023651) (lf 8191237152325639897102) (lf 2023651) (lf 2023651))) (node (node (lf 6375563287) (lf 1026920779524898870) (lf 6375563287) (lf 6375563287)) (node (lf 139650863194294) (lf 9371972909123995729972) (lf 139650863194294) (lf 139650863194294)) (node (lf 16980353229) (lf 1022435872735952918) (lf 16980353229) (lf 16980353229)) (node (lf 2056411) (lf 7010591492808599076886) (lf 2056411) (lf 2056411)))) (node (node (node (lf 188423) (lf 3211569) (lf 8191291205416773091360) (lf 188423)) (node (lf 3959775267) (lf 1035953267681312868) (lf 3959775267) (lf 3959775267)) (node (lf 1663051) (lf 9298140900131284402234) (lf 1663051) (lf 1663051)) (node (lf 7047274597) (lf 1044959921408114758) (lf 7047274597) (lf 7047274597))) (node (node (lf 5436088337) (lf 3539291) (lf 7969885253729721565240) (lf 5436088337)) (node (lf 1482805) (lf 8412697176895033917484) (lf 1482805) (lf 1482805)) (node (lf 16174948497) (lf 9298194953222417596492) (lf 16174948497) (lf 16174948497)) (node (lf 16980484269) (lf 6124985643284297842702) (lf 16980484269) (lf 16980484269))) (node (node (lf 12416393367) (lf 1026915281966759980) (lf 12416393367) (lf 12416393367)) (node (lf 9224227823600260169882) (lf 1144052852273938478) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9076770979996205891734) (lf 1022408384273760268) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389566549) (lf 7231862348601457147924) (lf 8389566549) (lf 8389566549))) (node (node (lf 2885984291) (lf 1080966172666970119) (lf 2885984291) (lf 2885984291)) (node (lf 106115691389089) (lf 8043645207327418089526) (lf 106115691389089) (lf 106115691389089)) (node (lf 17114587351) (lf 1022408385615937568) (lf 17114587351) (lf 17114587351)) (node (lf 1148555359906676926) (lf 8560181045397803286550) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1384583) (lf 3359035) (lf 8560118002699601379364) (lf 1384583)) (node (lf 15906250925) (lf 1135039056553410672) (lf 15906250925) (lf 15906250925)) (node (lf 51132727140421) (lf 8855355995265201438784) (lf 51132727140421) (lf 51132727140421)) (node (lf 8855486620552901755048) (lf 7010402336126691033100) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5570207763) (lf 3359083) (lf 8117504250012521594950) (lf 5570207763)) (node (lf 65425170161703) (lf 954862082686615598) (lf 65425170161703) (lf 65425170161703)) (node (lf 8043744303020015894674) (lf 8855464092651374805076) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 62129856913489) (lf 5903651735997144842254) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 981886983751221386) (lf 116557158711342) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 2072757) (lf 8486340042399976734772) (lf 2072757) (lf 2072757)) (node (lf 104576584825608357357961290) (lf 1022413881966198798) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 974903) (lf 8191345242015231868948) (lf 974903) (lf 974903))) (node (node (lf 125905424130211) (lf 1035933476337795136) (lf 125905424130211) (lf 125905424130211)) (node (lf 1613893) (lf 9298113876334496874550) (lf 1613893) (lf 1613893)) (node (lf 999920078052524192) (lf 1022431475628900388) (lf 999920078052524192) (lf 999920078052524192)) (node (lf 3260675) (lf 8560009910810986151962) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 286731) (lf 3293461) (lf 7231862355198526914592) (lf 286731)) (node (lf 1035927981128999046) (lf 963886877550231636) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 98531217821732469624815622) (lf 7527136375461634375738) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130307766132933) (lf 1022435874480783408) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 13624254603) (lf 3440973) (lf 7231952435987167510576) (lf 13624254603)) (node (lf 62126769446957) (lf 7527109346167288709164) (lf 62126769446957) (lf 62126769446957)) (node (lf 14966988999) (lf 9298185939426093072448) (lf 14966988999) (lf 14966988999)) (node (lf 1941675) (lf 8191048000041778364428) (lf 1941675) (lf 1941675))) (node (node (lf 14295441557) (lf 3219847) (lf 14295441557) (lf 14295441557)) (node (lf 1515577) (lf 918839882200645678) (lf 1515577) (lf 1515577)) (node (lf 8117540287063797563540) (lf 9372026971011221946454) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 974947) (lf 8191147080333092323342) (lf 974947) (lf 974947))) (node (node (lf 2214813719) (lf 1035926879268028468) (lf 2214813719) (lf 2214813719)) (node (lf 4228309039) (lf 9298113875234985246772) (lf 4228309039) (lf 4228309039)) (node (lf 1567320846287716428) (lf 1022435872601735188) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 7852466233) (lf 8191075027137100775446) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 1597587) (lf 3211559) (lf 7674701306558673305632) (lf 1597587)) (node (lf 15637749927) (lf 1080981565829988359) (lf 15637749927) (lf 15637749927)) (node (lf 7047094345) (lf 8043735281518988918842) (lf 7047094345) (lf 7047094345)) (node (lf 108203214782563847118798918) (lf 1022435875420307518) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1171471) (lf 3473751) (lf 8560280138883256778800) (lf 1171471)) (node (lf 1466419) (lf 8412634126500250615852) (lf 1466419) (lf 1466419)) (node (lf 1513254010118275088) (lf 8486466156383682871372) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 7315693613) (lf 7010591487311040937996) (lf 7315693613) (lf 7315693613))) (node (node (lf 1677910037) (lf 94566925844524) (lf 1677910037) (lf 1677910037)) (node (lf 864792845495992488) (lf 1080981565829988398) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 119311441748167) (lf 9372081021903331885156) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056403) (lf 8191345238716696985614) (lf 2056403) (lf 2056403))) (node (node (lf 4228046863) (lf 1080963973643681799) (lf 4228046863) (lf 4228046863)) (node (lf 4362592313) (lf 9298239976024551850036) (lf 4362592313) (lf 4362592313)) (node (lf 14832804045) (lf 1130525562327777302) (lf 14832804045) (lf 14832804045)) (node (lf 14020088513050675347548) (lf 8117396137233185439766) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1237127) (lf 3391797) (lf 8191345248612301635616) (lf 1237127)) (node (lf 12550758539) (lf 1135032459349426276) (lf 12550758539) (lf 12550758539)) (node (lf 13758980291) (lf 9298185936127558189114) (lf 13758980291) (lf 13758980291)) (node (lf 62129454227529) (lf 1044959922079203408) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 11879456911) (lf 3514795) (lf 8560226100085774745656) (lf 11879456911)) (node (lf 11363716796102272647188) (lf 8486529189186280128556) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6107619411) (lf 9372081008709192351820) (lf 6107619411) (lf 6107619411)) (node (lf 8523751535) (lf 5903633721598635327502) (lf 8523751535) (lf 8523751535))) (node (node (lf 12416458905) (lf 1080958476085460999) (lf 12416458905) (lf 12416458905)) (node (lf 16980123835) (lf 7896026217641687826484) (lf 16980123835) (lf 16980123835)) (node (lf 5973401685) (lf 1022425976460066828) (lf 5973401685) (lf 5973401685)) (node (lf 7852433461) (lf 7674638249566820237332) (lf 7852433461) (lf 7852433461))) (node (node (lf 12013838499) (lf 1144016568860000314) (lf 12013838499) (lf 12013838499)) (node (lf 12953460897) (lf 9371810780636921724982) (lf 12953460897) (lf 12953460897)) (node (lf 17114587351) (lf 1022421579755667488) (lf 17114587351) (lf 17114587351)) (node (lf 8523849793) (lf 8117540252421261557782) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 1384581) (lf 3506491) (lf 8191291207615796346916) (lf 1384581)) (node (lf 26941189349415) (lf 1144046255808168048) (lf 26941189349415) (lf 26941189349415)) (node (lf 100344827939109294114947140) (lf 8412670166292385923136) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 893027) (lf 6493920523659648335884) (lf 893027) (lf 893027))) (node (node (lf 14161191059) (lf 3539307) (lf 8191345279398627213400) (lf 14161191059)) (node (lf 93696104730988573316399126) (lf 837769590141796398) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 46734814781461) (lf 9298194957620464107604) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129454063665) (lf 7231817309306648477710) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1269909) (lf 131950321729582) (lf 1269909) (lf 1269909)) (node (lf 35738356244535) (lf 7527136372163099492404) (lf 35738356244535) (lf 35738356244535)) (node (lf 104576584825607806998102042) (lf 1022425976594284558) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 7986798679) (lf 6789095455934860443670) (lf 7986798679) (lf 7986798679))) (node (node (lf 8412490009117514285188) (lf 1135012668140126272) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 55531042054213) (lf 9298122883533751631926) (lf 55531042054213) (lf 55531042054213)) (node (lf 120960776274080) (lf 1022413883576811558) (lf 120960776274080) (lf 120960776274080)) (node (lf 3383707) (lf 8560081968405024210970) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211553) (lf 7305658338692754096160) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 1035944471588290644) (lf 3288670247) (lf 3288670247)) (node (lf 14430036163) (lf 8486367067296275890234) (lf 14430036163) (lf 14430036163)) (node (lf 130307497435301) (lf 855785090914435128) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 11476885643) (lf 3211601) (lf 8117396151526836600880) (lf 11476885643)) (node (lf 91882494649641645356941328) (lf 9371783753541599313964) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 14966939847) (lf 9371981922920320254016) (lf 14966939847) (lf 14966939847)) (node (lf 1958059) (lf 7674566187574735667212) (lf 1958059) (lf 1958059))) (node (node (lf 1237015) (lf 3441021) (lf 1237015) (lf 1237015)) (node (lf 3825655833) (lf 1026926274868150318) (lf 3825655833) (lf 3825655833)) (node (lf 9003002018649834291348) (lf 9371972930014716657754) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 679987) (lf 8191183109130111352846) (lf 679987) (lf 679987))) (node (node (lf 2214780943) (lf 1144013270325116980) (lf 2214780943) (lf 2214780943)) (node (lf 106115691405495) (lf 8855401024664405458996) (lf 106115691405495) (lf 106115691405495)) (node (lf 1810651) (lf 1022405086409916438) (lf 1810651) (lf 1810651)) (node (lf 7047159865) (lf 8191102048734865047574) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 172037) (lf 3375405) (lf 8560145022098342395936) (lf 172037)) (node (lf 12416589993) (lf 1144031962157006934) (lf 12416589993) (lf 12416589993)) (node (lf 14564270279) (lf 9371900854828492554298) (lf 14564270279) (lf 14564270279)) (node (lf 128108608413863) (lf 1022435875822960708) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1140973581) (lf 3211609) (lf 7969849224932702535736) (lf 1140973581)) (node (lf 3959873587) (lf 8412670155297269645356) (lf 3959873587) (lf 3959873587)) (node (lf 16174948557) (lf 8412697194487219961932) (lf 16174948557) (lf 16174948557)) (node (lf 16175177957) (lf 8191183108030599725068) (lf 16175177957) (lf 16175177957))) (node (node (lf 2214797333) (lf 864785695381127212) (lf 2214797333) (lf 2214797333)) (node (lf 864792845361676440) (lf 1144034160575987758) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 119311441649815) (lf 9372081028500401651824) (lf 119311441649815) (lf 119311441649815)) (node (lf 1728691) (lf 6789077440436839301140) (lf 1728691) (lf 1728691))) (node (node (lf 1318945) (lf 1144014369836744758) (lf 1318945) (lf 1318945)) (node (lf 4362543153) (lf 7527109351664846848054) (lf 4362543153) (lf 4362543153)) (node (lf 69825364451415) (lf 1022413882771505178) (lf 69825364451415) (lf 69825364451415)) (node (lf 8523604031) (lf 8117423158830949711894) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 204817) (lf 3359031) (lf 6789194542823244169252) (lf 204817)) (node (lf 26941055082509) (lf 1080990363332509798) (lf 26941055082509) (lf 26941055082509)) (node (lf 1794251) (lf 9371981919621785370682) (lf 1794251) (lf 1794251)) (node (lf 7584161865) (lf 1044959922616074328) (lf 7584161865) (lf 7584161865))) (node (node (lf 14026940557) (lf 3457381) (lf 8191345261806441168952) (lf 14026940557)) (node (lf 16443187381) (lf 8855473077860397006892) (lf 16443187381) (lf 16443187381)) (node (lf 14698586323) (lf 8855401042256591503444) (lf 14698586323) (lf 14698586323)) (node (lf 8523735087) (lf 7010438366023221690382) (lf 8523735087) (lf 8523735087))) (node (node (lf 6107389979) (lf 1144008872278605868) (lf 6107389979) (lf 6107389979)) (node (lf 1532077) (lf 8855256909476329340980) (lf 1532077) (lf 1532077)) (node (lf 14564384921) (lf 1022439170599796748) (lf 14564384921) (lf 14564384921)) (node (lf 16443547861) (lf 8560081965106489327636) (lf 16443547861) (lf 16443547861))) (node (node (lf 55528894275619) (lf 954868683044978752) (lf 55528894275619) (lf 55528894275619)) (node (lf 4765294659) (lf 8412634131997808754742) (lf 4765294659) (lf 4765294659)) (node (lf 14967054545) (lf 1022435873407041568) (lf 14967054545) (lf 14967054545)) (node (lf 1024113) (lf 8560289131788860375062) (lf 1024113) (lf 1024113)))) (node (node (node (lf 1646737) (lf 3547567) (lf 7674638259462424887334) (lf 1646737)) (node (lf 34637770711055) (lf 837764092583591980) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306155323589) (lf 8043744292016778559552) (lf 130306155323589) (lf 130306155323589)) (node (lf 909411) (lf 8191020978444014092300) (lf 909411) (lf 909411))) (node (node (lf 12013756563) (lf 3359091) (lf 12013756563) (lf 12013756563)) (node (lf 135802505339063) (lf 1080963973643681838) (lf 135802505339063) (lf 135802505339063)) (node (lf 51132995510293) (lf 9372081013107238862932) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507191877809) (lf 6051252710184853962766) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1810587) (lf 138547525812270) (lf 1810587) (lf 1810587)) (node (lf 35738356211759) (lf 8412580087702768582708) (lf 35738356211759) (lf 35738356211759)) (node (lf 9224371956933029675210) (lf 1022439170734014478) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17114783959) (lf 8117261029244364079126) (lf 17114783959) (lf 17114783959))) (node (node (lf 1368103) (lf 1144019867529101376) (lf 1368103) (lf 1368103)) (node (lf 97926681115943859833552900) (lf 9298140897932261146678) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 811075) (lf 1022425978204897318) (lf 811075) (lf 811075)) (node (lf 3260681) (lf 8117423161029972967450) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1138823) (lf 3326241) (lf 8191147090228696973344) (lf 1138823)) (node (lf 3825541157) (lf 1144030862041055237) (lf 3825541157) (lf 3825541157)) (node (lf 1646665) (lf 7822338323837052616762) (lf 1646665) (lf 1646665)) (node (lf 9003056068993060733092) (lf 1022435875017654328) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 9887797105876965343236) (lf 3375445) (lf 8117450194722365145136) (lf 9887797105876965343236)) (node (lf 132504104607913) (lf 8043645201829859950636) (lf 132504104607913) (lf 132504104607913)) (node (lf 1071978771065159878) (lf 7896161338824648720460) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1663147) (lf 8117306059743079727116) (lf 1663147) (lf 1663147))) (node (node (lf 118209782161559) (lf 3359103) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825639449) (lf 954875276826345518) (lf 3825639449) (lf 3825639449)) (node (lf 48934106488855) (lf 9298239996915272777818) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007267) (lf 8191210130727875624974) (lf 2007267) (lf 2007267))) (node (node (lf 6375612431) (lf 864791192939266102) (lf 6375612431) (lf 6375612431)) (node (lf 105565935583414) (lf 9298140896832749518900) (lf 105565935583414) (lf 105565935583414)) (node (lf 16980353243) (lf 855766399216762902) (lf 16980353243) (lf 16980353243)) (node (lf 1007707) (lf 7969786155846221561878) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1220741) (lf 3408175) (lf 8191237162221244547104) (lf 1220741)) (node (lf 3154485291) (lf 1135026961925505114) (lf 3154485291) (lf 3154485291)) (node (lf 15638012101) (lf 9371909862027747311674) (lf 15638012101) (lf 15638012101)) (node (lf 9076870068535266394278) (lf 1022431477910601798) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 2214731789) (lf 3391835) (lf 7674728341350577111096) (lf 2214731789)) (node (lf 12148170899) (lf 8412679162496524402732) (lf 12148170899) (lf 12148170899)) (node (lf 1712273) (lf 8855464088253328293964) (lf 1712273) (lf 1712273)) (node (lf 16980484325) (lf 8117450174931155845132) (lf 16980484325) (lf 16980484325))) (node (node (lf 5972959257) (lf 918828887084204039) (lf 5972959257) (lf 5972959257)) (node (lf 11585104751532957843482) (lf 1135033558256893998) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 135804116066455) (lf 1022399588180606988) (lf 135804116066455) (lf 135804116066455)) (node (lf 958565) (lf 6789122476433113088020) (lf 958565) (lf 958565))) (node (node (lf 1581217) (lf 954865384510095418) (lf 1581217) (lf 1581217)) (node (lf 12953575609) (lf 9297996782744185028662) (lf 12953575609) (lf 12953575609)) (node (lf 14967070935) (lf 1022431474957811738) (lf 14967070935) (lf 14967070935)) (node (lf 140204310257855) (lf 8117450180428713984022) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 598057) (lf 3506487) (lf 7231952429390097743908) (lf 598057)) (node (lf 11611234445) (lf 1144040758115811430) (lf 11611234445) (lf 11611234445)) (node (lf 1679437) (lf 7822338327135587500096) (lf 1679437) (lf 1679437)) (node (lf 132506789388489) (lf 5460875833932270125068) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1204243) (lf 3408231) (lf 8560262132181328658494) (lf 1204243)) (node (lf 34638441930791) (lf 9372026947921477763116) (lf 34638441930791) (lf 34638441930791)) (node (lf 14430134467) (lf 8855419056655101018196) (lf 14430134467) (lf 14430134467)) (node (lf 17114718439) (lf 7969669057857863204878) (lf 17114718439) (lf 17114718439))) (node (node (lf 14698111123) (lf 100064484048942) (lf 14698111123) (lf 14698111123)) (node (lf 16980123829) (lf 7527109350565335220276) (lf 16980123829) (lf 16980123829)) (node (lf 1794139) (lf 1022401787338113038) (lf 1794139) (lf 1794139)) (node (lf 2023543) (lf 8117396136133673811988) (lf 2023543) (lf 2023543))) (node (node (lf 88253503491431971867082756) (lf 981890280809250880) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161584323) (lf 9371864823832450269238) (lf 14161584323) (lf 14161584323)) (node (lf 14832836769) (lf 1022408385884373028) (lf 14832836769) (lf 14832836769)) (node (lf 1729451534465237056) (lf 7231844337501482516506) (lf 1729451534465237056) (lf 1729451534465237056)))) (node (node (node (lf 7379454317793767374980) (lf 3260741) (lf 7969822193439333613606) (lf 7379454317793767374980)) (node (lf 91277957943849737030778894) (lf 1144008871808188460) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8117504253868195217548) (lf 9298122889031309770816) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 811083) (lf 7231799293808627335180) (lf 811083) (lf 811083))) (node (node (lf 46732801122323) (lf 3506547) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015642742935) (lf 918836583665713198) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311307530437) (lf 9371927891819419615318) (lf 119311307530437) (lf 119311307530437)) (node (lf 132506789224625) (lf 7231844330904412749838) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1319053) (lf 837768495663366196) (lf 1319053) (lf 1319053)) (node (lf 69823350956079) (lf 7822338320538517733428) (lf 69823350956079) (lf 69823350956079)) (node (lf 9224371956382669815962) (lf 1022405086275698708) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16577650871) (lf 6493974572352735019030) (lf 16577650871) (lf 16577650871))) (node (node (lf 88859811084653856798556166) (lf 1035940073541779532) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7822338331541218279556) (lf 9298185933928534933558) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1859779) (lf 1044926379995193382) (lf 1859779) (lf 1859779)) (node (lf 3195149) (lf 8117504225823265783834) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 155655) (lf 3195157) (lf 8191345245313766752282) (lf 155655)) (node (lf 819747502366670982) (lf 1144026463994478597) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1630279) (lf 9298239977124063477814) (lf 1630279) (lf 1630279)) (node (lf 107598678076773038304280644) (lf 1022425978875985968) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 9597722763) (lf 3227975) (lf 8560226090190170095654) (lf 9597722763)) (node (lf 35737416605737) (lf 8855256905078282829868) (lf 35737416605737) (lf 35737416605737)) (node (lf 14027415751) (lf 9371927879724791709760) (lf 14027415751) (lf 14027415751)) (node (lf 1941731) (lf 5903651734897633214476) (lf 1941731) (lf 1941731))) (node (node (lf 10182981059645284720644) (lf 3424633) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 9076626847213796245654) (lf 1080966172666970158) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311307415701) (lf 8855473100950141190230) (lf 119311307415701) (lf 119311307415701)) (node (lf 1085498367650955440) (lf 8560009904213916385294) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1810581) (lf 954862085975212084) (lf 1810581) (lf 1810581)) (node (lf 4228341807) (lf 8043735278220454035508) (lf 4228341807) (lf 4228341807)) (node (lf 68725718556749) (lf 1022424877485293588) (lf 68725718556749) (lf 68725718556749)) (node (lf 7986815033) (lf 7674566193072293806102) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 1335435) (lf 3260709) (lf 8191183119025716002848) (lf 1335435)) (node (lf 11342766245) (lf 1026938371845161046) (lf 11342766245) (lf 11342766245)) (node (lf 5973286981) (lf 9298077849736501100602) (lf 5973286981) (lf 5973286981)) (node (lf 65427989127239) (lf 1044959920468590648) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 13758505101) (lf 3359063) (lf 8560226095687728234544) (lf 13758505101)) (node (lf 1080969475564863632) (lf 7822338316140471222316) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1071978770662473870) (lf 9371900864724097204300) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7584194605) (lf 8117360102938608271372) (lf 7584194605) (lf 7584194605))) (node (node (lf 963870386017198214) (lf 3506559) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 106115288719529) (lf 1080980466318344238) (lf 106115288719529) (lf 106115288719529)) (node (lf 103367511432038939215151126) (lf 9371981942711529554020) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023635) (lf 8117504219226196017166) (lf 2023635) (lf 2023635))) (node (node (lf 4228079631) (lf 1035927978779656246) (lf 4228079631) (lf 4228079631)) (node (lf 139650796044470) (lf 8855473082258443518004) (lf 139650796044470) (lf 139650796044470)) (node (lf 1810637) (lf 990874388038123542) (lf 1810637) (lf 1810637)) (node (lf 2056379) (lf 7305739397988488773654) (lf 2056379) (lf 2056379)))) (node (node (node (lf 319495) (lf 3260721) (lf 8117540257918819696672) (lf 319495)) (node (lf 3959775243) (lf 1080989263820882020) (lf 3959775243) (lf 3959775243)) (node (lf 6107537483) (lf 9371927876426256826426) (lf 6107537483) (lf 6107537483)) (node (lf 7584161895) (lf 1022435876628267088) (lf 7584161895) (lf 7584161895))) (node (node (lf 5436219409) (lf 3293533) (lf 8191246182614638837816) (lf 5436219409)) (node (lf 31339638464533) (lf 8855419034664868462636) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728595) (lf 9371981929517390020684) (lf 1728595) (lf 1728595)) (node (lf 15906480301) (lf 6493920524759159963662) (lf 15906480301) (lf 15906480301))) (node (node (lf 14563877015) (lf 1026915279751708679) (lf 14563877015) (lf 14563877015)) (node (lf 12953542837) (lf 6863008549512073887796) (lf 12953542837) (lf 12953542837)) (node (lf 9076798002144061472918) (lf 1022413881831981068) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389566517) (lf 6789149498030877360148) (lf 8389566517) (lf 8389566517))) (node (node (lf 87650737709102135901454371) (lf 1135009369605242938) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 106115691323553) (lf 8412580088802280210486) (lf 106115691323553) (lf 106115691323553)) (node (lf 2089183) (lf 1022413883174158368) (lf 2089183) (lf 2089183)) (node (lf 9408965512754617893054) (lf 8117504223624242528278) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1646727) (lf 3391803) (lf 8191237164420267802660) (lf 1646727)) (node (lf 11611185293) (lf 1144046255204073477) (lf 11611185293) (lf 11611185293)) (node (lf 44535388872717) (lf 9298077853035035983936) (lf 44535388872717) (lf 44535388872717)) (node (lf 1049465172316979368) (lf 7231763265011608305676) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10134659219) (lf 3391851) (lf 8560262142076933308496) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 963869282075574318) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1744981) (lf 9298185950421209350228) (lf 1744981) (lf 1744981)) (node (lf 7584210993) (lf 6493947546356924235790) (lf 7584210993) (lf 7584210993))) (node (node (lf 10805797013) (lf 125353251864622) (lf 10805797013) (lf 10805797013)) (node (lf 2072749) (lf 8855274923874838855732) (lf 2072749) (lf 2072749)) (node (lf 104576584825608357357961242) (lf 1022418280012775438) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8523800679) (lf 8560280123490093989908) (lf 8523800679) (lf 8523800679))) (node (node (lf 125906229436579) (lf 1080969472611582016) (lf 125906229436579) (lf 125906229436579)) (node (lf 55530505150531) (lf 9371900852629469298742) (lf 55530505150531) (lf 55530505150531)) (node (lf 122060556402848) (lf 1022438072698765348) (lf 122060556402848) (lf 122060556402848)) (node (lf 3416479) (lf 7674638252865355120666) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548875) (lf 3326229) (lf 8191093047033168429088) (lf 548875)) (node (lf 1035927981061849222) (lf 1026937272199315540) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12027736550504451858438) (lf 7822284280641524072506) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 130307766132901) (lf 1022438073504071728) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 10403045515) (lf 3457357) (lf 7305739412282139934768) (lf 10403045515)) (node (lf 91880723694654925561987088) (lf 8412553061706957799468) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16040730823) (lf 9371972915721065496640) (lf 16040730823) (lf 16040730823)) (node (lf 1958115) (lf 6493974566855176880140) (lf 1958115) (lf 1958115))) (node (node (lf 117110136316053) (lf 3375485) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737953558581) (lf 954868679756480558) (lf 35737953558581) (lf 35737953558581)) (node (lf 9003002018649834406036) (lf 9372081014206750490710) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 974931) (lf 8560081961807954444302) (lf 974931) (lf 974931))) (node (node (lf 2214813711) (lf 1080962875541815348) (lf 2214813711) (lf 2214813711)) (node (lf 69823216672815) (lf 9371900851529957670964) (lf 69823216672815) (lf 69823216672815)) (node (lf 14832853205) (lf 1022438071625023508) (lf 14832853205) (lf 14832853205)) (node (lf 860249) (lf 8560009908611962896406) (lf 860249) (lf 860249)))) (node (node (node (lf 1597603) (lf 3227943) (lf 7969849211738563002400) (lf 1597603)) (node (lf 11879653541) (lf 1080981567373705302) (lf 11879653541) (lf 11879653541)) (node (lf 7047159881) (lf 8486457139288823463994) (lf 7047159881) (lf 7047159881)) (node (lf 108203214782563847118798886) (lf 1044959920871243838) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 3154255887) (lf 3490135) (lf 8560289146082511536176) (lf 3154255887)) (node (lf 3691421747) (lf 9298077842039919706156) (lf 3691421747) (lf 3691421747)) (node (lf 1513271052884049936) (lf 8855401037858544992332) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 8389501005) (lf 7231952416195958210572) (lf 8389501005) (lf 8389501005))) (node (node (lf 2214797335) (lf 810742499852582956) (lf 2214797335) (lf 2214797335)) (node (lf 864792845495992472) (lf 1135024762163740718) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 122610110881991) (lf 9298240003512342544486) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056371) (lf 8560289127390813863950) (lf 2056371) (lf 2056371))) (node (node (lf 6375530511) (lf 1080963975187660854) (lf 6375530511) (lf 6375530511)) (node (lf 35738356162593) (lf 9372026952319524274228) (lf 35738356162593) (lf 35738356162593)) (node (lf 16980353237) (lf 1044959918186889238) (lf 16980353237) (lf 16980353237)) (node (lf 1139548161054703836) (lf 8191183113528157863958) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1368199) (lf 3424565) (lf 8560280130087163756576) (lf 1368199)) (node (lf 837764100167843978) (lf 1135032459483644004) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14698520779) (lf 9371972912422530613306) (lf 14698520779) (lf 14698520779)) (node (lf 62129454227497) (lf 990910671921840216) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 14026940559) (lf 3375461) (lf 8117540271112959230008) (lf 14026940559)) (node (lf 12416622771) (lf 8855464070661142249516) (lf 12416622771) (lf 12416622771)) (node (lf 6107586627) (lf 8043744303011894837332) (lf 6107586627) (lf 6107586627)) (node (lf 7584210991) (lf 6124994650483552600078) (lf 7584210991) (lf 7584210991))) (node (node (lf 14563942553) (lf 1135001673023848492) (lf 14563942553) (lf 14563942553)) (node (lf 12550840493) (lf 8043600170231632674868) (lf 12550840493) (lf 12550840493)) (node (lf 12691760790363645214744) (lf 1022431474018287628) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16980549861) (lf 7969786154746709934100) (lf 16980549861) (lf 16980549861))) (node (node (lf 11476983971) (lf 1144016568389681159) (lf 11476983971) (lf 11476983971)) (node (lf 106115288670369) (lf 7822338321638029361206) (lf 106115288670369) (lf 106115288670369)) (node (lf 14967087321) (lf 1022424878290599968) (lf 14967087321) (lf 14967087321)) (node (lf 1040497) (lf 8191327228716233981974) (lf 1040497) (lf 1040497)))) (node (node (node (lf 1646725) (lf 3522875) (lf 8191345250811324891172) (lf 1646725)) (node (lf 34637904994343) (lf 1144052852743716988) (lf 34637904994343) (lf 34637904994343)) (node (lf 100344827939107644646129676) (lf 8855392024062220468288) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1007725) (lf 7231790286609372577804) (lf 1007725) (lf 1007725))) (node (node (lf 10403111059) (lf 3285391) (lf 8560289168072744091736) (lf 10403111059)) (node (lf 101717107957911) (lf 864791188308672558) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133264076869) (lf 9371981933915436531796) (lf 51133264076869) (lf 51133264076869)) (node (lf 7583965233) (lf 7674539167076483022862) (lf 7583965233) (lf 7583965233))) (node (node (lf 14832328853) (lf 131948911902727) (lf 14832328853) (lf 14832328853)) (node (lf 35738356244527) (lf 7822284277342989189172) (lf 35738356244527) (lf 35738356244527)) (node (lf 122610379350171) (lf 1022431474152505358) (lf 122610379350171) (lf 122610379350171)) (node (lf 7986798647) (lf 7010456384819777716246) (lf 7986798647) (lf 7986798647))) (node (node (lf 8412526037914533249156) (lf 1135012668274344000) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 55531042086981) (lf 9371909859828724056118) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859683) (lf 1022418281623388198) (lf 1859683) (lf 1859683)) (node (lf 3178761) (lf 7010591495007622332442) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138821) (lf 3244321) (lf 8560036935707285307424) (lf 1138821)) (node (lf 3825541159) (lf 1080980467862077524) (lf 3825541159) (lf 3825541159)) (node (lf 15503777987) (lf 8855301948771138011194) (lf 15503777987) (lf 15503777987)) (node (lf 9003074085041039229124) (lf 1022421581366280248) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 13624369291) (lf 3244369) (lf 8191183127821809025072) (lf 13624369291)) (node (lf 132503030833321) (lf 7527136367765052981292) (lf 132503030833321) (lf 132503030833321)) (node (lf 13624729743) (lf 9298239982621621616704) (lf 13624729743) (lf 13624729743)) (node (lf 1859787) (lf 8117288045344570212364) (lf 1859787) (lf 1859787))) (node (node (lf 5838675991) (lf 3473789) (lf 5838675991) (lf 5838675991)) (node (lf 35737953542169) (lf 1080969471201902638) (lf 35737953542169) (lf 35737953542169)) (node (lf 1761367) (lf 8855473103149164445786) (lf 1761367) (lf 1761367)) (node (lf 111830139851395718072385586) (lf 7231979438893234110478) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 4228128791) (lf 1144013269854748679) (lf 4228128791) (lf 4228128791)) (node (lf 140200686117051) (lf 9298122882434240004148) (lf 140200686117051) (lf 140200686117051)) (node (lf 139103053766869) (lf 1022407285433204758) (lf 139103053766869) (lf 139103053766869)) (node (lf 13872483031964266987576) (lf 8560036930209727168534) (lf 13872483031964266987576) (lf 13872483031964266987576)))) (node (node (node (lf 303109) (lf 3440941) (lf 7305793446681575456800) (lf 303109)) (node (lf 15637815465) (lf 1026940570734198874) (lf 15637815465) (lf 15637815465)) (node (lf 15638012103) (lf 8486466146488078221370) (lf 15638012103) (lf 15638012103)) (node (lf 131407143297191) (lf 1022438074846249028) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 2214731791) (lf 3227993) (lf 8117423177522647384120) (lf 2214731791)) (node (lf 12282405043) (lf 9298113870836938735660) (lf 12282405043) (lf 12282405043)) (node (lf 1712329) (lf 8855419052257054507084) (lf 1712329) (lf 1712329)) (node (lf 16980517101) (lf 7305793435686459179020) (lf 16980517101) (lf 16980517101))) (node (node (lf 3825410069) (lf 864785690750451719) (lf 3825410069) (lf 3825410069)) (node (lf 1531963) (lf 1080989262411497518) (lf 1531963) (lf 1531963)) (node (lf 122609976631447) (lf 124807724097604) (lf 122609976631447) (lf 122609976631447)) (node (lf 9224480056518695862450) (lf 8191029990041315360788) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1297071879269580816) (lf 1144014369970962486) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 4362543137) (lf 8412553067204515938358) (lf 4362543137) (lf 4362543137)) (node (lf 6376087639) (lf 828747000475746330) (lf 6376087639) (lf 6376087639)) (node (lf 69826975227999) (lf 8191210135125922136086) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 335889) (lf 3408183) (lf 7231916400593078714404) (lf 335889)) (node (lf 11068532859376786292772) (lf 1080990363466727526) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1663115) (lf 9298239979323086733370) (lf 1663115) (lf 1663115)) (node (lf 132506789404901) (lf 1022439175968505948) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11879587985) (lf 3506533) (lf 8560280143281303289912) (lf 11879587985)) (node (lf 12148056213) (lf 9298194935630231552044) (lf 12148056213) (lf 12148056213)) (node (lf 14295916739) (lf 9298122900026426048596) (lf 14295916739) (lf 14295916739)) (node (lf 16175194343) (lf 7231799294908138962958) (lf 16175194343) (lf 16175194343))) (node (node (lf 50031738707987) (lf 1144008871808172039) (lf 50031738707987) (lf 50031738707987)) (node (lf 2072763) (lf 9297978767246163886132) (lf 2072763) (lf 2072763)) (node (lf 14564368585) (lf 1044959917515800588) (lf 14564368585) (lf 14564368585)) (node (lf 16443547829) (lf 7010591491709087449108) (lf 16443547829) (lf 16443547829))) (node (node (lf 55528357437477) (lf 954868683179196480) (lf 55528357437477) (lf 55528357437477)) (node (lf 97322144410151951708749891) (lf 8486421108292781178934) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 14967054497) (lf 1022438072430329888) (lf 14967054497) (lf 14967054497)) (node (lf 1024065) (lf 6493974574551758274586) (lf 1024065) (lf 1024065)))) (node (node (node (lf 1384601) (lf 3359043) (lf 8560081975002093977638) (lf 1384601)) (node (lf 61027123585063) (lf 864785690750468140) (lf 61027123585063) (lf 61027123585063)) (node (lf 114912724033677) (lf 8412679173491640680512) (lf 114912724033677) (lf 114912724033677)) (node (lf 1007727) (lf 5682272791614206427148) (lf 1007727) (lf 1007727))) (node (node (lf 14161240211) (lf 3391859) (lf 14161240211) (lf 14161240211)) (node (lf 101717107859607) (lf 1135007169977434158) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400632900) (lf 8412697199984778100822) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507057856721) (lf 6493974567954688507918) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10805747853) (lf 139646903238702) (lf 10805747853) (lf 10805747853)) (node (lf 4362592311) (lf 8855301945472603127860) (lf 4362592311) (lf 4362592311)) (node (lf 9224371956933029675162) (lf 1044959917650018318) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114783927) (lf 8191048005539336503318) (lf 17114783927) (lf 17114783927))) (node (node (lf 56628003282983) (lf 963882479503720524) (lf 56628003282983) (lf 56628003282983)) (node (lf 117111747289283) (lf 9371927874227233570870) (lf 117111747289283) (lf 117111747289283)) (node (lf 811043) (lf 1022431475763118118) (lf 811043) (lf 811043)) (node (lf 3293449) (lf 8191210137324945391642) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204359) (lf 3359011) (lf 8560081971703559094304) (lf 1204359)) (node (lf 7046766629) (lf 1144030862511161428) (lf 7046766629) (lf 7046766629)) (node (lf 4899528773) (lf 7896125300132025040954) (lf 4899528773) (lf 4899528773)) (node (lf 9003074083391570215076) (lf 990893079735795768) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 81000834017446539126980612) (lf 3391829) (lf 8191237171017337569328) (lf 81000834017446539126980612)) (node (lf 132504104607889) (lf 8412580083304722071596) (lf 132504104607889) (lf 132504104607889)) (node (lf 999913480043151502) (lf 8412670172889455689804) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 9224444023323630321834) (lf 8191093036038052151308) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 118209782145171) (lf 3383707) (lf 118209782145171) (lf 118209782145171)) (node (lf 94298575369917379513745432) (lf 963882476215304238) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 47834326425623) (lf 9372026973210245202010) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007251) (lf 8560145012202737745934) (lf 2007251) (lf 2007251))) (node (node (lf 6375858209) (lf 918834388467810358) (lf 6375858209) (lf 6375858209)) (node (lf 1144019871287689398) (lf 9371927873127721943092) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 14832804045) (lf 1022424877619511318) (lf 14832804045) (lf 14832804045)) (node (lf 1007675) (lf 8117360108436166410262) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1351813) (lf 3440943) (lf 8560172043696106668064) (lf 1351813)) (node (lf 3020251171) (lf 1144034161046044762) (lf 3020251171) (lf 3020251171)) (node (lf 14564335817) (lf 8412697184591615311930) (lf 14564335817) (lf 14564335817)) (node (lf 9076870067985174806694) (lf 1022435875957178438) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288473613) (lf 3440987) (lf 7969876246530466807864) (lf 3288473613)) (node (lf 12550856883) (lf 8855401020266358947884) (lf 12550856883) (lf 12550856883)) (node (lf 16174948557) (lf 9298185946023162839116) (lf 16174948557) (lf 16174948557)) (node (lf 15906676941) (lf 8117459182130410602508) (lf 15906676941) (lf 15906676941))) (node (node (lf 5973155865) (lf 954857687928700972) (lf 5973155865) (lf 5973155865)) (node (lf 11585104749883086422042) (lf 1144040757645852718) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9076798002144061571270) (lf 1022401787203895308) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 958549) (lf 8191075026037589147668) (lf 958549) (lf 958549))) (node (node (lf 12953329817) (lf 981886982274367546) (lf 12953329817) (lf 12953329817)) (node (lf 12953575601) (lf 9371783759039157452854) (lf 12953575601) (lf 12953575601)) (node (lf 1827035) (lf 1022438072027676698) (lf 1827035) (lf 1827035)) (node (lf 1148555360443678942) (lf 8191237156723686408214) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 79791760605869320014184452) (lf 3522871) (lf 7969822192339821985828) (lf 79791760605869320014184452)) (node (lf 11879686309) (lf 1144040758250029158) (lf 11879686309) (lf 11879686309)) (node (lf 44535388921925) (lf 7896125303430559924288) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506789388457) (lf 5682236762817187397644) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1543675923) (lf 3424615) (lf 7674737355146901635140) (lf 1543675923)) (node (lf 34638441930775) (lf 9372080991117006307372) (lf 34638441930775) (lf 34638441930775)) (node (lf 14430134419) (lf 9298140914424935563348) (lf 14430134419) (lf 14430134419)) (node (lf 1958119) (lf 8117243010447808053262) (lf 1958119) (lf 1958119))) (node (node (lf 12550627467) (lf 102263507337262) (lf 12550627467) (lf 12550627467)) (node (lf 1581229) (lf 7822257255745224917044) (lf 1581229) (lf 1581229)) (node (lf 52233044189267) (lf 1022405085873045518) (lf 52233044189267) (lf 52233044189267)) (node (lf 1040503) (lf 8117504222524730900500) (lf 1040503) (lf 1040503))) (node (node (lf 88255274378863047984037892) (lf 1026926277083037760) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13624729795) (lf 8043735279319965663286) (lf 13624729795) (lf 13624729795)) (node (lf 14832771233) (lf 1022413883442593828) (lf 14832771233) (lf 14832771233)) (node (lf 3162371) (lf 7674566195271317061658) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1138699) (lf 3293509) (lf 8117396146029278461990) (lf 1138699)) (node (lf 1450033) (lf 9297969755648862617644) (lf 1450033) (lf 1450033)) (node (lf 8707800064226900869260) (lf 9371909865326282195008) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 811051) (lf 7305586270103599759372) (lf 811051) (lf 811051))) (node (node (lf 46732801155093) (lf 3539315) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802505322647) (lf 954865381221548078) (lf 135802505322647) (lf 135802505322647)) (node (lf 121510599237829) (lf 8486529212276024311894) (lf 121510599237829) (lf 121510599237829)) (node (lf 1085498367919587536) (lf 7674566188674247294990) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14832377997) (lf 864790093427638324) (lf 14832377997) (lf 14832377997)) (node (lf 8523358271) (lf 7896125296833490157620) (lf 8523358271) (lf 8523358271)) (node (lf 1810525) (lf 1022407285298987028) (lf 1810525) (lf 1810525)) (node (lf 974953) (lf 6789122477532624715798) (lf 974953) (lf 974953))) (node (node (lf 88859811120682653817520134) (lf 1080976068271767559) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412634141899923931268) (lf 9371972910223507357750) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859747) (lf 1044959919260631078) (lf 1859747) (lf 1859747)) (node (lf 3244301) (lf 8191291202118238208026) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 548871) (lf 3227925) (lf 8560289133987883630618) (lf 548871)) (node (lf 1035920284480454790) (lf 1144026463994478599) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12027664485213765386246) (lf 9372026953419035902006) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 107598678076773038304280612) (lf 1022431476434206768) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 10403029131) (lf 3293511) (lf 8560262118987189125158) (lf 10403029131)) (node (lf 62125695672361) (lf 9297978762848117375020) (lf 62125695672361) (lf 62125695672361)) (node (lf 14966989003) (lf 8486529200181396406336) (lf 14966989003) (lf 14966989003)) (node (lf 2056429) (lf 7231817308207136849932) (lf 2056429) (lf 2056429))) (node (node (lf 12147925139) (lf 3449251) (lf 12147925139) (lf 12147925139)) (node (lf 9076653869361651826838) (lf 1135009369000722478) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510330671253) (lf 9298194958719975735382) (lf 121510330671253) (lf 121510330671253)) (node (lf 1085497268139327664) (lf 7674638246268285353998) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1810573) (lf 981883683739484212) (lf 1810573) (lf 1810573)) (node (lf 69823216705583) (lf 8412670159695316156468) (lf 69823216705583) (lf 69823216705583)) (node (lf 1567303803656110156) (lf 1022425976996937748) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 7986683961) (lf 7969714098252183502870) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 1597579) (lf 3309861) (lf 8560118000500578123808) (lf 1597579)) (node (lf 11879653543) (lf 1035945571099918422) (lf 11879653543) (lf 11879653543)) (node (lf 7047028805) (lf 9371864826031473524794) (lf 7047028805) (lf 7047028805)) (node (lf 65427989127207) (lf 1022424880303865918) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 13758734477) (lf 3408215) (lf 8191327243009885143088) (lf 13758734477)) (node (lf 1080969475564830864) (lf 7896125292435443646508) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 1712209) (lf 8043744298613848326220) (lf 1712209) (lf 1712209)) (node (lf 8389501029) (lf 8191147079233580695564) (lf 8389501029) (lf 8389501029))) (node (node (lf 963870385950048390) (lf 3539327) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115288719513) (lf 1135023662652096558) (lf 106115288719513) (lf 106115288719513)) (node (lf 103367511405016791359471638) (lf 9298240002412830916708) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023603) (lf 8117540248023215046670) (lf 2023603) (lf 2023603))) (node (node (lf 6375563279) (lf 1080963973643681797) (lf 6375563279) (lf 6375563279)) (node (lf 1581121) (lf 9298194940028278063156) (lf 1581121) (lf 1581121)) (node (lf 2072797) (lf 1022438071759241238) (lf 2072797) (lf 2072797)) (node (lf 2072701) (lf 7674674279463350894614) (lf 2072701) (lf 2072701)))) (node (node (node (lf 581639) (lf 3309873) (lf 8191327234213792120864) (lf 581639)) (node (lf 90067113590792198824411146) (lf 1080989262411497479) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107521035) (lf 8486529196882861523002) (lf 6107521035) (lf 6107521035)) (node (lf 7047274569) (lf 1022438075651555408) (lf 7047274569) (lf 7047274569))) (node (node (lf 9731956877) (lf 3342685) (lf 8117504242315940200504) (lf 9731956877)) (node (lf 11363716797751741530148) (lf 9298140892434703007788) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 5839167571) (lf 9298239989218691383372) (lf 5839167571) (lf 5839167571)) (node (lf 1957999) (lf 8191020979543525720078) (lf 1957999) (lf 1957999))) (node (node (lf 12416393365) (lf 1035922481221517356) (lf 12416393365) (lf 12416393365)) (node (lf 12953542829) (lf 7084369478396991160372) (lf 12953542829) (lf 12953542829)) (node (lf 9076798001593970114710) (lf 1022418279878557708) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852564565) (lf 6789194534027151147028) (lf 7852564565) (lf 7852564565))) (node (node (lf 11208532131) (lf 1135009369739460666) (lf 11208532131) (lf 11208532131)) (node (lf 12953526449) (lf 8855301946572114755638) (lf 12953526449) (lf 12953526449)) (node (lf 14967070935) (lf 828750299010629664) (lf 14967070935) (lf 14967070935)) (node (lf 1040509) (lf 8191291199919214952470) (lf 1040509) (lf 1040509)))) (node (node (node (lf 1187973) (lf 3440955) (lf 8560172045895129923620) (lf 1187973)) (node (lf 15906218125) (lf 1144046255673950320) (lf 15906218125) (lf 15906218125)) (node (lf 51132727140365) (lf 9371864829330008408128) (lf 51132727140365) (lf 51132727140365)) (node (lf 1080992019110232232) (lf 7674485122781442850828) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 10403094675) (lf 3441003) (lf 8560280156475442823248) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 1135006070465789998) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48933972369429) (lf 9371972926716181774420) (lf 48933972369429) (lf 48933972369429)) (node (lf 7584161873) (lf 6789095451536813932558) (lf 7584161873) (lf 7584161873))) (node (node (lf 10805797005) (lf 126452763508782) (lf 10805797005) (lf 10805797005)) (node (lf 1135012671697354924) (lf 9297996781644673400884) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 104576584825608357357895706) (lf 1022421578547707918) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8523800663) (lf 5903651740395191353366) (lf 8523800663) (lf 8523800663))) (node (node (lf 125906229502117) (lf 1080969471201902599) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042021443) (lf 8412679167994082541622) (lf 55531042021443) (lf 55531042021443)) (node (lf 122060556337312) (lf 1022439172210409508) (lf 122060556337312) (lf 122060556337312)) (node (lf 3514795) (lf 8117360110635189665818) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286739) (lf 3162391) (lf 6494001599448057430048) (lf 286739)) (node (lf 1384489) (lf 1026937272333533268) (lf 1384489) (lf 1384489)) (node (lf 14430052551) (lf 8043645209526441345082) (lf 14430052551) (lf 14430052551)) (node (lf 134705812644005) (lf 1022439173015715888) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 11476787339) (lf 3490125) (lf 7674674293757002055728) (lf 11476787339)) (node (lf 91882494582086001678942224) (lf 8486340038001930223660) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14027382927) (lf 8855473088855513284672) (lf 14027382927) (lf 14027382927)) (node (lf 2056431) (lf 7010483400919983849484) (lf 2056431) (lf 2056431))) (node (node (lf 14295670933) (lf 3391869) (lf 14295670933) (lf 14295670933)) (node (lf 3825655861) (lf 963875879145439278) (lf 3825655861) (lf 3825655861)) (node (lf 9002984002601856041108) (lf 8855464095949909688410) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 974899) (lf 7010591488410552565774) (lf 974899) (lf 974899))) (node (node (lf 4228128795) (lf 1135006071070359604) (lf 4228128795) (lf 4228128795)) (node (lf 8523341879) (lf 8043744285419708792884) (lf 8523341879) (lf 8523341879)) (node (lf 14832853197) (lf 1044959918052671508) (lf 14832853197) (lf 14832853197)) (node (lf 860217) (lf 8191093041535610290198) (lf 860217) (lf 860217)))) (node (node (node (lf 7158066364012550996100) (lf 3309863) (lf 8117423164328507850784) (lf 7158066364012550996100)) (node (lf 12416524453) (lf 1135024762768031830) (lf 12416524453) (lf 12416524453)) (node (lf 13490512069) (lf 8855392020763685584954) (lf 13490512069) (lf 13490512069)) (node (lf 108203214782563297027211302) (lf 1022425980218163268) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 79174434898054) (lf 3539287) (lf 7231979461982978293816) (lf 79174434898054)) (node (lf 3959857203) (lf 9371864818334892130348) (lf 3959857203) (lf 3959857203)) (node (lf 12396716465226405969936) (lf 9298122895628379537484) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8389500973) (lf 7674674273965792755724) (lf 8389500973) (lf 8389500973))) (node (node (lf 3825410071) (lf 819749699107340332) (lf 3825410071) (lf 3825410071)) (node (lf 833265998702641304) (lf 1080983764853276718) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 122610110881943) (lf 9372026979807314968678) (lf 122610110881943) (lf 122610110881943)) (node (lf 1859795) (lf 5903633724897170210836) (lf 1859795) (lf 1859795))) (node (node (lf 6375858199) (lf 1135007170581987382) (lf 6375858199) (lf 6375858199)) (node (lf 4362592305) (lf 9372080995515052818484) (lf 4362592305) (lf 4362592305)) (node (lf 16980353229) (lf 1022405086678351898) (lf 16980353229) (lf 16980353229)) (node (lf 2089087) (lf 8560117995003019984918) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1630343) (lf 3473717) (lf 8560289137286418513952) (lf 1630343)) (node (lf 1417261) (lf 1144039658604183652) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 8855473085556978401338) (lf 13758980235) (lf 13758980235)) (node (lf 7047258185) (lf 1022438076188426328) (lf 7047258185) (lf 7047258185))) (node (node (lf 10805715085) (lf 3391845) (lf 8191327247407931654200) (lf 10805715085)) (node (lf 12416622757) (lf 9298185928430976794668) (lf 12416622757) (lf 12416622757)) (node (lf 6107586579) (lf 8412679184486756958292) (lf 6107586579) (lf 6107586579)) (node (lf 8523735143) (lf 6493929531958414721038) (lf 8523735143) (lf 8523735143))) (node (node (lf 14564139161) (lf 1135001673158066220) (lf 14564139161) (lf 14564139161)) (node (lf 1532085) (lf 8412535051706494795828) (lf 1532085) (lf 1532085)) (node (lf 14564384981) (lf 1022435872064864268) (lf 14564384981) (lf 14564384981)) (node (lf 16980549845) (lf 8117360107336654782484) (lf 16980549845) (lf 16980549845))) (node (node (lf 8338730055520019054755) (lf 1144016568994218042) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 869299194036617376) (lf 7896125297933001785398) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 14967087313) (lf 1022425977802244128) (lf 14967087313) (lf 14967087313)) (node (lf 1040449) (lf 8560262110191096102934) (lf 1040449) (lf 1040449)))) (node (node (node (lf 1253521) (lf 3350935) (lf 8560280132286187012132) (lf 1253521)) (node (lf 26941189316623) (lf 1144052852273938439) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724082829) (lf 9298113881832055013440) (lf 114912724082829) (lf 114912724082829)) (node (lf 893003) (lf 7674512144379207122956) (lf 893003) (lf 893003))) (node (node (lf 12013723795) (lf 3408241) (lf 8560289170271767347292) (lf 12013723795)) (node (lf 105015777091751) (lf 918834384642424878) (lf 105015777091751) (lf 105015777091751)) (node (lf 51133264076821) (lf 9298239993616737894484) (lf 51133264076821) (lf 51133264076821)) (node (lf 111225344864161882050265136) (lf 8117261024846317568014) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1269901) (lf 131950455947310) (lf 1269901) (lf 1269901)) (node (lf 4362592315) (lf 7896071253637961613364) (lf 4362592315) (lf 4362592315)) (node (lf 122610245066907) (lf 1022435872199081998) (lf 122610245066907) (lf 122610245066907)) (node (lf 7986667575) (lf 7231817313704694988822) (lf 7986667575) (lf 7986667575))) (node (node (lf 8412526040113556504708) (lf 1144019867394883648) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926090784102505085681668) (lf 8412697182392592056374) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 827491) (lf 1022421580158320678) (lf 827491) (lf 827491)) (node (lf 3211529) (lf 8117396139432208695322) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204357) (lf 3277089) (lf 6789194540624220913696) (lf 1204357)) (node (lf 7046766631) (lf 1135023663256404052) (lf 7046766631) (lf 7046766631)) (node (lf 15503909063) (lf 9298023806540972556346) (lf 15503909063) (lf 15503909063)) (node (lf 9003074085041039229092) (lf 1022424879901212728) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 7453250302387237781643) (lf 3260753) (lf 8560118009296671146032) (lf 7453250302387237781643)) (node (lf 132504104607917) (lf 7822284272944942678060) (lf 132504104607917) (lf 132504104607917)) (node (lf 14966907023) (lf 9372026958916594040896) (lf 14966907023) (lf 14966907023)) (node (lf 1859755) (lf 8191075021639542636556) (lf 1859755) (lf 1859755))) (node (node (lf 5838921751) (lf 3506557) (lf 5838921751) (lf 5838921751)) (node (lf 4362543157) (lf 1135012667535654958) (lf 4362543157) (lf 4362543157)) (node (lf 52232775721031) (lf 9298194960918998990938) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023669) (lf 7674701296663068655630) (lf 2023669) (lf 2023669))) (node (node (lf 6375612439) (lf 1144013270459334708) (lf 6375612439) (lf 6375612439)) (node (lf 140200686117047) (lf 9371909858729212428340) (lf 140200686117047) (lf 140200686117047)) (node (lf 14832853205) (lf 1022413882503069718) (lf 14832853205) (lf 14832853205)) (node (lf 1024123) (lf 6789194535126662774806) (lf 1024123) (lf 1024123)))) (node (node (node (lf 565253) (lf 3457325) (lf 7674728328156437577760) (lf 565253)) (node (lf 15637881001) (lf 1080983766396960858) (lf 15637881001) (lf 15637881001)) (node (lf 14027399365) (lf 8855401027962940342330) (lf 14027399365) (lf 14027399365)) (node (lf 135805189808295) (lf 1022439174357893188) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 3288473615) (lf 3277145) (lf 8191210153817619808312) (lf 3288473615)) (node (lf 12550840499) (lf 9371900847131911159852) (lf 12550840499) (lf 12550840499)) (node (lf 16174948553) (lf 9298140910026889052236) (lf 16174948553) (lf 16174948553)) (node (lf 16175177933) (lf 7674728317161321299980) (lf 16175177933) (lf 16175177933))) (node (node (lf 5972893717) (lf 864785695515344940) (lf 5972893717) (lf 5972893717)) (node (lf 11585104751532957909034) (lf 1144039658134208558) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 118211661586583) (lf 1022395190134030348) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007157) (lf 8191048004439824875540) (lf 2007157) (lf 2007157))) (node (node (lf 1319065) (lf 864793391962521658) (lf 1319065) (lf 1319065)) (node (lf 4362477601) (lf 8486340043499488362550) (lf 4362477601) (lf 4362477601)) (node (lf 8523604059) (lf 1022418280818081818) (lf 8523604059) (lf 8523604059)) (node (lf 115457101795695841518534718) (lf 8560145016600784257046) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 598033) (lf 3424567) (lf 8117360116132747804708) (lf 598033)) (node (lf 11068532857727317475340) (lf 1135033558861054054) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14698504387) (lf 9372026955618059157562) (lf 14698504387) (lf 14698504387)) (node (lf 132506789404873) (lf 1044959922884509788) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 14027202705) (lf 3539301) (lf 8560289150480558047288) (lf 14027202705)) (node (lf 9002839869819446395028) (lf 9371981911925203976236) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916691) (lf 9371909876321398472788) (lf 14295916691) (lf 14295916691)) (node (lf 17114734831) (lf 7305586271203111387150) (lf 17114734831) (lf 17114734831))) (node (node (lf 50031738707979) (lf 1144008872412823596) (lf 50031738707979) (lf 50031738707979)) (node (lf 12953493677) (lf 9371765743541136310324) (lf 12953493677) (lf 12953493677)) (node (lf 14564368537) (lf 1022398488803180558) (lf 14564368537) (lf 14564368537)) (node (lf 16443416757) (lf 7231952420594004721684) (lf 16443416757) (lf 16443416757))) (node (node (lf 55528894308389) (lf 963875882299736128) (lf 55528894308389) (lf 55528894308389)) (node (lf 13356277955) (lf 8855355989767643299894) (lf 13356277955) (lf 13356277955)) (node (lf 14966988961) (lf 1022439171941974048) (lf 14966988961) (lf 14966988961)) (node (lf 8389533761) (lf 6789122479731647971354) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 1646745) (lf 3195205) (lf 7010591501604692099110) (lf 1646745)) (node (lf 91277957943850287122169894) (lf 1026915279751725100) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121509793800333) (lf 8486466149786613104704) (lf 121509793800333) (lf 121509793800333)) (node (lf 909387) (lf 5903633720499123699724) (lf 909387) (lf 909387))) (node (node (lf 7748434236364146507923) (lf 3424627) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 1144014369366392878) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400632852) (lf 8855419057754612645974) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057856689) (lf 6789122473134578204686) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1319061) (lf 139647037456430) (lf 1319061) (lf 1319061)) (node (lf 69823350956087) (lf 9298023803242437673012) (lf 69823350956087) (lf 69823350956087)) (node (lf 9224371956933029609626) (lf 1022399588717477908) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16577781975) (lf 8559982887014198624278) (lf 16577781975) (lf 16577781975))) (node (node (lf 56628540203047) (lf 1026932874152804428) (lf 56628540203047) (lf 56628540203047)) (node (lf 125908377182403) (lf 8486529194683838267446) (lf 125908377182403) (lf 125908377182403)) (node (lf 1876195) (lf 1022435873809694758) (lf 1876195) (lf 1876195)) (node (lf 3326217) (lf 8560145018799807512602) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335431) (lf 3457315) (lf 7010591498306157215776) (lf 1335431)) (node (lf 3825606697) (lf 1144030862041055239) (lf 3825606697) (lf 3825606697)) (node (lf 5436416071) (lf 8412634134196832010298) (lf 5436416071) (lf 5436416071)) (node (lf 1892455) (lf 1022438074040942648) (lf 1892455) (lf 1892455))) (node (node (lf 9887797121270329483268) (lf 3424597) (lf 7674737344151785357360) (lf 9887797121270329483268)) (node (lf 864788446778294416) (lf 8855301941074556616748) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1071971074081079438) (lf 8486457149184428113996) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1941613) (lf 7231871351402665394188) (lf 1941613) (lf 1941613))) (node (node (lf 819738705199775878) (lf 3408255) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 106115288719541) (lf 1135019264605519918) (lf 106115288719541) (lf 106115288719541)) (node (lf 65427317907527) (lf 9372081016405773746266) (lf 65427317907527) (lf 65427317907527)) (node (lf 2007219) (lf 7674728318260832927758) (lf 2007219) (lf 2007219))) (node (node (lf 1812127759) (lf 954863185486839862) (lf 1812127759) (lf 1812127759)) (node (lf 1144019871287689398) (lf 8855464075059188760628) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 16980353237) (lf 1022425977131155478) (lf 16980353237) (lf 16980353237)) (node (lf 2072827) (lf 8191147084731138834454) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1613957) (lf 3457327) (lf 8560181050895361425440) (lf 1613957)) (node (lf 3959791659) (lf 1144034161180262490) (lf 3959791659) (lf 3959791659)) (node (lf 15638077641) (lf 8486484160886587736122) (lf 15638077641) (lf 15638077641)) (node (lf 1908841) (lf 1022438074980466758) (lf 1908841) (lf 1908841))) (node (node (lf 5435957261) (lf 3473755) (lf 8117450199120411656248) (lf 5435957261)) (node (lf 12282388643) (lf 9298122878036193493036) (lf 12282388643) (lf 12282388643)) (node (lf 14027432081) (lf 9371972922318135263308) (lf 14027432081) (lf 14027432081)) (node (lf 15906676909) (lf 5903624714399380570126) (lf 15906676909) (lf 15906676909))) (node (node (lf 10268893333) (lf 981879285692973100) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124557991190806554) (lf 1135039055815114798) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8191327264458147414166) (lf 1022405085738827788) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 958517) (lf 8560009907512451268628) (lf 958517) (lf 958517))) (node (node (lf 12953329809) (lf 1026922978548154426) (lf 12953329809) (lf 12953329809)) (node (lf 12953575585) (lf 7527136373262611120182) (lf 12953575585) (lf 12953575585)) (node (lf 17114587355) (lf 1044959918455324698) (lf 17114587355) (lf 17114587355)) (node (lf 1148555360443678910) (lf 8117459187627968741398) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1187975) (lf 3227961) (lf 8117396144929766834212) (lf 1187975)) (node (lf 97318390243469) (lf 1135039056419192944) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132458688581) (lf 8043699256020504772672) (lf 51132458688581) (lf 51132458688581)) (node (lf 1080992019110461640) (lf 5903597691702104670220) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1812111379) (lf 3457383) (lf 8117459212916736180292) (lf 1812111379)) (node (lf 31339772698647) (lf 837768490630152238) (lf 31339772698647) (lf 31339772698647)) (node (lf 14698569923) (lf 9371927890719907987540) (lf 14698569923) (lf 14698569923)) (node (lf 2089199) (lf 8191029986742780477454) (lf 2089199) (lf 2089199))) (node (node (lf 14698111115) (lf 105562042269742) (lf 14698111115) (lf 14698111115)) (node (lf 2072769) (lf 7896044232040197341236) (lf 2072769) (lf 2072769)) (node (lf 52233044189211) (lf 1022407284896333838) (lf 52233044189211) (lf 52233044189211)) (node (lf 974951) (lf 8191291198819703324692) (lf 974951) (lf 974951))) (node (node (lf 88255274414891845003001860) (lf 1026926274868150279) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14161600707) (lf 8412670160794827784246) (lf 14161600707) (lf 14161600707)) (node (lf 14564335777) (lf 1022418281489170468) (lf 14564335777) (lf 14564335777)) (node (lf 3195139) (lf 8117288053041151606810) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1006739467) (lf 3342661) (lf 8191183122324250886182) (lf 1006739467)) (node (lf 35737416622125) (lf 9371756731943835041836) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707854109071898132620) (lf 8412697187890150195264) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 614443) (lf 7674521151578461880332) (lf 614443) (lf 614443))) (node (node (lf 10182836929063844724740) (lf 3252619) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 7010591510958326464662) (lf 963872580610506798) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134705007239381) (lf 8855464093750886432854) (lf 134705007239381) (lf 134705007239381)) (node (lf 1085498367919587504) (lf 7969714093854136991758) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1810593) (lf 864790088797028359) (lf 1810593) (lf 1810593)) (node (lf 34638576148527) (lf 9298077846437966217268) (lf 34638576148527) (lf 34638576148527)) (node (lf 51133398294605) (lf 1022408384810631188) (lf 51133398294605) (lf 51133398294605)) (node (lf 974937) (lf 7010483406417541988374) (lf 974937) (lf 974937))) (node (node (lf 88859811120685952419553286) (lf 1080976069815566412) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8412670170696942895236) (lf 8855473083357955145782) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 1022418282294476848) (lf 1876069) (lf 1876069)) (node (lf 3260685) (lf 8560226083593100328986) (lf 3260685) (lf 3260685)))))))
set_option maxRecDepth 524288 in
private def p32289 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e448654fa7a4922cec6838281022e2b547d3830f06ae2e9a7d3c6ed1f4d4926322908503ee2cb408b86ed1f9142163769084a48f491c6968c95167e301468481f70622045c7c852478fb22c5c5e48c9118f6045c32281f71f2949169229247162e0a04550524785060a2c53c5245992a2cfc13f8ad887bb128c25083dd08310f7e20c85fb07be1cd2921c73501ee025e34b8695012e456a920c79b0f3a310a91fc6ab03b2095291ec79b0f32347a91dc04f0a7d48e636887650f6d48de1d983b7204948d636986cf1675474e013845523a548ce36c8449094148c6031801f03d93bee77d8f81033e3f6a917cfdf1f12067c780522d8db248ae2598702a4530e1c1bf89b2a44f24bc495837f126148962f888638da21db40fb862c8fd71fac43152238e821a9c2f78797119a21244868609059613cc3d55221852e0924134485790ae219a90fc11710af241c42b82e6a43b213c41bc8f1106d486e01c803f097a120a90cc6d90972128a90bc1f720ed43fe12090fea36f1b648db5215873247c2909c4cb0b661592908c5bf02c514ae2958734a41f122c2a0520983b24822901c1d92405483615782c6a4171e74120837f066d47f68ca91fca4131aac2f78749055a0c343039207858e234e46988f1109d463611f918ca40b0d8414f52038e9217bc355827f0476181c900c25523ff23444838834a3fb0ab418682e4a2970904157914b066d47ee41f8868a393241c26291c8a233446438a51f98b8217a28fbc2111bf947568ea805ca3eb01748ea809ea3e712cc37e51f18dae1efa8f7c039007a1bfc3498268a0a300f401f90512102180c83c51ed8daa18ea8f5c6d9237147a626985970a21479e15e8300a3cb23c446951e387120e3c5d851e191fe1fc402e51b3895a46cc02e51df91a2241c48951dd828601ea407c909101d46ee0a591ba91eb244447a8714a3b728cc3e589d8a3b303040da48b3916620164858804a3af017404c91d5a3821fba89bc81503691fee89b87faa3a7106425251d1855e0acc5aa51cf920e215a8e6c7492397241c8e4c8f70e29212e488884aa38f464c43451c58ed6148c8a7862aa3870124027849ea383242c3fd51bf87420c028dec14d2377035403d51b989721bf28dbc4b90e0546d688088548fe701743f988b6a36746cc3f848b5916a46ce47f8894a3630a6403d482391fe208a8d7ca4f14a201ea8d6c7a10f4a0e828d5c0cd00f546a6261807aa34f053c03d51a5853a0a6c03d51a3847e0cea8d0c12f027a1492289c33b233a15aa285c50b0e3a144a8cfc79b0566054c8858565233b21b443988c2a3371e843b886db0f7d46263b79188a2871e8c8a151418f3e4502454c9071151466606b807aa32f21cc436519590b2464e47888dea2971a048a58868a2931e741c19148a3231e741598381066d463e88a890ca31b1e741b59148a2471e741b78153231a0ce433f9122a31b0dbc87a518b8d2a1cbc2bc5189822e0baa8c3c3f5005d1986330918584660cca8c1c7a5057a0e4c1a151818966127a8bfc44908f145f621d807aa2f71fcc02e485f91fe217a8bcc2310ccd21864648860a2ef132c2925175837617928b9c6330cc91fae3f5883291d323a4340490f8dae1ef23f2c7e5121d45c635c84bd08fd45be1fc84789173247445c516d8dae1f0a8b5c0ed024d151626a84d7005d0a9611a829e85430a9403882a08a7f1514392853ea2d31b6434e516788aa1144017462f8be218ba8b2c5f90dba105c3bb863ca2b311248ac51638ee61ef28b0c5f90bfa081a471c7eb11c61a02472c68104ee2394488883aa1e7089c14f48c1918243cc89047e78fce23028afc9111175444e88988baa2bb1904316515b8bf617f4017488d91e222328acc6c52259455e264857f0ac52106055849e8fd31fa44205155907a241c46e5153848209da8a8c23b050209da196c32d0d01453e46f88f11155453634088bf229723c4474514985660cda8a3c24105660cfa8a2c145023d450e3a785950f5945062cf874f0f5944fe45c891d121920fe478883ea27b1e64120838704f61edc41f88f1124544ee0728110840b013410247f391da1fca89cc03d044a071c0f651379216204a075c4d90ae903a607580e90e6944d615a8302a267071c0f551318462199281fc5f70bf60ff281ad035207e107481e50358842109c81a512f839a0932249c493225e106424583d708f144be217843108f144b63d282490d390006006800109e20fba895c21304424052894c04d045201ea2b8c5710d3920864858820a24f089402681c70411449602682270415220648488808e131e5c431886b0fd61f9c48688c10aca159c384866f0f55448e3898568a2431e643b4838f0f6d447e21f807aa23b446c3d5890d0fd6218c47983370cfa1c5288dc66b0ce21c5419b911991ee241c433511789a61634884c7a30b7a442288ac91d10c5444e3f2891ea1fb17bc3a486ab21f944462fb8614a21f1dec39a510d83a209f412a510b82a60cfa2e3c7a309b2171c884c4530ae5441e3d184d90b8e114c2bd51058bee0fe430e5103923e44064888864a1ff0abc19b50fd83b2182287dc43b0ccd43e6340891f065b2444472432b865a01d419550f78f3613242c08562a1eb1e6c0a9833a9237247448d50f38fce2492878c7750f89198603780750551197e32f80790cc1) (ReplayFast.packedGroup 6 0x247446c4897923a2292429c91d10a5004e476801290f723b443d482591da20923ffc8ed0ffd21164768844910b23b444b47e191fe1f8243cc8ff10f120b647f882c900f23fc403487391fe221242ec87310b921464398850907321cc41c48ad919622b2451c8cb1145223e465888e91a323c447441c591e20712464c90712092136483884c913f241c44f48c7920e2342437c86f118d21fe437887e913321bc44c48479192211a417c8c9105d209e464882690ef232449447df92161f7a43ac90b10ed091e48482468c8f24243234829921220a238ac8fd0e2920c647d8714903f23e438a481d91e61c52340c8eb0d011fde473868087ab21d41ea42479062091a0e2c81f03891fd640e81c480bb1fdc02e47ef8fea01723f6c7ef00b91f8e3f6805c80271f8c00947e18fc2004a3efc7df002521b64368873124e1eda7d7c6c90be2457245dc5b70712054c19c87130f320cec33f870f0cf21edc48f8911117615aa19bc79d066d0cfe3ce833e86731e7419c433d8f3a0cf23d5c7970f551ede3cc87b68acf1e6c2b3456b8f3615aa2b1c79b0ac515963cd85648ad31e6c2b446078bde181a304c5ef0c113ea602591449f4f1e848f84fa58bf247b27cbc4b324653e4635b922c9bf71adc90d4d998f4245b2487c7a1121d2e963d09162967308941024b35807644ea4d5c04b22d503ae3d180ea91bf08948994207809a081a104c04d04110836026820c8833013c20c47c18f421f023dfc7a10f7d1f0e3d087c28f7b1e843de47c58f421f12432c7a121e1082e026820a83d700f40f545778f4615da2bac7a30ae90d0e3d283428af71e8c2bd45738f4615ca2bcc7a30af1073e2fe81ce87c317ec1f0463d8bf218f2090c04b0241048e0258122824f012c093412580960492057c049015d02a601c80a8822300ec088411f8096047a30bc5f70c2d186e2fb861a8c7717e431d46398bf218e20f4c03d03d107c601e81f083db00f40f641ef807a07ba1fec03f07f90fee01f83fa880300fc20043ff807e0ffa201c03f080518662fb86188c3b17dc30e47ad8f3e1eb2431c7972481215e3cb923c907b00f491847f18f46462a189c04d22c109ae01f903e837f301413587f10d121a1c3418af317fe0c4c3ea8643178e2fe435f8a8504762fa42e2851d0f8606fc1b483950bce17a45dc857d0ab2445c5f885b50e13054c38490f486271fc43448683024a1f545e3851d00e206fc1898667203a49347d0451d8b8a0f7428e849a862701c41894819880a171424d47f1980e1f2c5e381bb0fe109ae602826b0f8e1b7c60347f1879e0d241d2426b980a26a413580710f8e1e0460347dd89962fc23c0c7a10b8a1ef41ee8723011d191e3ee80128c2b031459d451d815e009c20c426b8cce14743e987970416049403d80b104d6185484b8fa720ea3e843ea87c7042a1e045ff8be915e62f1c60386d1037e40741e78195072a2ee412088de8c2b049410586670c2a1e3c3c690711f2e20640fb88628c2b2ffc3218bf90bee1e3c3c69071212218a42ac8615211909ae18981250416199c1358af317fe190c5fc85f70c8e1b445f489ab134e088405887970f1e1e343ea87c7178e301c0df83cf06d20e545dc883d0c521fc442b8fa88fe3045402e87f111fe205444a81b5095a408a41ec2411f2240440c9818b107909ae18981250416199c3b187970f1e1e343ea87c710ca09ac40ccb391032190c3148d991f522cd442bcfa50ab218563a9841907ae1852135c1f704d609b46828c8f1a5e045c7d18395189e0acc42b919090cb3e4440c838b022e41dc63c8d0b1a0a06fc1ca86d1202230dc0c9818b048220f619d91fb04f50c4e092820b0cce0c4c5798bff0da21d7c5f489ab134e02c43cb87d50f8e2f1c60381bf079e0da41ca8bb9048220f4109826f174a237c7d78fc91dc21e4409c8fcf0ab2219459d8fc290cb2fa424b911710ca3f4a5d2d0270f22237246fc1150be226ac4d3818b032e0cec43488f111be18ac2e290e91677107c8d948dd97d241242ac85c5222e413c432c5b517e120f62f88f950c5a405446d818b1222219419d4313824a082c33387d50f8e0c4c7ca908105ba206441e8863822e341241ed0831bf61b4443188dd120e20f408b8b3b18f2342c13d8395048230da59dc117032631e40df90149033045c59543138faa0c4c0fb8d05191e045c7d7830f06b22e92189c21301622c545958291037e045c4238faf1f1a2324189881903692b567f5901d031a3c32047c0af011e024434e48f780ba03fc40287ee8a3b082c333851d15aa34b459f8c0511ee07dc0a28b3b0f1e1e3483d4b3ba1021e448434ad580de2b5459d814d028a492c60086451f4240740c581931fd63c3404680ae96772cec3c786e7211d2cee84b879121512b563ec908515aa2bd4140835d150d2b563ec908521962cec140835d15a9432e3229249028a432a842cb17179232440fb8645210914761058667024a01ec92388f70a3a492c60086451f421f3460481bf203a49360cb85c52159492e7d386451a0e045c8e8c6e71f313e9e83a909705be3e8247bcd2d167e301468481f7022e3e543c78f908a3b04947d38af518022fac1408645150e4214136834717760d5c3ce86450ed617c43668b550e7e474487f886910ce23c448388df11ee18ac38a86ed0a3a3f22865c6ed21ca)) (q (ReplayFast.packedGroup 6 0x45403a8bff228e2fa43b5866721ae421c0a6855717c2131c39e9157180a26b45eb90c52022301c36787cf178e43943db8923123e47948af90ed17f2454632183cb8d520f2a862c7170e4a45448625157822a44f48a3806f0f8e301c80886df0e4a14743e150d78f221e3486b5087a10e433a8a8c549029a155c4d68be122372f5c39e911b120f15fc48388ce935b12c42d185e68a3b1b7c5f48bff0be226b457986d121522f5c25884490a39451e5ff85532112301c3af86cf0f8e1f3c6028bc7037a17a42f290e5096216442cf87b717ae2fc45f09145923e44fe8af88cea27b16c45ff875f0b8a16f46038bf10d9e1f1c3e78c05178e43943db891f220243fe1a590fea1cb0e24872513ba27e1eaa899c6af0f5544962d285eaa23b009c057511b87c60fb45fc86bb2221442e1af8355073543fe45d8bb8a1e312c422486bd0b3a45ba876c74d0d762cea875c5730d121eb2874c4b10892126a872c34b1771434630290cb89ea430e45188d4a15b1af43a983f92221045608a85b1103342b460385b90b6e20645f450ad8b624044844872517d216d486148fb8d76450208ac11509622f5c5ff875f15e61b442f89091215a301c3cc839111f61f1c3e789231242247c6028bc722be432c5f88453222e16445f0857306b60d2c39e84c516a62ee415791caa19711144678be122821a7c36188d104762a12856cbff15e6045484884b117ae1b442f886df202242243e1872517d242a460290ad218b2fc47e4c4531f9142b65ff85f115e61b4408a84b117ae424436f87c320221c948448be92152301409287230f4212ec8568be10ab243142a5857f21d63f342ee8193208d42b65ff91410d761b0c5fc865f06be190c5e382a121ae0ecc85650c597d22f842ac854b219e3ca43c7808f21da1aec32f50a98faa2f1c1ca8bb9048242a4861cbf108a6409a854c6ad0f2e11148a6907ea1231714847cc070f8e1f3c602908d86be2f1a844c6df174916a636085a90f59421e3c790eca10b1b042d787aca0ff132c2c1907b888a158a824c58f0ae540fe34887bca04f164c2b949a7846a198a494c6bb0e9a24762d387ac920f13d41eec89f1179045608a83dd11bb1dcc2e1901087bb045460383dd0b6216dc40ccbf108a613642b985910f8e30123eec7ef108e0a4a24ec53f0a7a137408f445d8b7613642b943dd95e6301c1c88bff11f6247c880915f12461e643e387cf180a2f1c22e8b3b0ea20d2c5a988f317710f2e1f68604837f1a9c3d54115837e0f7424e8c05079640545ff8af30da2045434186890d761f7208ac1bf07ba0f2c80a8bff022a190c3c78bf90b8a206208ac3cb0b8a06fc1ee8115079706fc1ee849d180a2ffc5798c070f320e4447d8923123e457c22e87cf16762f1c3a789290ab20f2c2f543dd97d226b42d885b90b6a301c5f886df07ba114c065851c893b06fc80a902717fe26b43ea8bc7093a190c3c78bf90dbe17141ee881901961a2428e4819a24a2ffc808907f0e2e18a48889023218912760df901517d204945ff8af30da2171486b8fd3022a1e443418689093a1f0c40c88db06d20f141ca8907220223745dc871303161e06120833e822b06fc80a912517d204945ff8af30da2422487490d71fa607d43c8811521da15643c089070996445c5f84781935a269c48e86df01621e02813c7c7180d405611a86669f871714808449d8d121a0c3b5862b080a126a22fc691093906fe5f489ad037e117c2d885b517e2164488b85590bc1117e4d681bf08be2ffc57986d11f861a0c34486bb0cbe1f765fc864317d217143de90d709361c943c88405120e3f243ee4fc3935a06fc5ff8fc30c7e190c5fc874d22221eb430b9127202a408c3c6878f20f618a4861502387ae106280ac4fd0ab13f0e4d681bf08be1b7c2e2879f17d22ffc57986d1135a269c3de83dd0e2e1c8c04787ad00e203247e1820b0cce413c84490e921ae42b409c81f50f22185448350118dbe1ef27e7c5cd0f793f0e26384cb1f9e2f8222fc9ad037e2ffc5f48af30da2301c3cc85b9072223ec4918921123e22a48af8fc308bb47945ff86d10be21a7c35d86c10d86197c5fc8bd7150a1cec321823b0c0a23441f6845f08ba11145f090e71f9f16545f84fc98b2215ca7e1cbe90b722ffc3b589a716761d3c3a68be10cbe2fe42ac84c70c86152c86890a9120e439410f91a10c292cee3d689298b4645042c88bd717c22fc4467c445119d18560238614923b011c59d4911806247d2289c79d0a25242e3cb911c8e1308fc384408f8092023a484c01b23a5241e2f891c4920b0e048cf466d8cda446a47fc6d32279124e027849291fb1e7488548fb8f3248e247cc7a1242923ce3ce90fe91e31ae491048ed846646ea475c799242523a63ce91a291cf1b348a848d986fe451a467c79b22ad0006212800086771e7419d46058bde181207fc03301fd18ae2f8862a83bb00d40ee41df806a077a0edc03503b50fce01b83f287df00dc1f743f1806e0fc204ec031013902660188098813700c404d409f8062027a08cc043023107ee02281fa83fb01140fe41f9808a07e2082c033020907fe02281fe820700cc081410180660402204c0470811102e023840a880f011c203440d808e1032316c5f10c592276488889c91972444467481d923a20721eac91d07a91fd648e87f4914b) (ReplayFast.packedGroup 6 0x2072988c7a10eea4c3e15a8734a61b08fc19b517f896245fa16ac2d50a154c2e32486049197232c48141e78d7e079a984d22503ee2386470885d05d509ce13981f8a60f0b140ed40ef81e203bc39a5305804a03240574483828a14cc090447b89061a2423d486181fe0c74430880a83f718a40fd530381864c0644a84aa8fc700c405f87e288e7182c23983fca5bb4b743f640018002026a97fc4410cca187433392fd8d66199297dc5d90e053f063aa861c894703e416284f10a1e0b5c5c3445f88be128a423c04700863f02147c7ef108e0a3a97cc37b06da0dcc5de52a180ea4a8297bc7170e4a143297ac6830d2211fa979c5ab0a194bc621091e0a5df01e415343078eea1f0217fc3070e4e0bfa976c13701ba146c08c52eb83820154417882703fa190c0ef450389f6140c39a52e9a326207a15cc2b9057e0cba966c0c7259903ce0798734a5cf037408041cb839607b2308c6110cd14b9607f800901314b8602c80570016003c97042ed85f20bb439a52e390461ff404c52e181324a9408052df81be040296ec80502014b6e02c805b03be041496cc82710154b5e16f81c103f94b56398872306094b4e11781eaa5a30ab418682c6a2fb00fc8be52cf818646ca966c08501514b2e2d2916ea5930acc48552c7816e02d480c52c5828e0b4419952c3818602e477a4f43806600dc01a8f429bef38f46fb86291ca54b0606591ad011d4afe1788124a57b132c2638cdea5770bc40a18330a5731cf439f8b8ca56f03dc0175023885e408a12fc25f03d54ad6065829ea47b164c91e510f8f4a0af488752b382820492958c6dd040618f2957c7cb190148f691e85c51a3a169c3e38d1aa55b0e44955c6d30f6d4aa60cf8ef8a4bf0dd492f5247855a491a92dc74324b54a9e2639258a2671d0c89952738d5249ca952c7ff10114a8e1578338a54301bc153523d8b4e48f2946c44508d9497e08b876f253948f6950925f25421714699923d06fa1f9c4928b3f0da61edc3b3928ca5431f5491e529f81da048294ec30d25370ab417352998eea0e643df52978d260d0a94ac24121e948f62d3923d192a17143e38c96a5271d5c39a523d8b4e48f2948c6dd0eee105c31c528f888219a2931c1d90e92181a930c2ad239548f693083490afa170493184cb245a30dc2ce81532479498e2be85650ac6054c2229262a4bf497c946c5c11a1149862e283490fce24942e085a5251a31546998d0907121d9c93087b6a51b15f43e387390fce245c92d8cc8a51717bc8e552898f8e2eb2943c75f23954a1615f8206a5070e1412088fca5031d5439a527f8176027a93ec775072e1b7c3df527b82a60cf293cc1d9058d49de2648564a4eb1f5464b527387da1822482c2b307022412938c6df0f8549be0fb9188a4db217438a526b8a9214928c5c6dd231549a633d8562a4cf1d148995265810a00ba931c5a5184549863698b3ea4bf132c2be8563088a1694663525d8eee18f292dc6ad0f55496608b92578a961492918c2b3246149562a584f4a4a71ab489d5251827e047a482c8c30fce465c49288fd0cf24482460c153120a159433c88c083cf079c30b524f8ed222f43f391cb124a19cc890524d8eee18ea925c76d249307dc9129195a32a0b92923c5f10eda472a920c757021e143a91ec5670aca11142658caca47308fc8c8523385664622918c2ad16c945de08b9176a45b132c2648cd2a443045c3b79176a4370acc19c5215828a0492909c8510e2947d6114820aa3e31d5c087850ca3db1d4c1fe51d38a9e4716268850c9f9b052c1984f299f9a064c79451bb8282047a8b1c4c722c5468e0f386bf0c394686226916ea123131c27a508f889a16642bc5049889a412208ac1152122461c847519f8962163c2f3518b882e126a8c3c7710db61ef28b7c6c5014e11fa8b6c74b239545ae8f286048a471014291511b87da1aa43a384c709ea228444d91e5112e1814291863f080a18e2854c5a10bd54236226858f02c215e2844c10f0572461c2885003911a22825ffc73b0996152c4834be98db61dc431e8639045619a25dcc153067112761158204822b423c24e8453022a12d484880730dbe40442508725204e15ea59dc1bb0bd112765f89091093a16d42db8be92112301a24ecbf1093a2fa459d8c051772301c3e7908c9773132c08a84b521221b7c808871717722f5e2d385e0977312d42a484330882155424d8be10892446a59dc49d17d2045425a909100e62ffc2f887d50f8e2f1c60386df20221f0c392839515e62ee436890a902a62f5c224849b094210cc21a9027200e1e34801449d822a12d484880772112103c2a88c07093a1f1c3e78717180a2f1c59d86830d12126a43fc3ef10fe01728b1c54b0a45458635d874d0f594576047849ea2af1f9c418490787da241a813c08d015d14763f28902822b42448ae8be9204e423c08a90910a3a301436f91570f8514765ff8115212245745f485f10faa2f1c80886df0e4a1f0c28e83c300de12ec57985e90bce1b442ac90a90b3a2f5a8aed089211d455e1af832b06a20e6a8a3c5490f2944f611b8662a1ff08dc33350ed8b421432872c52321af22a445e50c5842e4782843d13b0acd21b61c4886d11752cee59d919d21fd20663f788470521045689e88190229409e2da85b917e2301c4d6c45320221c948134115a27a))) (q (q (ReplayFast.packedGroup 6 0x4d49d6409d817a0272204c427081148f62fb928083f7085c0fd519f84364c1a482c5b1247917d62db89048be716f48cf43d58be60f520e2c5f503891fd62fa87f488e710fc23953c9827e4f22308c2310c2150d611b93dea6171a8498553298d664ca2958c7792561097e116825ea58f02e496352c3818a4b0a95fc143257d3f262de8fc891b31e7446c48f98eea23e245bc42f116d13f621c84fca3471d548d14b39838e2ce246fc03d11bd50ce11f8383066d50c60c981971e2550be43587e70ad14cb639f932c916704dc459542da7a618e2a15d19d0679444e88987b6a8531de431e51a78466469aa13c8f510aa0b92a12c43d0ab1508e1a9829ea8434694333541f80f201cc14f541d83820772153c6d9054d506e34484a087df00dc43c91e1000e0fbaa0cc0cb204d505e349869b0949505616281048ff71fec0da4be997d2197a02cc3b50369002602c80570011447e422881681eb034c07a4095846a447a049c09501261a72242c4850d394fbe3a993eea827112423f54118db2112435b869ca81f0abc9d8936f0591503635684450b0611aa8dac2b305d646d419b540b884613b4231887b90f60fba0aec7731f4d05660ae815922b5502635b8f97280f032c04750918b0a4242a02c6b5228109e63668278a80717c436488e2a803479430453ff8bf617dc1ff5135863e44d29fec71f06054fee35b82350df645f423c53f98daa18e2973c12b25cd4fde29c8120823f050c178811ea7eb117c81193d308921b7425053f387f64f4c1ec849aa7e31b7424e53ef8d66185a07ac475015103ce07a80f2a7db119c9f5c07f27d5441635e9104a7d702cc04d53e9886601ea9f3c5a107f54f9604080bf23aa4f429f1c023015d147628e8794a603478498040cf8882033a9f0c881080d033e0a680ce90f721ec2a653df829e0cba9eec5c10a814f6e21d83fea7b310d420c41ed83d24d2c0f653d7829e11042ac53d58a2a0492940c2b525014f4e1eb842f07f54f4605f846501354f3e040809a8b97172c3e053cd89a615e29e5c6b30dfd4f260728120a78f08dc19953c58faa3202978c04725e14f0e00b801d00f54b9600a801b00f54b8620f84aa904b4704972482388d2026a02dc3d907f9002602d825325c2077441188250ffa202404c800902014f0611b8664a77f1b7431d408b82664b7a044c08901161a729dec52f27694eee01981b51026205440293b9a3c200140805345844a4d1296ec03325b94ede019813708524b72204c3d30c521022131c3bd04c60a829b1c6b926c54ed60a2929e819f00e4067807aa76710741e9840707de21d444153b186da23ca9d7c6b323d5125624a84990d3911be069846f011602a29d6c0df058a03fa04ec2530139184621d8610a7570514297812091670404459854c8a6b14d40788120a75303b47d453a7842207040ef5157a2ae15a288fc0d7223d4e9628d8daca74702348ad53a18096013496a539f816a35b29cecd7b026e374a670c64519c1321e3228c86998317e4324864319820fb4674538f81ee456a9c6d38d1c72108c72551f7a71e47dc6f4413b827604cc6c5539b901204029ccc0c7272f0214057539581764e4e0408098a72304bc3ee538f843a085c6ed538d8856109c718538b8176030c6a652e5900a4b929c4c0cb054d0a3e375828ea70f4e1470882131bf94e1611082171bd514b6219852ca7071bec89e53818dc244f29bfc8d110d20cf29bec07100de0cca9bdc26f1ae94de603b807906654dde2ee87aca6eb327c3218c9ca6e71bb46ee53718bee17e411b866500ee0cca9adc5f70bfa4d6a9b7d11510914db670c8e1708ca351a6dbcdb71b620b146bc4cd18c063732667c5f70bf233443218ccea41f1c8c397920f0a854dae9b58e1b8f1a1e3c70d536b9c4a1e4472953698cfe15a29b3c5f70bfa08c40f650d18d520fb486853659b9a13c46e9536385321c0a135c5f70bf60ffc2d4826a89fb17dc2fd84fd07fd14b62fc85fb0a5a1062147c26f051d47f63b68373244a07dc8fe447188e24d8621b83fca6ab00ec9aa535f9bd2363c1628e2489d3472c2748604a6bb392c3768e10a6b708bc0f653599b9237041628d7a9ca339446e483b31b8939461da83b71bfd39067208e510a3636a29abc227040d4d56073808722b54d4e38d87aca6a3230c8cb8338a69f057c0ad802e83cf1d540f35173886a45ca3f9c7f30a994d3689c934526971afc8885349828a14cc9a3c4330ab145ce1159172916f0f5c1ff487b90f622da29dc453094114de29b853b0e692cd6114820893bf04fc59a493592fe24d40ec89dea68b071c0f445a98e9e16a224ec63d093a18e29a1c61d04624442985c73b26154d060649026a67f1be4379869ca67b132c2b5533b8732219299cc3951b314c761f6931c88ef143c23b850ca52713449495253a0fe160c9294707a34a1c1638386830e0947ce35b91f2a66f05040905335882e4a4499985470c7a3ea4115802904094cce20b87770a7944de8f09136a20b1d4c88240eb8b7603aa998c4530935232e4658606a65f16ec824532d862e4832995c46b094e1bf2994c6550daa1bf2993c5530bd12e9636b8ba4a64b1e3427a532391a2207a990c5c5230d484e96882ad24254c7e8f288bea63b1814235931b911e235298cc5bf0f794c5e11881f0a62b10ec2015313855a) (ReplayFast.packedGroup 6 0x16dcaad5561a2aa09eaaafc22b041555760fb86c8aab70e04159879d0992054ca5a856b223319fc33d911911f952d61c082b302a652d2aacc6a10502498c8ffd1ff247d555e3bc94f6aaab09f418583ceaaa7076493188d305954dbe157823f03b20cf49b782caaaa30e24986554f8b6e451495653258d56206227bd1cb117a158a1eec4f707ba158a40cc2af261a0764303465187da4c941e5431b855e08fc3ae87990bde1aac0ec881f0e2a479441b8851232e498c91f8257058e0cdc328864f017a0c6c1c38818aa9b0cf4aa5d1151199552615a831f060153060a9879d250652d443394c10ad5551e32a86feaa8b1dd47d355438d664442aa0c64324c551062cc9440aa7f445493d537f8be24dfaa9ec227054554ee3ba83971f4d4a561c29294a9970afca6554e58c7e539427a55398d6a1eb281fc5750aee1c9481f553785ce54d642e88aeaa670acca98d2a7098e54bea7a88a6a8cf52c4a33552d886e126a9f8c4170eee4fc2a16c6d5285923962f886d103ee2392a16c655285a4442a95c5ef10d2219c8f291cb0efa1812a6ac36f29a94cae35483ed088a1b5c35a890f0b62233c45f91e5111a0f2c31f932aaa53457c9344903920653d63ce910129e9549e3bc8fa4aa4b50fc35581d9075e5322a91c86725455026a048f90a5df01cc97755218b924042a8fc5ef29a554761b48fa6aa37029414f54f5a9ea23d2a8cc36f066d0cee1b7833aa8271adc2599412aa2f3c647d98193205d45be259844922dd545621b8402aa27054ca4455118dbe4cea569cacd0c862b4aa87c36b287d4c4e3b19312aa1b1b6c31c550b8872100aa84c23f06de43d2a5ec4c9297952c601f803d0c39519ea3394b0a98b1cf41f690cb2989241e2648906a9171324a45550789c2423aa82c4c724ad540e22692caaa0307cc7d252878be24a1aa7fc6b30e0244368868616a9fb050c8c254fb8b0a160465c54f98d2a1cd2a76c2b30e8653b2a7bc6dd0c7153d633e8711066d53b626394eca9e700e401d8188a8db1604a3654f18e3a15e2a77c19f1e5553b63b7890aa9d70134027863ca9d31a6c13454e78c7e5392964c763259153961f1861891cf07dc47354e3a912064446754e1838e081a364c6c90c8a1d7c31654df8b26058407554dd81be03faa6dc033006e13e2a5dc5f1297553660a894d788a616f42bb54d582a652248ce92a2a187430c30454d38f3a0acc8c6876f22311b8e1f687470bde11142bf86a323ca223446883cb0dc611aaa68c6ab0c094c6e98d928c906313d44518830a99f1ac439e81d907da4cb44698608a99b136439a528d8afe4a32a65c2c1005d532611f8255243a4cb2a63c5690cfe0cea92ac4c724a953161f6930a9d5f3abc2318eaca85750aca4454c390ce15a4a60c67b239552fe70e9118a97b52d4a4454bb8ed6472aa5cc27722aa18b28a6d34908bd1c2e26486cd04821e743519489229a1c2c38894b4a96f1b6c3b8863aa96b1e7445e88c32396465c33e833ea94310e41fd54898afe5222a38c1530a254c0e8f093029eaf52847ab9470a29b15fc222914ca967413c78281ad1f1950be11f90f58992054c2bf8445285e43d2a58cfc12962185a91ed10106750f6e8d181e7247a0f6ca5852578ec2495aa58c43b07f552be2589412a95b00ac0b140f381e6058a8abd0c708ca3ac26dac79b1b6a455a930c76324c14f4e9e98618a9571ddc7d2548b8be2522aa54c07500de0a7aa53c0d1015145368a69488a94b152c68654a3a0363f540d18f7a9f0f08cc14f4eff9f0e06b477f411f81da047aa50d47109de13cc85e549f9e023e240d6904a9eb350c4a4f4f579eae13b47ac549fa04a3df40d68ef6a86350c47d6819b1da152767eb902503463df275fcf2f1e7a06b475f549b9d2e397c0d68e76a933062c7d15497832e066c76754638622518aa4ad0951e16047c0c98f9ea927349c3218d2ca9231c942bd548f90aa0b9aa46c5f10eda522e0fb9426a91313242228568a90f207446654858d2211e21ecc3d90801520e1198330a90310e41ff547f8d8245faa33c1e5005d517ea2f946707f551f61ec83faa8f730241b98b42a8f305240885477a29a15a28aec6930d2e1a6c8ae5475828a0482710ce211c3a2072a39c6451a4951c68668f5b09e242faa37c31706222d5aa36c4c90ad151ae06b82a8a6874d0c3339110a8d315640a2814f05fd519ea2f8079087607a430b546586ea0de457a5463862e2d52a30c33105ad517e30e934303d151768c9862ea8b70a5ca2cc6b90e05515e12082b328ab07dca29c2e504ee514641f8858a89f0e045f2544d82860482a25c2b302a6132c90dd119243551262c99447a8864d3c2ba857709c2116401754458406073aa21c4df08ae15caa20c44d014e1b142404a138bf2284c8ad537f84821b443ce937ea87f0764986943da6de4cb2a1dc27f047648fa8cac1f7232a50e63219224a86f12c422492caa65f13649975087888a160c84354338d521aac55254218bbe1c128d4c4c123514c36157930c8c0f1d24434886723ca2134303878f058d33863248ce0a82b08d4a1053bb82664eea43dc42510f5218609a8860a4b31dbc92c524f8f32493a1efc04f07bd42463a19090a5ff08dc97f53098eda4c22953c76f254d23062db88c090db16dc43649078e8e241a9d6c2b328654c1e09a9414a503)) (q (ReplayFast.packedGroup 6 0x33daaeec36313b30d644ebc31b2bbe1f543e98c7d13ae2764aee8c78abbf0c6c63d8d0d146228bc3ec8d092bbb1b5c25e86b723e61c0c11a85c52b6312f42d295850bc252148de52398d5e48e2a45c36306b24cbc39e876305661e74aee87732b6e170c3e0918706d2522c188878f2bbe1f4c6408c8f2b622c52aefc2b30f3a320c58b8c912b631324974548b8e7a1d8c159879d2b621f543e98c81191e522c58a55b18e7a1d8c159879d2b621f646418b1719221324ade55dda65e1cf418d87632bba1f54aed8c84abbb4cbc39e831b0ec6347caedc4c926d157665ca835f16dd2e462df904895cb1d8c159879d16de2e3c0dd85bf230e4124ac28b9115ca1314ade8b92abaf1c94aeac39b0f81574e67c95d1aab6573e2d895cd8962179aae5cc850b020d8c64c55c988a615ca801d00308d9571e26484c719f51aee35d94b0ab8b440446c55c3a9562ea2ae0c6550c315586433833ca87307dcab09438ab7f1d8c159879d1a36345c59895bd8c8a4ba2addc46b094e17a29b4c38126d1482e159920aab7332343248c96ab6f170c5d255b58d6a169c1b191610f5a0d9438b890f0b862e3c55c943f19e956ce1208336ab63346c2649368ab5f343c56295a31731139e3bb84e6ab5b0f5c1fe48fda202457c47e534b8ea64d2aad5c80725cd56a636c849eab4f1434288855507f9569622985bd0af5568e39d82b3061e0764986957710cd23f62b5867f11f95686a428558ab3f10e4288559d837617caa42c6b7097a110421c948523e545168a287b6ab3715fc50c5599822e33e2acad2cd294e1154250528b89724a2aac7c3e30a2117d62db85f50acd558e2a793ad8b8217828bbc5b919f124d62d09562924f0d64573431ba2ee1f1c3e687cf126a0c6c1ac8c94863745dc3e387cf126a4eb418d9177222e1f1c3e7893507061d8c159879d2b1e320c2d0892718f6558e268854f23e1249e8cb89270f8e1f3c2d995630f6e1cec3678c8b192219549d7558f86b245daab2d197124e21ac3f384cb0b661edc33b856aa75b4eb41ac8361154145de3e387cd0f9e0c6c49a83830ec60acc3ce9177192a2eac39f91171a360d742d081bb15b24eb4ab18d090a9e17042f25563a32e249c43384cb0b6655948e551778f8e1f3c18d893507061ebc19a82d922ee0cac1b38b770b421ae418784b922de46dc6328261073a42c485a84671d5545de18d91770f8e24d41c187630f3a1b6488b84b928b629f456385a103761cfc2f5854f157e21b4339944aa2ef0c6c9d69197124e219c46488a9126a093c3e383830ec60acc3ce85a10376445c25c85e70bd616c42e085490f6e19cc8bb830f0e7e565c3ca91cb2b2a18fc26593af1a0145de5ca917717350c6eab1893506361f3c3e3835918dd558e49a831b0f8e558c3e78c6f06ba2ad2ab1c7c7126a0c6c1c182b3275a1f346778867239e21a48c987c71716565c67284b9265233acab48b26a517164cac7516b89a245aa92ec6b5236d45ae2a793329f9345843d686b5191124d61af87cd0f9e0c6c7e4836505860d7c3e7831b070624d42d3940522c22a5c9928c6a9f933f248a4c36316e93f26a02836316d92e7e8b087ad0d6a2e7a18dc7cf0636497439e87c70ec63f24ab18c829f930c6c3e3925d0f9a2dcc64a481f903e1e348b54b738b2612e42de94d702d2179a18dc7cf06c60c6c92e8365126b1f345ba82b3153e4eb4acb85a722c2322218dc36306ca1ad4370925d05b2169c8b087ad0e2e1c7425c8fc923d646dc31f8235126a1f3c18d49358b82179c2f081b7037215449e186651f52139e20b854686370e0c3b1831b10ce24849d6914915362a6433c85b30f6d0c6e39e876305661e7442688c916e60c3c16482c70f2a152c019893509ce31d418d8a9896e72dc45b984c92515565e0ec86ab0c0d55b636c91f2a4bb0d64acb835f2ada0d7439e87c707061d8c159879d2b321324a7a87cd10aa247c5d58ad9061e4c34172886703e6472c94386731a5a1edc36e85b31a12105c92e55998f9a346aacbc35d06b20d7c3e39597275a45241208a78ab2f55b41af873d0f8e1d8c15995632b2b219c4268869232612e45cd8ac7061e0b1c0ec8d11275e4ca431f8d17244a2cc2ab6c7c706be562cac8956cab2703143f655918b2606ec25c958f8b7a179aabdd58d029e1792ab6c7cd07060acc3cc87630e7a34242dc84c72ada229c454957aab1b1794a1285e6a28f18fc8a3558b8b26171aac4c2970d7246da974c5f125d24892ac3d193244956162d284bd0bcd20c62f783ed1061113e051844f08fd4a6e187929aa27f530c2da913f114d0926124829ea8cf1acc3aa9466ab070904abe5571aae21eb2a04c6d92811194639e8650ab031ddc32a8fa4a9871d8c2a585b522ed4da6159879b02a652d4a619368a923172422994912a4155fe35c86feaafb463c19b557b9242559447a5239a472463e8c787aaaa8f1b54aa344e98bde13a2abcc5b52ab5541e09389ab2a0d55de42682c6aaeb229c92c441388260f82a80c7772a0155ce4808794a98b152ca6255718e3a15caab7c1f710ce473c172556d8b724a9aa16c6b50e9a50b2934c913121a472c45c9268aad703bc093545da8ba22aaab4c76303ee48943c782e4aacf191446c91c72449551e3599546aacb19cc3db5369a6d20cfa2cdc59b0b8d454639e9150aac7) (q (ReplayFast.packedGroup 6 0x207e2f7883107da1aa440f490386361d8c159879d191a2b4418894bf2319231618d8c67170232fca878aae90ef1324274873d06361d8c159833505b20e04aad81532af216c4a5e88c51206461c1af8877198d240e16c8335063613a43b1873d2af20e041598153297a23141af8cca918b23146cd8c5d0fb232b2462cc670fb2332243bc4e90e7a1d8c159879d163e56f4661458b975a1f645bc44e98b16139427495b70b8a5682335c4c90b0249a43d5866b0cde472c45e90f689d313a42d287d30faa162c39e8763066a0b643ed887703762374ae685b12a5e16fcaef487793b2320233dcc7f2b462a6a274c8c50cf6162c274830f09ca1d8c15995b72b4216c42df887719f256641c0890290ef1394adb95a10b7e1cf41af908510ee1c5c2638fa718e60da4ada48c5918a0d7c33d858b09d20c3c3b182b311ba16940dd83812b9a16c42df8cf92b32240e2639256918b19ec2c5833505b223144ec95ea918b162c19a82d90d8216bc3d6916106ca1c5caea85b10b1613a4161833505b227646cd83812a5e56bc3ec8c7290ef169435b8929210a0d94225871702f63e9c5c78369120519ee33d835f0ab6162c39e87630b4a06ec46e95792ba519ee2c5833505b2366c33d94d313ad19ee2c5873d0ec60cd416c90850e2e54dcaea45f38ee254322c5c3810cf606ec2c5835d097a21dc27485f306360acc5998ac911e6568c43488671a26464c8e793292ad234622c5c8770b161f4c18d85f31a3921de2c5873d0ec61f6e264858126d119ee2c587d309d21f543d3830f05860c6c19a82d90656325c25e839f07020d9c2d291a1216a1604642458b863619ec2c58d1f2b3a0c6c33d858b1a3e13a42cc844d05860cd464c87d91a660d9c05391708b170d7c36084e90b5e45843d683650e3a0e043ed87d90b151f6e18d8c8d2b462a8a2c5c67b08b613a418782d9066a0e7c161832b070242d42c588c510ee139418d95310fb6112c0b7908f1a2650fc564467b8e7a0c6c3b184c924364da42be867b2a0634cc0dd87d91931486e1af82d9066a0e7c27482c306561324187873d0ec60acc3ce838102a6384c90d444b897a11fc23d92f508964f6c8f955318636325c6949507aa1e2b6a5d3c35d15b92e3e25e85eb0a9252142ac87950c7e12f4a54870495cb32643ec8d3293b3163ca83453b8dba14ea2b1c4390ab113a639e831b066a0b642b1857d13b213a43ea8581171e06ec5d388dd15ca573ca97548f8b7e54c25d3c4e905b20cd418d85630afa27643ea8581171e06ec3e98b9d175a4cbcac28b970b6254ba5c7cb792a0e2dc2274c9d909d20d7c18d8baf074e158c22d873d0ec60acc3ce88dd2bb2131cabc858b173623142df8877230e1f6c5d395bd15cd13a627489d90ac615f439e876305660cd416c95071b3654cc5b88b8f06220dac263811729ea523aa99c2d9066a13a46cd873d09ca1d8ca9995a12a6f16c4aad553385b20cd42748d9b13b21cf43b195db2af25782274c9d905b20cac2b1857d0e7a0c6c3b182b30f3a0cd45d78b79073e45841c083110fb2384c1b28ba3175a29fc355918d10d2219c8f291cf239613a417284c70c7e190c0f995c3172d4fee35b86fd27f61c0aa98c90f0e4a4122a97c3810e7a1d8ca9949d98ac60d644ec55038e7a1d8cae849d986c615f439e84e50ec60acc19a82d913b21f542c087d32a06366ca8389d71902131c1c095a129ea16c4aba55038afa27643e987d506c61cf4272831b0ec60accae58c9707024cbcad089d70b6254c24ecc3630e7a13943b1833505b227646cd95dd098e152ca8395030dae56848f985b10c7e556c92c8c83112e0c44ab95503a9a6540ca8fc7d91905541e22685bf2bae15caa81d4d3098e1cf464a8d1b06d6045c2df91872bcd534e39e8e4d8ec655e26cdc5c30ee657524ecc3630e7a0c6c19a82d919320e7c1b587d91a6612f433d8d1f265e541ca8195dd15ba131c08b8d9b29a519ee35b84bd063629c439e84e50ec6556c2d895a12b0a178422491eb1f22154c0dc93fa8ac72764a9b8e4d13b2131c39e87630ac606ec1af93690be62e6a2b1d51f0b4a39344ec84c70a2a1cf4272876305661e7416c832b2a5e56842d885bf2bd2457c47a867b1c3a158c1888b70abd3131caba552faa3e39344ec84c70e7a1d8c159833505b2576c84287172baa16c41c0952f24b1576e5bb87d91755547e2d28e4d13b2131c39e831b2a3e2ebc574837f29d9547e8b0835f06ca2e8c5bc951f14fd39364ec8e4d2a6f0e04a76548ba6d23202726d48b13b20d64a9b4da59c9a48546d2553786c6131c28a84e50ec60accaed95e92b4216c42df8c832b320c441b59257aa6e495aad0c4bd0b4a56142f081b72b4157a6aed8363098e14541c081172bd21b6c3b893192bd7320c3ec8d1aabd3169439e833505b2579c3ec8c832a0e0e6c7d955e78ec60acc3ce8c951a5a0c442f895e5a4da0b9aa45c9d9098e57941ac87d30faa1cf418d8c97097a522c642950324722a8aaf2c5a506c6145418d833505b2576c68f95070702045c7d98359073d578e2d89258abb7131ca45c73d0ec64da24ecc9d90636522c5cb873d0ec657845ca87d52bb62b92af0c31b172e1cf43b187a7210a576438b87d917261b5c48793190b62556c5c7548b91ba4cbc39e831b0ec6576c5ce49d986c6522c4ec55dfaab6) (ReplayFast.packedGroup 6 0x1e6c156873d06221d8c989926124262124444889b120222f40e882c9119e16c48b894e50f2945c62a484f12b7545ae26484c71a3e537c686510d896611e2882c1f7192522b64568c9908b242be1aa8c1892070e8c1a148ad88b23064481857d21ee32142c18c67286e22b4481845918321b642be90f7190a160c6338f91215e47ca87bc16129ad240e39c845918321f4c64b84b921ee240c5bc82ad06a62a8c93390ff122a32348c993af265218fc6499225163143fe93381d92aee244a87bc459069e3062875c5b518f942be11a951b2825384e2d091f0915b1f4c64b42d5a20a0fe416a45ad87c603e42884589a3aa4e5222cc31b066a16247098b790e7e11641b3831b0b12384c5bc873f08b232643e98c970b5a323435980eb18e21d4c58c837f115a324caa3865504ba185a2d6c5890636384c5bc873f08b2326435385ef12060b6419580eb18e20acc3ce83350ec60e7458c824106fe23cc2d6886910ce31f48f2884d24c2153c16480e321661e3445984250c09384e075831b0b1231c4159879d0ec61d5c087836319321f4c39c8c970b420d8455186af047e2c641bf920b115a21a4649883721d63234709878f215d43ae35995470caa4432857c5ef10d2219c8f291cb29a21314ac74e138b120c6c0758c7106c22a8c11f893518fa1d8c1c085ac973f1adc91545ad856643ac19b4589866a162470983670faa384c85787d90e9e11642d6873f0e762e7a709c58906220dac3ea831b056603ac3b18e1306c62b7449a918d1a1a43ae90f88669c270d8c679458986220dac3ea831b056603ac3ce83350ec60b641b0832b073a384c8578365175e2d0c2d0873f11e6503c85a88ad10ce34c48e791cb05ce4b9c406886f0b12132c6538d0ca15f0c6c07592b908b233ca844c0dd25b9330e22288d0996b1aacaa04ca78b8245aa5c7c74724e50f2e3a383ca857f0afca2249d98d56498a462c44121fd128e18584a28b171c7c844445981d60c6c22c86b522820d8c6388b8d06d6169c1b29161118a2ada22cc0eb06360acc5c785ad06ca45841b184591206162c4ec864913ae1f645514b8f98e21f646784ab98c7e190c31c8d2e93b30c6c64b95071759275e355926303b2481a4d6c6b70dfd2316a1f8ce6915b1d8c90587db10d21e3cac34831a416471caae47db856655bc905467b8b7e164433d87ad2ae21c5c34893188cf716fc341868926321c942b944e9829e0cc222ccc8d0fb234a2075c83110ee20c4075873d0cf656dc3ed88ad070211642c294ed24722ae222cc4e901d620c433d95b708b222b43ed81bb0e7a2aa44eb92390b6212e42be85e6915b19ec41880eb0e7a1d8c159879d0cd622b42d883691b3122b639e84c90b024b223edc4592b1219ee07587d309d21cf43b182b310b622b4356867b0fb62cba456c7db1969216e2c08585196920c622c81bb10624a2c075873d0ec61f6c075831b09d253ec39e82b319722ccc356867a906303ac3e984e90e7a0c6c1598cc90b0a1ab45a0867b86fe560a22cc4590cf60cd416c839b0cfb17146cc44598cf603ac3e987d509d21cf43b1833505b2318c2c288dd18f2131c22c948a8cf703ac3ea84e90e7a0c6c63385850cf631f42638381259119ee07587d5063619ecac58c848cf703ac3ea831b09d2319c2c2873d09922c641bf92c881d722b442d81bb251603ac42d95b70cf620c439e876305661e7467c9599098e19f43c78b3125d24c8468b48ad906219ec075885b2b6e22b42df833513b122b667c8c830622566433e485b81d6216c43bc5bf1359216e41880eb11ba19ec67c84c70e7a4c84adf467d8702131c39e8763056621dc17385f110b6345c45695e3230d12262c986910ae511662c985bf2baa1c94ae441e798f61f6468440eb8cf60c6c0758baf061e20c468f85930e7a1d8c15983812b16343408b887705ce19f442a910129b20cfa075c359063619ec4188d1f0e7a1d8c19a82d919320c441b5859303ce0cac1cf8e1310ee343422e80eb0b7605a42f285e7203e4ea4244943083cf0c6c33d8ae5118a20c468f8c990b260dac1888a7109d213943b182b303ce2b748c68867239e0b9c08b8d0d08ba03ac22c845702b6519a462c31b0cf634ac462920b1685231618d84e919961aa41f68c9906d60c44572873d0ec60acc3ce886910ce54ac8f291cf098e0f2c8a882e51a1a18fca808d3090ef0acc3ce84c7022e579233dc83106be169c1b2836310ee24a419a82d91b36231433d95390e2e243c7d385b106d254bcada8c7293af13a4a978ca6918b16fcaea87170e4a43aa33dc3812b5e1f6433d8b7090ef0d7c18d836312060b6419584e90e7a0cd42d3916106ca231443b839f0702384c4eb8b8f098e31f46818ac1299e2e5a5c7c38106361d8c159879d29ea472c42a886705ce464408b823f1581275e85a84e508ba03ac1ec816b215e13cc7aa490386220c3c5bc4877973a321468994cf159120c643b8903063620c43b184e919961cf42648b8e903f1cf440f483186be21dc41889039206132439e87632b6e275c5c7c57f26d1276616c839b1b31275e274873d0ec655e465749038e7a1d8c2d395390e2e54dc487483189d21cf418d876305660e040a994bd1062332a0f3c1e70c7e19546989249168520c626484e90e7a1d8c159879d05b20d8c2d3916106ca0cac462857f1206))))) (q (q (q (ReplayFast.packedGroup 6 0x18fc31c88b7080a53ac94884110972571c67d854b0ec2446c848878f0faa226c3828c85112e469418f8527037a065c810516395720b4ca2e915d0faa0d1464242d3a8ba1664a18858512020fb43aa87570e2e1b5431f8639116e1e3c2c982d3217d2ae68ae8757186a337a2ccc5990db2166431f91f28b33457431f89010c9251743ab8cf10b3234743218d2f0b021a9c39b92910dba2ae4846c9130f552ae68ae89010c921d5c6788717157210146858761115216d48b145999202190c324915d0e3a11342cc8d2f0d6e12f4847858f02de11fa2ccc7170c7e53dc480864922ba1d543ab871d080a22dc2cc8cf12092423484794410b62315c0a88adb16820e14474877d10ce4cbc45491631a1516663aa8757116e113435b84bd0b3152163ea8c70a8cf31640758c08a8bb1d5c38b8751120245743248d330c7e190c6988fa50daa33cc38e91f328ce332ca2e86fd0e0a1a24a4283a7291652f4a5f445d8b261172a5fd291094234342d8854b0ec2446aa5ec0cb21e5522e2be857f2212347aa42c75122ba0d6464c5467920245743a88649097234caa2ec6b90df95116386877f21a150c6609915d0ea2332c3ea940f86b2319a9edc7d518b94cd63ea8c5aa6371f54633515d986a4572600cc010b354b4625c8706a2bb45742db83590ea24b263e3928aa54f310c18d8bf2a5171f3c64152738a924342934c5b70b723332930c6d90935496612b80bd04a9300618d8c00a4af301418d8c54a2bb1d4492c87c70f9a49843e787c724b2495c3a8834f182e24043a8871d22ba30949318c2d1885498e4678907117e1e348f283caa4c30d3c62a52598f8e1d743a8835924c21c743e7886d24b149861ac86d30f9e1d4458b5259985a320a92bc7c706b21d443ab922aa4731f34677522b8f9e31ba8ead56d28263e448b780d10549457625e86b70eaa1d5c38d871928223e4414e915d0b4a22dc8bf51258af617442bc42518cfe0942889c4e7082e462c958811d22cd44461ca8fa6a19f12f48924e21916e36962d2847889f313241f6857f09f116662cc84788a5351742944d278b26314e0dd85e684f30a0413c4c518b6a41fa627c5850796477c3d54c478b4a179a61fc6dd266930f637b869c920324043aa8c1306b21f543e38c8c986b1c74616c593221130860758c3c98271c5c7e14bb78dae4c62244c71d0e2e16fc2449318974b1c0c21f866496c71f3469348eb8b66444c47549018eaa1d4438b89011f8634aa547c5c10bcd24063aa875106b21f3c645489d99c6190c674459b8b36314429287d3189d149661f8c21188e1acc292857d174a30b42cd8c510e86369461a84c71c42314c3ea87610a96304ca9d8bb7254e229c44b889d0fca24047e184f50e2e0f8c888863f0f2a0c3c5b191a3151d38862cd91d49b4b166c6d28c50987f166c6288c3f186a3696adb87c718a530fe2d88c21188e14542dc8c531c424eba610c59b18a22e9461687d50f8e304c62995b72a761b5c61a8bb7098e1d842a5811709723084a6192590a4e30fc2d8840526613086292857d174a30b445588a723ca227432885a5184114962cd8c510a4a1f5460945258b3631445d28c2d0fa61f1c6278c532b6e54ec61a8bb7098e1d842a58117219e369429294c30b6230fc4878725238d433e2cd8c510f8e314c3e98c4f2b6e2e9461685850b02308461f85bf2b41369645387e50b3631443e98c4f0f8e314ca9d8bb72b6e30d408b8ba5185a152c3b084c70f2e36948678b6306ae2a3e8998a8ea4371adc8bf459b86be169c8b08c470b362e946168c130fb2313c35a87cf18a619ec36b95b7187e30d45ff8c21089612f48f9817b0e0617ac11a94850cc90946128846ca413233c98f8b8e8b37482462985b90b6e30d42cd8c3ea41319ec9048c3ea427126c903c4330831471e22985c90ae503ce04980f2a34303541545191811a058a8bac10b0a152e965d2920723212e969038c53234231442d092130fa61f546278c13174a54ec61a8bb7022e45d42ab81251fa2471c88b8c3ea427237488b8c350b6a30fa904c5b511ba30d2903d1a123ab1f1c62851c78b0630840dd9584a3435014627835f0fb2304a8c8c5c518a545ae48785ab8e2e24721fcc6b308920fe425985ab08f143de25c85e8a19f0ab43a588f49c47103c22f4e218f42195435985f70db212e48db940708be128422893d8854f032c15394069c3b10e401f80490196469a6e3c0d1055136d61e583ed26351c566da871508b20d545b44db58e2a22b422c87d9055a1cf4188835506ca169c62b8a9322c231344eb864303b218fc62992d10daa213c8f991e5171e309a38ac8ad0faa22b416c832b08b231645d78ae50e2a347c40fc59321ed1c5662c835315ba45ac5388a6d062236d438a85490f1a482469586b3103e332c2bf86b11c3a43548c8865d0cb606e40db807a903f12f42f581b902f606dc97a847b23e619748be47158f361cf440f8ccb097a1c542f785f11a564ca46984715897a0ab43b1871511ea484c42e88db03b234ac9948d3116860dccab4481f8f360ab439e83110ec615fc40f8e211c3a34ac44d890124261acc27a879503a2539a6dac79b18b20d4c56e916b055a1cf418887630afa05cc0bf85a51996111440f86b11b6a34ac35991910be2371c69886552652388c2e785d903221e348675191888a) (ReplayFast.packedGroup 6 0x54ce3218cecaa5f18fc30a91b98d1a1a148dc53738bf217f49ab92d499a333446e04de982ea059404b4ba78d2e1a1413482950625185630a952b1bd20d7c9b985f71a5654bc6f486151686540c5d3552f9bd20d7c9b98de906b22eba9bdc035043644da9b9c7d30c291fc62fe85fb0fe12476342871b123937a66f487d90c2937a630a8de906c64dea6f4d5330c2a37a41b2937a9bd32de49ad952f0bee32342fc8aa303b237a489e82372a6e10fc15493731bc5556eaad8b78aacb36042788e02aab707646f455598fae319aaa0c22b062554de2fb85f900e601c433155338bf217dc32f86150bee1a1438d8ae50f5a54ac712953326d6450484284fd18e2319c71c83ed191954ce1da817f1bb11fc69a787f0aa6310e49ff552f8bee17e46468641192554ae32494738bee17e4a39425d8bee17f412e93a3845a07aa9bdc7d3193118b60ec8ada8c2b4e8c30a862d192e17dc69485f91a5e1a1438d864326d638949bd87ad076a176c6ec53a3a7461854330551b855e1d2411f81d9247e4874163550d8d2a1cbc2fb86850bf61c6c21b843908fe143420045899b9a35246dc80bb02661622330d37b06ca0d8c33053a38bee34a42fc8d2f0cbe190c9d155078b6a494a9d1c5f71a521a5439786970d0a4e8c9ad8bad1bd2076456d836504d234cc0c380a702de395c2bc8cc90b0634729d1c61506c64dee64b87d51a6518b62fc85f70cbd18562fc85f70cbe17dc69485f91a5e185418f935b175a190c6f481d906ba2b6a30ac1bb0bee34a453285f91a5e17f49b5862d00f210cc21e937b077a081c9c386431c4a37647218e4b1c2204e430a537b837617dc6948a6b14ce17e469787230e620c0c3218dd91c5a06640c78d751b7e48f607693a28c5b18b4189862d0bee34a45358a670bf234bc391868d0d2a1cc4180830507260ef40a28b4118ae01ec3218e1126f6033491e8dbf276a4ef4299849aa47b05440a98d1d0b261fc2316c1bb0bee34a42fc8d2f0e461cc4038950707260ef45a08c570da209043af86431bb23844316830526f6409c0578dbf004606449d58e588c5b0da40f982fb0c5a36b446d818b2479541e0dd87230e620c0411383ce9b97385470083b11b954dee9bd8dfca8531b7420b9428a9cb17dca72550384765562a80c70329f310fc88d54f79746190c5d452758d161a4c37f4ae595ca1f4c93a54d1a9a229b2a76ccf10c92339aa73c7d3175d53962688753221d534e06a8f86a35710f48d5541b8d06506aa68c7d513dd4fce21d93f2a99b1c5c38e94608cf3114c33c51818db2013c0248449230152fe36d877129d552ee36c8689090e1bf2a45c433087a126aa30c04b009e151aa28c4b108f5274e0b094908f030e2495691030f0112364e989d500f512162468484a4a3039492853e9809e4fa28c4d18928a209ea3f5d3b10fd650eaa2ec4cb297551162e084b10bc1510622484b1093d50c61ca940f8b8a49c2470c8e10c5d4b463ba8fc2a11b1b4484652bd8ece5592939c4530b7e15cc3928fc2a4670e049195255831a3c6a2cbc4d30b2e471a33cc6df09490cfe2d984cb2aca23f419f891f0cf21eda90bc431083147ee15787452af946d63b385b90f6d45c608b91b48af71e8ca7c857aa2db080ca1451638eda1f6a8aec4c922d9446e2fc85f70cc9439648a91e513b142f6366922503ee1ba413b50918d521d042c187aaa11b0dfc90581f723f609da82ec23103d5408611d827f11c90fde1fb85109c430e2c90b4d19810e00ba1bdc6d306f61eda662c7a32999314e169803d00760b5a456c8ad179530d6169806b007a00ec0349460978f0e5c1834ab9872e44d2169cc1305a528f63248643191d24065e380eb18291d5e3ab8bea8efb30140758c548eaf03ac61c475187d6193c302473782a649ec38985648ad7132c0a9856a85a745743ab82d30ea233cc3ea835918e1166667983298fa633c2169c2d322ba240439b871d0b321a9c3e987d5147a0ca42c28ab9192e442468e81bb0ef92ae655c873712020ca41f685990b0a0b4c1e588d51146495451e915d0e3a12e48848c3519f617046294c358992498c86885b10a92178255cc73712020ca41f685990b0a0b4c1e588d51146495451e87d522ba1c7463e84b92212170464285e1099249ca194c5990faa45741ac87d3192e0ca46334a3d8b321f548ae85a5281e1cdc48082d30b32225e3538c4e8efb13241e5844524c6434446a85b1111e228c8b884f88b3345743a88599186a347a2ccd15d0ea22d0c3a8915d0b32332c1ac875122ba0ca457247558b4a12c4629459989921d448ae82d312021cdc38e8717079615fc93190d1288a23342d885b50a922294686853d2666101469886d10c550ca625c86d90eaa1d5c38d871908923e44ab686b7046a0a9c710849e85a70b4c8ae89010c921cdca2e859919921d5c6788897186a3472169c59928ba18fc8ae89010eaa1d5c39b871705a628f436a8fa529d618e4a188405116e225c3ea877d0f1e1e346388ab906520d5c46f8cc519ae154c85e860320b933162ad92bd0b6a43946284ab9943a1044968489787da13242c186a7112d28f63538643198a33b42bf84c907da225e3c684f50a4f227c84642d39202190c8ae82d3186a3462169c599120251748ae87550eae1c5ca188ab905a6458c62280eb17ea28f42c283ed0daa)) (q (ReplayFast.packedGroup 6 0x1c6c135863f1a5e1a1434686ff052e313c30a86fd012e1cc42fb85f914ba07dc6928a5b1c3603acad1843d274653dc8d2810d05ad37f62cd81f716112e96a338cf2967b1db4368837f28ad19062fb85f9167a2d043208b3684d72e941a4826a974b2e948dc8d2f012e2cd46fe826b078e0eec7088e2d04da198657b8381161109ae5d280970d1a17dc2fd866104d62b948f993a100ee0ff2135c66104d6025ca80c07700f20cc2a39d4731b9d34bea958d2e88e317dc2fd8470a8e7370c3148dd8a8c3109c2168e32966b17e42fe8b34a8bb35246a784f11a714e8e2fb85f92a66339a330c66123732e948dc53a18d1a1a14a4186fe94bb26d452e81f712ed19862fe85f70cc208bc0f5836515c94d969b28d7a9bbb13c46c746619bba4e843304d2f8bee34a42fc86431a5d4e863ec93a09bbb37749d0c0971159377604b872f0e3637741958ae506a20b4428787d92707301c62b937d81d633c26eecba51bba0edc2fb937d1a52334457286850e3605fc3d64ddd8bee38446ee94731a5133466688dd8a6fb0edc37686e91c96177c6ec52ffa20a2c6244bc747112d4b16ab28e0a8c5b34a43168baca3871a3434a91c2a56f33b40fb8be4a20b44145e552418bee17e421f9382a37f2bdc1ba8b18a12330641bf8bca974b17e42fb865f046e53e404b866500ee2e941984e1397b632940758c269c1b2764aa5930c9bcf11046ca4de5846e53e26cac2352235313e2fb85f92a6e2b4230ac5f70bfa4e8a191cde31a8211946f040a19a92119c7184097923a1a5439785f70d0a17e438d952f012e028419182370c2a323464c86a70e821994a7c8de7258a11042878c71189e36946334615812e0c8c11b861529f22e963468685078e1c0a191c0970c2a36545d280a1012e54bc2fb8c8d15460c8c9ad955a864702844f98097064618525d2c0970c2a36541a980a1012e18544f98ba506470c84191868d0d0a379437e4ba5aa5e38346df816f17493836a978e0d1bb205ec5d24e0daa5e025c0c7818b1c5a0bc46d64db196f207641a98aa29b2b1a3434283c70dfd02866ca80a1074e025c30a868d0d0a36c437f4d958142025c2fb85f9046e1994a7c84411b29379e2fb85f9046e38326d8c0d104c23e1a6cac17b030e17aa050c0a1012e0e9c5d282cf012e0e9c0508ba506424b146ca8097074e02845d28323064218546d887230d1a1cbc2fb86850bf217ec38d8de725fe1bf46f291f30bbe17642e995a728c256326f3c68d0bee17e42fd8439278247cc1fe4db1874e02845d28de71b61383621d86649bcf1cbc70985f70bf64ffc20085a52a1936c639783a701422e94920809706460c84a9786151b6253e46c78e531c7213c45108de5a9a246a26d8c3a701422e9404b83210c2a1a342fb86850bf21c0c37e866500e63e1a6cac3a701420d845d2c0970c2a1c8c34b87310d0a4d6c1b38269174e46140a183a10611028604b80a1074e0d3c9be40a1874e025ca9786150142093c7c38ba504fe05625d2c68d0bee1a142fc8e11046e2e920acc7d5168502860ac83a7012e54bc34b873106a602841a1834f05e24dc46d6818b1b7d120e69f8dc504a637020acc159074e025c30a834f09060e9c12794d326e255ba241c097069e54bc2414159874e025ca9786150d2e1cc41a9834f12ae254c050834305e20564241d3711bb10566391872f0e621ca4342871b02ee490c0648f87236d02864ab895302b1025e70680971ca25404ad0809727421cc438d89ef01420b5c1b0810f030a06045518c710fe2572c6f241079b22356c0c98dae814f08ac10340a1ab422de44f785f7191a540470680972742029c0508367154605640ec8dc11b2a062c6d840a18e5e1a5c39886850bfa17ec1348181014205bc95b40a7ab422de464c87970bee32343a089ef0bf2324ca80809727421a5c34285fd0bf6041c13480a706a6061c0508c6718321fc401782af190a04748488c7d28ba244a083d5a116f227bc2fb8c8d2a02383404b93a10c2a1a343428367154605640ec8dc11b6206340c88d5f1bce12443814097812e0d4c30a80972b4255c204bd5a12a024e8439187310e36120c1b38c5305ae05ac0838181012e52f48df5125844e0c4a241d5a126ae4dcc7069501274254bc30a868d0d2a17e42fd834f224a120c14f92b501a2035c04b80e5023a56bc9ec849e89071cbc2fb85fb0e3601e411a95af13be06140c080e52792139472b8d550a2a504c1fe8e390a1211a424193b31c8556be6ec8e2526be0ed45bc535780d6019c14f5125a7421c8c398834102b20c0403390f29c1b17e42fe8e0d26ae3834ad09501274254bc30a87230e620c0489280d528460e82892c6950e5e01ac11a83a102b244941a7817702fe4d7c72b8baf173a160c8ea8b809c1b383430a55a183765682706c685236d37967068de504a63542ac3c5f90bfa561aad0c6150e461cc42fc85fd2b4218543468685077a1c0c25c8614ab430c041e795878536081aac2c68d0d0a1c0aa80c6150e461cc42fb85fd2a0208b40f5829706260c04abcc3530741540630a868d0d0a55bc11895008527087c0608292aaef034c03d4ddd9bba180c701447588ea0ff28d8c5f70bfa00f411691b103d555d62fc85fb0a661062ab9c5052a6155c63918731052a0c4c8df556f8d1a1a1437f55378c862b5a2cec59d07f9) (q (ReplayFast.packedGroup 6 0x1141708213078237340998e3103fa1bb48d942f18bee17f4127825325a6378208fc3df023e0bc46e6411f878635a40cc8e271ac606346ce811f1b710f7e11980d1078e098414f43cd879a534a1e1c3c30d2a1a14130818708f24b321e1c03302ce37c40a182e10786378410881fd008a0f046e691c11a920f1c1ef824f0b1249fc3e2c0a102e638d21efc0cb1f0d0f0e0248233028647042fb85fd007a4d6c0f5825f0586093c6a48825272604ac6dc923d1b390f060bd82f19a92050c17091c102d205fc6dc8e3501424f3a170ce3104e702fc0618d4902f637320fec41b04e5050e0a1816784520c4a0a1c0331be201140fe81431b3a04ac53d82f10fda059c1e08e3082cf37c40a18d9d025629ec019804505e21fb40fe83c302ce352405e80bb05c10f0e441843d086210fc7198e2f1c72146c314840c8783031406182e19c0637341198cb482cf00e46f881431b3a04ac53d8033008a204417887ed01f21c8c39787310e5217e438d83c11c66483c1ef8e2f25da0b847138d631c06030405b8dcd1ad201240428167271d0f066f881431b3a04ac53d8033008a204417887ed078236c42e98e3687830374095811905c2389c6b18e030182177c6e642f19b3a106c1398de51c721084717848b091e38dc0d68d6884e717dc2fc82f08287050c71383c104e6380a1e0c3c1016202f405b891c878337c410981431c4e07f46f88045006617dc2fc83c10fda106c6b343c1826637341e1839b069e0caa178d3c1271909ce1e0827282870da40a182f10722025a178c7230d1a1efa0a1cdf110860bc47018213028638c406283af0dda0a420a1cdf105e2380c109868d06d2050c0fe88430e4617dc2fc87bf075e025c3d98e3709221f146b48e39016e10fc9c082908f8b2ea44158883091638bc31481fb00224f5420542f1878e09ce1198143066207f66f887230d1a301c1788e270f8a07f409981371b9a175471941fd85e2389c16c882b006629ec6278e3903fa07046f082cf26b507f613981fd1ad218a424b8e2e989f372c1788e270286012c16c8045105608dc6ed8de1038209cc0fc8d6904da02bc7018015010a4b946a4841b189e1fb26edc2370bee17f401e807b29f2106c71887ed017e03146a4825f1c0529ee02a8213042e380c71c924114f5372e0a1804b0bee17e40398dcb0422084c10b8de11c0638e48d8913c9b9702c403980450bee17e43f68d6797524f0471c4c0785b237c4022881100661c8c3988d9d061204ac06e81191ac6380c1098db11c6e301c6b38d6903263732603cd671b9a03043f684911c62125c6034db18a2a17e42fd85190a4238cc9038e2e9acf17542eb8e331c6210a4ac94d6384660f046b18d6901964ad48138db9034638dc2e295789ac7064c0cf8dcd02d236e2697c045042e1fb253dc8931c6217dc2fc865f14f61b842564cb582960f341984c4f817e02cc7188d6900920252603c41f1c5d300e04280b1015d2ea620d946108422d8eaba8e2e91ef037447b4b379232365422087911c6529ee20d8d952719297616c82df2376367248ecd69272e352248cc78f1c71240e2fb85f90cbe365437082911c051f1671b87c50f66025a302c0b50182358a2d6c03b1bd10d6e34686852b0e550437f434b8f8e2d8a135c1931ab50566481810d831606346ac4097821a056404b838107162c2204bc349021a025c8df8159071604320acc0970bee2ff42d6836515121aac48c815904d609f41ad834b0c0a2d5c5de89d9047e48022d6c09702b216b41ac8b568b5b025c57b815904d630242d68297151208ec13e85f9180617dc5fe923f106a231c65a4159812e05645e54919812e17e460185f70c862ff2135c685236e025c2fc8c030bee2ff4321810d06d209ac48c8bcb079e301c32f935d0bbe4daa48cc09702b32bdc1bc810d821a025c0ac891d1811056604b810d02b21f545e54159812e04340ac85ad12323022302c0970bee18145fe41598d0a05648db4919812e17dc0868bfd06ca0d6c1a58a8916ae4c945de460586ca0d6c54481d916ad056613581588b5b025c3e98c06821b09ac04b8605021a22b40acc3bd1c2a1e3c2d6410d923a04340ac42098bf217f411382089207364c0cf8d5c8c2b1f4c62b40e7807617f42fd808d01ce00ba302c60506ba1852320c23f2af91856302810d14f617dc59b868d0d0a0d241ac8b0915d2383431f86ff0c811816086891d02b22c621cec5f90bfa08ac104420d8fa62d02086c5f9012e17f4106810d0c0a0e746f7826b1c2a0c4497f46058c0a097430a890303ee17e42fb8d2504d60d3c1a98ba915ae0c340ec8dde920718542fc85fd012e08341358ded069e51ba30ac10d012e181412e85f90bfa08342fb8c8d220a376c1a78db08c0b043413580970bf2181497f86150746372c700934104de359a30ac0970d2e1cc448146058bf217f404b820d1bd618142fc85fd012e083413583b31bd9181604b88ad021b0d2408685f90bfa025c1068dfd1bde025c1d245ad9c2a38b43c88d95088238aa086c5f9012e185407592b70bee07dc692810d056656cc4348867232e479442689190b5a2b5c7068359175116b62fc85f71a4a1cec397871b06ca0d5c6988ba90d4e1eac18782c90c0a15f42d64615812e0cd42fc85fd041a0e946f7410d8bf217f404b820d04d604343c78dec821b) (ReplayFast.packedGroup 6 0x1cbc38d90ec873b17dc2fd843707fa039c238831d8d0a52ba189c12b21110bc62eb8d5285c317dc2fc84bd0cbd0a3e2fb85f90df6269a146c2f5166909ce727851b1b4d099639785f70bf61c6c20083fd087214320fec6950bee1a142fd847f08020ff4032950d021216b20efc7030cbd059e055868d0d2a17e481184a10a72056208fc68d0bee1a142fc865f1b2a1c0a073c5f70bf610dc23a40e59c82039428b85191b3d039671e85211b45021e02580ed010d02866ec878d1ba500160028d8501ca36e405081651b9902860738e370142066c6b440e781ca36e40508d6903fa17549de8dcd03263672072c0a11ad207f407285d5031a3732072c0a11ad2069c71b40a18142367402480051b0a039c0ef40a182ce38c402480051b0a07f408f8e35007603948ad807d010a352405080bf0136200444c92e11c5e10ccaba4167809200146c280e71b7207f42ef85d302ce37320efcdb903be062c6e641fd83be37341328db9051a07f2132c00502d636120fec1df023e17aa0efc00502ee36120a1ccb702a6309208fc005030a361208cc7230e5e012c027854281ff012493240e18d2a1a1488640dd8d0a4d4a03fc04901cd003e2fc85fb242d0016002807f1c2e087c10d8e0304ba3782002c11f00fe385c09a80051b3a03740708d49023203fc170800e823301fc70b85f70bfa0b0c1628de104ca07ba070c0051b3a0374021811f1c6201fc70b8135006617dc2fe80bf001e03fc16182c51bc209749b381ef1c0638e49c6824f0dd60ecc3ee400f81ba010c718807f1c2e04d401985f90bf6200c404880f22f6106c9c6841f1c5e106428a811905b20b7c1ce8df0800b047c718807f1c2e04d4019804b028603844048273000a35a402087ed2382003c6f082c5250203fc6dc80db03be021e2fe85fb00723462007c11f1c6209cc019814300fe385c09a80051ad201043f691c101c2202402585fd0bf600f400782c301fe036c06f802f1b72021c0efcd490f8a4faa007c07f04ba380c0208e17026a00cc2fb85fd22724d9c0f78df11c72093c1474005823e38c413980e11012050c025807f1c2e04d401985f70bfa077c70180051bc200f491e8db901be03fc161913926ce07bc6f88e39049e09946978d49238207f2002c0e11012077c701811f1c6209cc0a1804b00fe385c09a8033058a4a0407f8db9000a003c91e87ed007220846a4825303b5077e03f8e1704ba378494094191b71038608f82e1023e38c40a1807f1c2e04d4019917b008a37c4070807906250386019811f1c62050c03f8e17026a45ec0238e2f000a000c3ff88850bf217ec20c95750a2a38cc45984ad09de38d407081df0132061c6a441df874e01046b480451be2093c14594bd1c0503860228df1000a01fc70b81351a6a17b42fb81df2272378416280e112fe06d40dd8dcc83bf03e439885f90e360b0c16b886105b2449a0a1c41b0852107c5b18e32823f01fc70b813501f200cc39885f90e36050c08f8db901be077c16182d701fe09744048e03108a0bc46b48041016e45ec20d83b310c20b648938df1033e09bc6ce8903175238e2178c07f01f21cc438d81df05ae09747018e170766033408f8db901be01fc70b81df058603e4398871b05ae050c2fc886105b2449c6f882f11b9a4f8c52e42f1823e36e406f807f1c2e077c16180f90e621c6c16b813501fe2014409825d23b2380a0efc11f1b72077c6e6828d8322063471b84911ad1077e03f8e17166e0a346f0811f1b72037c03f8e17026a077c07f88090ffe380c0bd8d4904a607f2146c07f1c2e4d9c48c41fd810202f404c41df823e36e403f8e17028604d407c80330e461cbc39887290bee17f438d82c51bc200f412e9367107a07bc89c82651c0638e41278df11a9202f402293930ffa47849788ba91c5e123c921411f8b12047c05d80b51a9235a401c8049092248f471b81971b39047e03f8e17076a047a0a1c5f70bf2083c111821f1c72380c37d843f0cc5047e03f8e17026a06d403f8e17026a00cc69a85ed0bee17e44098815102e201442280e11bc20974701821f023e0b0c07f80050f1e478471c841b2261047e03f8e1704ba380c10f8135006617dc2fe936703de44e471c824f1be24bc41468e2f04de123c6b440e1902a217c4098821100a04d4019821b058a4c1c07f831d000a003c07180e10ec61cf48f081db03be207435588cd0ea101fe0a191c1023e0f0470188111b9a030403f83c303f901fe06980cd1a9235a4178807f01310f0e6e68e030786030417883de902305a40fe43c183fa0f041e1c16f1a910f06408814323820f0c6b4807f0132093c1e0811e878720441e181fd02862014024808d02d23734099882501fe093c06d915b078e4d5a408c3c3023e050c40287230e5e014c05d80b301fe37346b480db01ba052c2488d9d0242177c247853c8b1305a46e643df813201fc8138d688787047c9208e390786053c3c68e3287870b0c1e3918483fb07f41e18dcd028636e406f811f100a204407f41fd828647046dc81fd1a9216241ef8e02902304dc2ef8e328b1302f4178939287bf0f0c6e682c307930f240a59184878736e40fe8d49023e050c8e09395049e0bc470183c18466035c1e3829e83fb05ec6e68db903fa06346b441fd9b9a36e408f849102cf064471b411f823e380c0b38df10066)))) (q (q (ReplayFast.packedGroup 6 0x51c6ab4055816a35640028603013e015405885f70bf204346b084090c52221c521882f234e4b5c6b2410d809a08248d39372810f02d4601848b021a02d404f8c03000a02846ba85fd0bee097c6af8603001e10c4245808707c61cbc38d957502ea060c28741759ade35d4002817509e2060c6ab41758bee17e425c8ce119c5021e6b9800507c61cbc2fb871b1ae2171c08680872aea356c6b785090abe13b466c410d9ae6065c6ac40e78ed20acc19f40a1887e0a3a04fc0c10c0a11c40618e07013e065c2488e0e813f365c04384911b660644707400583fa0434002831d09fa55cc13286950d0a11fc135850701ce027c7258e1102ea087c712409f81ce0434050809f044608846ff40a181ce10ac21084bf1c76205402781fa813f039c086826b000a0c7404f953109ca02840d98e512775039e342850704d6001418e84fd2ae6099434a847f01ce161c296817582ea011c20f85168b0f04342fc85fd041e081c9c345178142027c0998005063a54c42728517062636fc0438dac8a5b039c296841f008e0c740a78685021a141c135800509fa55cc132869508fe028404f813308b654c42728439007e029489485390a2e0c4c2c38db3010e365a296c0e7063a053c342810d0a0e09ac00284fd2ae6099434a847f0142027c099845b2a62139421c803f0bf205d40529129270a161c2a790231c0905d6002831d08720284721852d2aea05d22c3c03308561bac2578895100e4ee2073c31d029e1a140868507000a13f4ab982650d2a11fca988439007e17e47038e4b044202948948df5008a161c21080e71c75161e0508005063a13f4ab9826b0d0a099434a847f013e04cca9884e50a2e0c4c6dd80871b41141e2fb85f90cbe0434ac244bf84d6028404f8133021a381c2838e1884d7043405080c30182381a0fdc8070d0a001418e84fd2ae6099434a847f0142027c099953109ca00fc346852d094202148ad80db0201027e002831d2a6217e404f80e78a9e408a04fc005063a13f4ab9826508b602840868d810182361c04f8d89083e039c257889910361a1434a847f03f606d40968d77010e35e40c693991aad07ee002831d2ae6028408683b71b01039e0868005063a55cc3768d80813f02840868005063a55cc6c080c109fa099422d85f70bfa039c69c81fb1b1e37946c18139076206d440991c1013e093c129905d1af907ee002831d2ae613f4132826b1b0612fc0fd426b88420434002831d2ae6360411080e71a7200c40508047018204e41ef41fb88420434002831d2ae6360411080e71a72028427e80470182099422d81b3007e053c0fd8d57009246ac1178d7d04a624440c4812d247a35da0fdc005063a55cc21c814f007e44a46bf86291a7213f40868d8104ca116c2fc93eb04de1ff44b4882d00f607ec11781c11af904363428005063a13f4ab982650d2a0434258847e82eb39640cb8dac811702ec04592a5279d04360b780d10bfa17dc12f800501ce0c7427e957304ca116ca9884e50872028401f872f0e620434061839d1c8e36246f18dbb009202148928e1d0116456c6fa8e191016203407b82c510de05142c3807b0abe08d47248e4b0a5e4bac16c8124821b05bc002831d2ae602840868d7902ea06346ab41758bfa17dc12f8005063a55cc0868d7d01ce36240b7817509fa099422d8439014200fc3978731009202148928e1d22b635fc6c180f7008a084409c95751b0e107c981410d81a24e5c0b780d10bfa17dc12f800501ce0c7421c80a1007e09ac8d3810d0b3a06346c88005063a10e4073868d0d2a55d424f459d814204cc002831d2a62139421c8d651ab635b46af8d59043655d46b58047083e145a086c0a102260432135c0a100961674086c10d04d516760508d59031a36422c4c42122f514e62fb85fd270e097c8fb451781be4b7218ec31d000a17dc2fd85a10b4a1002283c3b1036912ae11b917c88ef17dc2fc86490c8a290a23ac429095622d42a643df876244da18ec00507be10dc2fd85f707fa039c18e4471818202ec6a2441b8a361fca1efc0a1036617aa1e1c047008a37ca139c2731c7d0e76061939e82eb00cc01a8d7c82cf394c9d28e428143059c00281751aba0e74050843b023d02866e88049007e1a3434a86850bfa17ec6ec80a10dfa1b9cab9843909fa54c46bd826508fe13940638085005e036c1e18dc51c3a1e3c6e443c388b637446ec842b0d2a17dc2fc80c5095e2254403810302024b9c09481351b2601ec6e49575045208bca398dc11a4207649658ad285c31b9c9ae4175800a05d42ef95310d1a1a542fc85d50a9e408c24d4175800a17dc2fd83c308760ff4170843b02e90f0e00281fd078617440dd817507be4de49b543df8d2a1cbc2fb86850bf647c4200817b08fd05d634a872f0bee1a142fd871b02e90f0e34686950bee17ec2f0849b085e167445b41fd873a00120bad3ff07fa1684286817508fd059e00285f70bf60f0c0fe8dcf085e0ff425885f70bf610bc1fe88b70bf2408c02780ab0d1a1a54397871b094214b429c8d9307be11dc9aa81671b5d0f7e22d84e50d2a1a1469f847f27d6141c3fe95ab1af507f6002839d000a02ac0fe80ab0d1a1a5424f868d0d2a1cbc2fb85fb0e3610bc45b84a107fa14b497943c3878600120fec17502f207f21e1c39d0d2a101434688408783) (ReplayFast.packedGroup 6 0x47fc4ec42098fa6299a0fdc2af0e96161435681fa83fb0fb487e41fba31e0ce20e6c5a1007600fc2a7850a83070c7c62941798e9a1aea0a3c4b9167504fe026804b0e661c94184410d808a01044238f931dbe051c0fd8e830412043435b86bd11be07f47c78fd3027e05e47cf413f819654f2086c147108e04343598183027e3f1c0228f930412051c08686b311be3e3c0fd8e8308ca24ec4fc82530c063e7c37b8fd2827f01147c98209028e043435988df1f1e07ec741884708621be437a95ad1f3e3f4c7de82530c062512086c0411dbe211c08681fb1d06211c12f8fd3027e27f40e6826484bf097c10481fb1d06051c0208edf008a3e4c115860b0c1a3ef47c784651276094c7cf80cb054509960fd8e83108e27f423284671f7a3f441eb93e684bf08240fd8e83008a3e4c42388df03fa3e3c7e9813f148e27f430181cd2b5a3ef2104c1fb1d06051c0228f93108e1b1435c86bf03fa3f4c10481cd027e27f2104c1470d7e1b140208edf108e56b47de810d108e01147c981470d721afc0fe8fd30d8a07ec741813f08ca27f20fec22b086a18cc33141fb80824e6476f41cd886210bc7e384651f79060e7de8175885e56b20a3c0411dbe051c06680c71d06032c7cf8071008a3e4c4238175040a082c59c81cd0c6a18cc7c782691fa61c040bcc253027e252a0bac0411dbe211c6d58da9092a010476f814701923e2c0658f9f008a3e4c0ba82ef1f5a0ec40668071108e1a4c0e682070c663f4c380813f12da279c1c98397138629a420b88ff0ece28aa0bac14700e201147c9884702f207340ba8637040d05e60208edf108e36ac6d4849482eb010476f814701923e2c0658f9f1f6a0eb406680c71d0601c40228f93108e36a4349869b039a219410386331fa61c0409f896d13ce29a41c39135138644b44a5934504a63e3a0a3c0411dbe211c6d58da90932023a09fc0411dbe211c373810d891e3f1a07fd19f25b24a02072c38906fa2be205cc18904ce02a2058c5a10aaa179c0c494f32aed027e1cb85ca810f1aa498e407f8f8e1f3c5bb405380a60604029807f02de05ec02a81591b5d01fe02980b10e5e1cc402b902701ed015e01c85fd0bf603fa029c087017a02cc05f8055000a0f8c34a86850bf2014c02b807f0bbe003c2ec85d31b2637146e78dd51bae0284892852108d251cc2408caa80ff02f405980bf00aa02c4391868d0d2a37446b68e070baa01248928e490f7a025c3d98e29078a02bc1d180152916469c96a4057800a0f8c34a868500fe11f402b407f8e461cbc2ef85d31aba123c2a340578aa2153c00287230d1a17dc342871b1ba2381c2ea85db1b2a1ef43d686fd1c96051c04b40538e461cbc9ee8087017a015400283e30e5e1c6c04f813f0962015c0298d930bae1774072810d1b4d015e00285f91ba6382c2eb85dd014244940728e4f1bee11a46554053817a02cc02a805300ae00142fb85f900fe37146e780a1224a0f4c28d9473081632ac67e888107da22c42a6407f800a0f8c391868d0d2a1cbc38d85d70bba03943de85730a12025c05c8e551ae20014934817509e201fc6c64175800a068c93484ed1b7904fe04f8087017e015400283e30d1a1a54342847d1ba2368471d8e450a3604fc2e8849a827f391400283e30e5e1c6c723810d8a1202e623484ed1935027e04380b3017e00141f1872f0bf217ec38d800f27b236846b68e451c96125c7248519034636ec03f850f1b1213c4667408780aa34fc0438d4b021a353405c809f1a6d04362ef810c813f021c6a5809f00aa34fc00283e30e461a3434a85f70d0a17e42fd871b091e11f46a680c51a8a04fc21985db08321ef43d6854f012e36546aa86fd028f33041a5413f800a0f8c6a98d3b0e461cbc2fc85fb0e36353c2a0851927b235540d18d3d00fe51742878cce813f015469f85d71a9a02e404f410da41e003a04fc4971a6d021e69d87230e5e1014043809f0b62151c2d88d3900aa34fc00283e30e461a3434a872f0e3604342ed87bd0ae614446a8809709e649a2086c521000a0f4c029805707c651746a7854d27c222c204fc087000a0f4c69d80551a7e014c1f18d53013e35342e885d51aa251746a784630a3621ea04fcd5300aa175c69f40879a76015469f80870a42146c04f8d52810f00141e98d3b010e353405c8d3700fe34f408681a31aa5043602a8d3f00a600140bc8d512816027e2ea8d4e810f015469f808705e2101434686950b621292043c0551a7e1014391872f0e621c6c03f8d3d0bae354c2a3857b02f200141f1872f0e3635442ef855f1a9e14242768ccc80ab02ec05a8055271634dc0438d3b0922065c6a940878176015404f938b0142355405a8d37224a350c2478d4b0c520434024923d010d043600285f70bf200f452086031a81021e05d80551a7a015405d80b51a6e4e2c24881911aa5015602a8c030739015660180870d1a1a5425285d30072300c2fe809f0bee097c05a8d5f010e01540258d6b000a02846ba860300ae02c41f1872f0e621c6c6b784b5021a3584113828d00f6359409f84a31aad043600283d30c061024441882110ea4e9c1f882c309ca13c44ef8d5680ab02d46b584b5016a356400283d3013e02846ba860300ae02c42fb85f900aa35bc907851b080e33f451288830c5221d46b083f10412089c278937300f6)) (q (ReplayFast.packedGroup 6 0x278c4cd837f04b1122636b87a12a3a096499089e284b3257c4798241075e277401d803d0da2190c9af8e0d12661a9c2f7879710d22344221869d04b249d21d7c03d007e143a178c7750732479a16ec7d504cb01ac01c8069066605e400b8019007a00fc4b889eb04ca292c35985410c3218741038a570c7e1c5c38f91fd05e20a3618295b7024109960bc803913d60c5c4b8806b00d20ccc132894d0d7247ac0bc803913d60c5c0358069066625c414689c52762219c157879d0c7e0b74adb8a2e85bb232439f831702f200ec01f8761092a1e5426384cb0a92285c51c858d0a150a360bc897113d609941a9894c84cb00f4127827f03b24d5c8294039869200e20aec1f720a100e60e6801900d600e40ae953b149e1acc2a094b1040e1c7c38b823906020f1c8db4239877a46da0aec03902ba08e40e6806900ce01ac0368265235e122428b4265839a126435994b1051a1c5c5db423982f208e4156873f04ca0b7450b849914950b763a282ad039a01a4033806b00da0c3c3b1826505ba12644b289bf06fe1f6c5209321235d0b7601e803f141a26ec4b186b30a8218641bf8a110c7e4922132c76302f2218c01e803f09ca03ac28b895d137a1acc2a086190b36132431f92e8847307344d182f1136626644d084990d661504a588745055e267c4d287170b0213243af8fa706d2242a01cc15d02f217fc01c83af2a7626bc16e8239133e1534132899c847354ec11c8179135e0b7449781d9133212244d082af0d4e181c9414489891213f21d7c039047205740bc81cd14da272c353835d12a60e1440c4239839a25d4a9d895a807305743a485ff02f2073401d8039003200f401f806b00da0b641568205075e25d44b8895d0dae1a9c075830f12c6122c4eb892b0d72516c14b91ef04d2199411c919b230e0da42e984a32af9122e0e689750c7e190ca5b8966875f057416c81cd061e1d8c1d789cb24521f6cad18a5b12a61b5425c945a875f1d8c18782d902f2006436b83af138a0dfc3ed95a314ae25343b8849d230e122ca2d43af861e01ac00c82d9040a0ab43a486a705ba0ebc0ec89d70c7e190c30394b7241614921d7c6a70ec60c3c035801905b2081415687490bfe00ec01f9227126246541d7920b01d647ec4a388670a0e15f4a5b88c9228e142a16ec6d70bfe0064035806d0d72516c14b91ef0cca1dc424e848b230d05760ae835d125905760358069039a264ca9d832f02f2263c39c8979003208144ac80170d5e08ec302855f12f60e548cd815d1316048c0fb82dd13121acca5842dd80d601b42ff86430cca3e5482882dd2105157e3b18179131e1e5c4ac803b007e482c159837f01d6219cabe89850abe15f42f791c90a21181638b81cd1f86264a2f6c775072e1efa2d6c241211916763a492788a0f2834acb893c875f090411f892a82f30d7c0bc8069007a01ac1b1836506664d5c283895f12ca256449583170d5607648298355075e20644ae45078b4e0d7c1b2935700d601a41b1833302f200ec2ce89dd1312250c18b827f0a0e3d1c84987d909e62914a028a0c8b3b0d7c1b1859d12fa1cec2d687d9131916b61b181cd132619ec4c385a72a7250142d68717130a172c4c1459d8b4e0d7c1b2935702f20734034806700d601b43a4859d13de24cc33d81d913b617b4a9c94050b5a1c5c24685cb13a117b601e806b00da279433482810c9241622cec74906be0d949ab806b00d20d8c199859d0bda1f644a445ed8b4e0d940e689530cf624fca9c94050b5a1c5c49e89390b9715fc995459d807a09fc0ec92030f1e414a0e6c7cf0b961f1c0e68a2f0ece17b20e6c1cd0b3917b63e385cb0f9a297c30289710da61e642f68a010b3a126452586a90c5618d44a6823b11a2248c88b8a390b664ab2315c445222e28e22cec5cb0f8e285c2ce85cb0f8e17b45008445147227ac3e6959114bd16763e385cb0f9a297c30285ed140225c436989eb0f3200e401e862b0d5218dc4a688f10b3a0d5c4e2914b131d18de3e385cb0bda280431583ed0d521f3452f860512e21b4c4f5879904761fdc46390fd131e060c1a2831c8c571f1c2e585ed140225c431a894d04761ac431546358b961f1c1ae89ea8c5700fc3e387cd0b96297c52586b3007a186431f854114ae1d7430289710da61e6419688db0c56101431a8a390db212e42de93308c6b1f1c2e5875d0bda2804aa789708c0b17bc2f88a4b0a82295a2f6c7c70b961f341328a5e8b971f341af836526ae49744f245ad8b4637ea2cec7c7070e0d1c4e2458788ce42622bdc4f320ad118635688cd11ae231c47188391226095c23092668abf261424c89888a9b268c497851912f11506359803d007e5702296c01914524fc452945218b021d0c356913b119d14661f6858524ce477c87e431380860c4a28bca0d134603ac4df450f8d661862283c039007a00fc82d8ead04a6422a0c1c2b5030513f601d803f23d112fe2d99252894715f42854499807a00fc3a986b30c3912562f791cc88e300ec01f85111f9e143a21fc6ad210d10c60d3819f1f15102e78181a31d95102638b87250a21101e7ec92a91efd0f169a88564875b1acc104439d862e3d5a18ec9af01d62712178c9a302f226ba177c6a70d5e250a147c9af061e263a146c9b3143a03ac4e5426b8d5e1902133c74721a109962d28dfa84bf) (q (ReplayFast.packedGroup 6 0x56c2371c01529951aee00a94488cf30054a23466b802a284a331c0152351190600a91a68c730054a0a4637802a4d3a04ac0150129162e00a858a8c6b0054476462b802a46922a2c01522cd106e00a8544805f0054017407b802a01ea098c1310835145e36985168b0f18ac2c390a108ca426a2c3c4690b0d18ae7528ea308c63a8230dc4651d01186662e8b1d04fe2a9a302c72f2b1e00120dfc741037d172e39787250e561c74ab545c9aa6a0ba2103c6db040d146e00a843d233111d6098851b08e9163636894388abf1e5c335454d8e8e172a2a0c79b22b914b61c5926e801708640054069817601a200bc2af002d14963e39238867f1d9c19f405982720162128c67104a1145e3b388ea8a1f1d1487f409f8ee6027a072c39101c9097e11f825e85270ec414945078e8a4832170c4a705c113e63a384f889fb1aa46da44eb8b6a488226dc37f22c5128e06580ae893b1dd455c441389b6104a24cc5a328fd12362e4867889170b4c988448985a61d62086c043021911c63ce944a88c30e14a60444b8d6e112a1f8c76d23290fbe3bb8c3e87a71d244eb43af8e924dba1d6c73f26250d5e3cd86e286133304002400d802a110411a91bc800711941f787fd0136000c006803881e30c2418080f128990cbe8008f27033e3f2a178c2f103110c760c68edc85e3017c00d836501510bbe3418689093d0b760cc81ab1f090b5e74a904108ca40e2148ce7b08ce3ee2147c199032a3b7a146c4b121d2117c9cc92f48507233c98f83ca81c300141f185a501c109c6ab68f91046a12cc35b86d90892504c23c80d107c600148ac829e81ff070407f41dd85a60b5a04ec2b504e1002e129809d00160772138c77b252509be1e9841d07e1099601880bf0fdd096618b810484ab01cc0388666837b00540de91a484130bfc9428302840b108c21590e0811b023448441cd8d4a08ec14082548307339c0ec87490d5617bc3ce82af047e060c4ec825f2aa6275c7068179119a235c09a821f18e2445441c833d24b2095c96f8809108a1ffc9e7835f19e6118413886e50521060e0c18ce729da54cc36a8cf30c7e07643a481cd047e0764355884f109a479441b891321fa095412b926704fa11a44d68ca4839b1e3c90641838c7e339ca7695330d6a1b5437f827d0f1e546a0bcc749047e097c4eb83a91c1901b611f951880d70ab4187859c80d31fec9ca406791724454891403f802a012c8ee403d8e86160489d946c8077195c37e4039806e1194211887e802b00541ac820502f200544af89b70072314c1558727056a019c1bf899a8073081401c81cd040a27bc035806906621dd40bc89b712be090401d803d0e821a9c01f87ab121a22e488a8bb7121e276c2d88736807f15f40e6820513de00fc01d4067840a05e44db895f048207344f7803b007a1d04353957d0afa1f4c4f2803f976e37ec4ed858313a100f60bc8067007e00544df803d1f821acc4e087d30075019e1028015007e019c8d1835713b9019e12c8205002a00f401f82091f8227740c189a324160acc1bf886910ce464c8e78015040a27740c189a3039a01ac034806700da46bcab4932114810826104820504ca2774359803980722792132c03b002a060c3e9826504b209040bc803b002a0b4c1378a4513461adc39c851705660dfc4fb957d09fa160c51a426f802a0b4c01e803f00d601b430d86b32642199a132c03b039a0eb452742598076005401e803f12ca3f0435987d312d5082601d8015007a00fc34f8fc105dd08163ea803a82f30d3c00a403b802a0d3c0bc803b13d60d6400a415d9cea064c72e403b82f2073453689c5040a26bc0ae89710b5a295c36d8771074e0054169831d007630d20aec3a702f225c410281cd14da0054169828314be1b5c0ae420582f207349688a6c82bb30d418e872700771ccc2388a16807305e43e987d913d5005e3a29582802b073400a817914da005c1044019a0de0b147b24015803200540bc8039002a00ec0bc815d12e20a041ae894c82bb1f4c00a40398fa627aa00cc7d9002b005c0bc8a5f002a1f544f2401582ba005c4b5803b007201a40338015003201ac057927d040a26a419782ad061e1d8c12c8395138223cc3ed8867243e14b212ccf0f04de41da0aec01712d61b7c1c5838513524a644e0403b802e00eca07815d12d627941cb8395135227042d6932114a505763e9817902ba4b44147415d82f200ec4f5801714be25c436686df00722374517825906d20e5c1ca89af138a0ab43b7811702ba0b9c52b88550ee24404a909283147109660bc897100d2006403587bf23361dd41038a57065e38844d7415d8eda515a01dc01702f21f543ec8a5e8073005c4c681790fa6263a00bc1790072005c4c787d512f9005e01c8179039a5344035803900d20ccc0338017003200f401f806d04ca1e5c3a282dd12be057431f825913ba126435985410c3a123410389e30e2e1c7c01d828d133500ee3af803b007e0ab418792e903ee41e42758f4484b30574035806d0bfe4c84332415d875e2774353848902ba26dc12c951d0d722064499415d875e277424486d700d2005c00c806b02ba278c7d28639040a0e6499d82bd27ee0c0a0aec95f003201ac30f820705e20572244c95f003201ac3b88775040e278c0aec99b061e057212cc95f0dae1e8424487710eea) (ReplayFast.packedGroup 6 0x31c37083591b8e0224496816f15aa1b9c05881eb90b240640c68f06816305bc2ab8555021e0b4c2e9843b01a602c428892e50152007c39990ad03d60772063c049018e01ea2c5c431116912ae96392c31e0d028e02480a288eb3d4c3738f4a818b3d3c7a58e6b08ce0312239c22d04660772238c363021e4bdc1ac8942887710dc2c5442f9dea3dec0d6901a85ab525ca4a40c59e9a3d2c0628f3108ea3d2205dc0bb016a398215dcf7b031a3b3a0a5c76f08e104fe0db81b900f502261b086e101120d6415d8363046e3f340a5860d021e06e41a786db0a1610ec255842f074204fa15dc08906c61b843068359046e0aec0a7833125a2250215dc34f021e184426a82370a1617ac21d84730cd20b5415d4611846e231487d850a8c1b0d64044823705a6043c30291f1029e0d8c198848b128107963e987cd14e10226169810f0c0a1b841ac836312221cac39984d509ae20940ee86110a16110433486670c1a079404486db88821b842ab81b9085e2502044c941297e1b6c044802e928b57544a049439f862502488c10f05a61444370861103ba1c9c7e186e106b20d8c48849418dc22442498c8650036058a2c5c0d312610aee08784d30e5e1c9439582d30bd612ec36e80f30e020622044c08901260622051d2cd05761ccc051858a885f199ca5f807a85f3013c217807a85eb3bb4176c1931ee103c649a82d312564afc17a82f901e20bb205ec0411dad02de05b80bd1cbd24fe26b81208263010c098403f807e0c84091493d8336064c7e9493b8336064c79a4939832a3b82499c19303323eda481cf05016e240a498d2e501e924be01f8321125d16260238588925f03b4091492d86c20d8c1ac86e1123924ae49a85a10b9648548f8491d8fa649120a0c141126a049248cd1e3163124463e68ae492073cfc1898f8c8a7b1cac3908441086a14f247fc42327c911f6342869508f9084e47f89030442084c840490391fe41c410b909691ff0854111821f20e923f609c937a91eb051438345438eee150a317c30f03ee18ba478c6491c1923b6157825f2aaa0f4a475c44528e1237e7b68fd903263ba246dc8db034a063c0d08eca91b7101c0c6818b1da510c620584310316064476f440b91b610c420548db9dc63d9c0d68fe091a7119c2328f208ea3129c469875121bd234e23384631d69234609a92dc8007108c00143f587ea00ba2b2c76f0996160c9b440e782a6039a0f4c4cb0b6a159200ac049002907260e481e8919703bc99b4431831a10c245acee51faa064c7b448b3822648bc0c581931ddd22c681b84691d25221e7598465219116562ca91430d124f32441c0cb00f503160628e6f017a3d2a062c0bf018a39aa43fc87f1106221c1628f5f08ce3d8a443d0d308ce4322441d06b08ce41b243fce731d660b1474e487b809a08ac03d486f82ea54b42014865897612d403d48638d121a0c024804f094921863a3874b1745217e2ce88d321f9216642c86ed0dd23ffa42ccfe50dce3faa0c1cb8d156e060c619484787022f6a422c037006a00c474c483f870a0e445de483196120e3c575462f8ed20b922cbcf7503263bc2294c38515d10386070940887bf0f7c1af8a9c815b0f7c54e80ad15a21f1c1af8ace87bf02b43e78ad085d70acc919815305d502b62e283df153a02b45e38a82815b0f7c54e8a77230e2b2c4228a8d01d62acc0568831159902b61ef8a9d14ee2114546918715963664056859715850f7e2948a8d07be2a0c0758ab30fb21f5442343df8eea243c1ef45298a525444541452994ee1ebc46e8529158619ec3ea8ace87bf1f6456642eb91fa215213dc21f07bd02b63688241074e25044a28369072e2a0c3b681f705664a0c4348867107e464c8e7827b22a6489485e862f05ca0bac056822108424e42422c35f159e1f4c56685c5267114a655d8ad1108a2acc2e2876f0dbe132c99087c315960da41ca86d103ee2a742da8117062214a4174840510b22154874919322be2aac364907f108f2b34a028ace908b2b442e2876f0dbe4c843e18acb06d20e540fb8a9d022e530c18885c88a131cd428483e300090dd61ba82ad0f36132c08b88f510aa4a720bcc2af02f1210e1f690cb171d21063cd9476905706ec25c85ea904b08c411b81dc90370bbc3814819855e125240ad59f0a1920464088c690b06316a408c5810b0a317a407c6b50dae1bf233bc0bf279d19ce339867b162217fc3e68677163120362538bd68cef2c4c32486e10dbe171499088dd0f7a1f0c32f8b0f0e2e0da426587d3162e42145858677101a5314586480d8b3e16d487746778afa1eb4361836306aa29d45708e0d15f119ce3e68b1889ef19dc33984f690170e9c3e78ae48e270e1c95543398e260ce224cc35f22910a3624c88b70519201e7cb939928251fee35a86fc8fe70894a704701811202a2100c2010cb2549a273d291285208ac10184170ef21b74a7587010a7a139c08e81450a8a005425247f18e76232c3ca47ef8f36330a3acc5a504e106fe3538759037d1f1601880370afe111435190030f891f76156924a837b1acc2e084b923d646dc32d81bd264e18aa3edc035006e1d2430447c58992536a3d9c2cb243a095a3acd1df006a00dc3a086088ea3438c2328ebc802b00548d54737802a1fc2383c01527d11c0600a91128deb005438346eb802a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbd630288b305e922d637688b4916724ac45946e78dce42aa496d0a10dd2439a255d06909563d72495c18d03161bb476c48b5916a22ce459818d03163b3a459cef5033e3dea302cf851dfa067c7ee431d8c0a22cc18e922e85c34d7417086e91c0d2446802818b1fa1237e04780af0d12009c90948db9f1206ac78048cb9ff6062c7e243f787ee3fdc0c58fb69107134c8e3485996b22db40758b468cef24f433b8ee08e0f010c7df44798d0a1a5423c46db8d0a1a5424046c59f1a413c0d18fe2817b010c05e4677832e3cb2306c0790c1901be039806f0ab1184622086670c1b01d42ac460591663dca210d2ef25421562114d4430875081e21090e6838f071c10341c18452065c0c58fe88207040c0e09053043a425a077c14501dd162e35f93428b1308d4044441b9f1240bc0d08fde87ef063c0ca8f7681df1e8409092150eea03ba0f5c41b07ed02ce0f580b28a6b1b1423f45118ce62c4a1fbc75307ee00ba27dd3c325ca058a26bc68929d11086213842121b912ae16290c6895309840c443f58c8a19246914025804a0fd20f6c44122f1072e0198037006239b20a0c1ed03960502245c19503263c5a05ec047017902ce0598f2f025e3cea241c649190d11d62a2849a820707040814471806600d40188e688877009ca5644338866062c0c88fd288673ddc0cb9006860f117c2198306880f334424180ac84373c147c681ab2065081620f820481b3036410d822320dd0aee38d8604807f00fc15d43f58052058a16ac2d5031606447e34331a076068c7ed40f1808603c2190ceeb03263dba189c19b1d910b7676c82dd1f610c1e36f82f98942117c228841885ab3ff40cb8f7081eb00dc06180f48577101c46d8ee303563d9a114cf6903223e7a113c18b032a065c7fa42179f5a06447b541eb826607aa0f0c14f278d07061108219043e04148314103820a040a0a0c5fd0e69048e0138418820b083c9a682128207086c111905881eb108c89b40f1808a010476640d9a0be087486a40c7809a089c03d40c59e1e065476840bb80823b7205ac4cb26d100562d08014816704d4099812b1ef902260248882807f236c46f8199032a3b2200ac361002a06ec01f8015021e022497b83630bae0d3c4a092d12ba9022601f85df002900fe01f81bb002900fe01f836301e2178201fc01501660324024814d007e155403d403f85aa0054044892d041e00fc2ea80c7021e24b404482d508ea0d8c00a893505a60b0c272834f02d2216406f8103101225048c392d12baa1c94288902302821ffc05a93cf017647447d040bb806604ac18984a90b1102d605f8f990346428a059c01503760054059810f0bbe4bdc1b1894281671b8400a80b5234200fc04482d3021e181449682c309ca05a449a81b7037202cc8f8850b25ee1cac17c88cb018a041440487ff018e03647728f071e12119c05d40d9824603d47f240b389ca1554383807b10b211d4063804b009a037c08180d91012048c05990a5042e41ca082d2e7020a04dc7cd412390121ffc9f68f9d033e3f9a07ac19f1f3102d600a80b505a6043c3028363069e24d42ef85d723e24bdc3958733119603d40ee8225060a251207ac321128902d60878363016a4bdc4a140b5802a05a41a78363041e00fc04482d3021e181449682c309ca24d42ea80b510b211d406f810310121ffc06380bb0b0e13ec4a091870916408c06c892b0165036678386e71e1902ce3ff8033016603647cc812b0b11036637393ed2155031e75486e71d4502d62398727016902ee9f586771e0d02d615a8944807f05ec00ac10f002a01c401f8189204e043c01f8189002a01d4038807908e2022449682c309ca02ec9de80c7126a24bc05a40c781da01d40878473056a048a05dc10f007e062400a820f08e2022449682c309ca0c1c2c580b1126a174c05a8229045e031c051901d1ef6403c80483130382192c96d40b181763bd40598e8c81470364058408586623bf201fc01500ea01c40318079021e0b4c15d808501460fd418380f50a22135c268841b007e07840ee430786c60d6418343f5821e005415d80a3259a02140b7807100c60b4c30283f503c2077411481cf0d161a64349808e87eb106c28880f707e90aee00a836306b201d4238810f05a60aec25589350ba625048c3843b127e1442255c36300ea0b4c0878605126a179c4a092150a6a122a15dc58b002a05bc1a7836306b211c4044892d021e0b4c27282bb126a174c4a091870876144439987252baa0c84182822503b910ee03c80f50dbe242215dc20f10b212ac23a843b03160aea091c9350245162e3708359054116268528589213d10ee80c901d1ef610ac189433185ba40aa06cc193032e3c2a058cecf03363e7a00ac10f01620d3c1b18359031211c4044892d126a155c06c8015060f179c078c5c5128103662ab855501e20b5406c92e52786179c908894085ab1b8415041eb827204b479940f18aae0b4c30282c309ca1b842e9946b016a0c2c198894109160c1c26b93b505aa10ba063cf391d8a066c7a840b5818e02d480e878f202d02d60998105100a4ed44098f5900b21e3c05a8f0c818f3d4c3c78f4681631b841ac8dc708e20224169810f0c0a24b42aa8557018e02c419882b506c605bc56a86e712821e84078843b0ba607aa21dc92d0b1502c623885550aae) (ReplayFast.packedGroup 6 0x1b7e78d8fb5032640c21eec3dd11b6545a33bc6d928b5194e7f081a11f15084e390872d0605082e109820a8c230b4c98745978e861d043a28b868b1732c408b8bda84371abc10d4505a08a3f2c0c98f268a030e241c78bba891f0c9c192807a890b309418d8bd888f70e241c88b0688a317bc3ce82af290e43f2218c79d1031109e069870088433c0c0d58f8a883b1ae48b4441b86364df2209d43d2545084e1c482128817001423484631a9910264808c6c87e7053c8c243ef9fa253bc80243df9ed63b9c0c98fd687070e0c20d43dd87ba06540c98f1887bb3ecc0cc8edc87070e0c0ca818b1fe50e0e7b9818f1f65081e9538d1e840b08141034331888210f43824313800a109c20e8e428117119404542f598b2116460442df8e7e1cf45c542d798da32241f68c6285770124027845e8533080c017429589920f72137c295053201ea131d237212a0ed480d42618d121a44381425b8d9e1d948a24229870a005a112d1030e25086e35380ac84270e44582420b98ae0e145a040ff9a8e34f469c8d4101fe350a059d49f01663f440c98f2a83db069c77c41eba3c6424448c41c7820a102c2cb81970625000e05f800282e3139c1f7410f86fa478a082c1510861039e1c180e6820708940e340f788a2104a077c38b231100e605f803881930dcc81040bd86820f3a05bc391071220c2059c19703363b72058c21b126624e2023c0470e0d0236264826680fb0414081405b95261164544400b80160b5a02cceaf08ce11a485d400b925622c2004c5c5001600240a48559230e1b7ca458455284a0c1c03780ae8017171480887750e461b7c93880092792140406480590302002a02cc10f230e1b841af836522c20cac32f816b05760f7c241828b0382098c05b400b80121714077810901921404441850509ca49c480887750e4e1c5c36f93c90292461c37080b3074e0e5404683bb077a016c220866704aa07b432f887b017a179c03185ff0d16073c0e080b1091e02bc03e800b00b224440c881971ee501667ef8f890346412a005c00b0182016440991c110ea03dc13788231d12062c73e40f781ee062c0cb8ff881ef3dbc0c88fbc80b303048ec8059025a085a005d49d01ee002c234815d9d0a39dc0d18e96801724f416f826f276621f443c8117104e1ff47bc800b1ced03de1988f80816302c4218831d12123d642058321005e01641e8881310ea0fcc234815c80b700242e280b324e203242809187110604241ca805b011b1b7c8c88163060e10f404640ef8a021414a2840b3801205ac05940db819a409a059c0090b8a404406485050e2e4f248c386e10166110432f80db0b1603ba059c0c9001214142e290110e461b7c93893c9230e1b8407b826305424d2c05940f7819200242e2805ba792016a077c91d038102f622093430cbd00262e28421017a00242e291870bb203ba06dc441202902f606485c52b9a002405e80d1019217148c386df0bce10f413092cd121202a205ec0c9001202f42ec939902e20bd205ec0db096200249cc800902de171400480c9017a1b7c8c380db087a242405487a120221c8c39287270dc203dc05c825b090a07ac33b40efa7320c1a06dc5c50bce03262e29187019102f606985e68167204421940098012169400480b30b8a5732059c0090b8a461c2ef85db08f624b481190e8801317140778009178e4852004c5c501de49c41de85c5230e032437385d909760024051d0270311016e0e086e90575002637086e70b8a40442ec918701de032493883950eea0e9c05880090c1a1844ac6957b041604a410980f1031208a490394a10396240c89b8653086500262e2918701de032405886e7087a1b7c48486e12022176439383a709ca102481184a5282e02f402d85ff0cee199c0f688c5045607ac10780b301b6028c00491d910262014410810112763b047618e5b04a65072004d49b1d7e4b74004900d1de606b47bc46e78b8a461c06490110e461b7c3d083070d8a01bc46f46c58b42179a064c6df0bbe0c1c06480af004e1154909467781461ba4219c6772965108690a87752021098e13192c087bf19241ef42bb88661b12077c2bb0b8a176407790110eea49c41cd834103110aee21085c5230e0aec037860b8c164474903460ba0221c8c36f87a109361a2404744218b8a461c18342bb8b4217142f380ef8dc203bc210814d01de156437085c5230e18442ed85df0dce404436f948b0e2e1a2422987ad0fb21bb2077c5c502fe0aec2ef91870f421b8407782550cbe404436f83070812182c04741e3925e1f02077c17f02d20aec2ef85c5230e404436f83070e2e1c9c3928409009203bc07b8815204604fc24d868900b615140f18616927b1f4c5ec492f8f861c9c94b42dfa0260b7c7c140b79eb20ed420540b1816e02c2496c5db0bbe4bd2217c4450079028e051842e920740d4217912b0dd2240c81e904d09e63cfa0e0c1c1294524ae23384631d2122d621c861382ea016c24f46059cfe064c73341c98392184c34e41eb8882199c5f4861103da018c11581cf03d5158e28285628abf008c9d541598e86157a083c159020d02de06080b685db181445a818d05d922d6776818b1db122ce26584609023120c3eb83f48ddb20446378c650afe320a373c6e712590c8677d8321031a062c76a42f5916a0bd2373c6ed0dcd)) (q (ReplayFast.packedGroup 6 0x1cbc00180050bee17ec38d80550a9e569c034846900e6003c084805680e717dc2fc80731aa9015600285f700a9077e08f81b58bee1a142fc8de7236e197a09dc68d023e041c39185d30f7a025c25c80d6820f000c2f381b503be000c00283e308f21cbc2fb85fb0e3604ecad381070302102a083c68d0d0a1bf400283e3000611e43918069020d04ee0da868d0d0a047c37e81df000600141f1847903de04ec7258463078601a404b85c3001107be0018736836b06d408f41df823e000c0da8e570e461a342fb86850bf21bf406b83f5012e1efc3c787d51c3e0eec24141b58d1a17dc34285f91bce077a0a0c5f70bf24dd209dc5f70bf20fd41db83090b0a1604659411f800617ac25c872301fe041e7e1809681ff17e42fb865f0e52000c284800501ae149427680731ca5035e2fc85f70cbe000c0398e5681170e841ee407d8096013c4c4811900ba266c23b816680bb04644c4804f009617dc2fc8a2d1492295432181668073035c21e864080070614001805d01421a148f5803880bb06140018685236e00e62ec868d0e46173c3de80970b4e1f1c2fc85f70cbe0f04002852507ea2672001c1870006017401c40738f8e0fd2034c7c71285017634686851bce1bf423e87231f9e025c00285f70b4e168402a4039830e1c8c34680031f9e176c34292fb0bf217dc32f82e108fa00141f1871b00d201742d3835900fa025c3e385f90bee197c23e800507c60d2c4b583f514c24db41f683e51bb2392c6aa8139007101a62fc85f70cbe0b8423e80970d2e1a140a082690f8e01741dd85a706b20d241a583f515b22eac4768c5480bb025c3e780050bee21d42cf82d6800705fc0c2800280ab1f1c1a5852507da250a001c1870116097403483c726d60e9c09d8999000a17dc2fc811f0cbe10d4370835b045e01546e88d3f131e08440014055800a0f8c02a805d064623f49b64069811605cc0c385a70276041c9b5825d023e08d4039829f0bf217dc32f824f174e03fc03489a1012d01a639881dd00fe1f3c9ac80691b6d041e391868d0d0a08cc0da86fd10ea1efc95d9389020d06d6119811f26e201cc902408b82e6061c2d085a50b4e17dc2fe81b506b20d740f7800507c61c8c34685f70d0a17e4381899f0cbe0eec17084070f7e022c4b5809707da0d2a0dac1870b4216942d381b4811700141db8e4b1b1e35540458dbe876f17dc2fc8ce1113906d600283e30d1a1a5c2fb86850bf21c0c4cf865f02820b8413482d7080e1f541db92c519dd017602e8211036a205c44284af13150176002803700ba44dc44c84af1ba122762fb85f9113926863918fc2933f1a342fb86850bf21c0c32f936a826313b4098485b933e00121e1cca110b6331a117d1250785050600283e30e461cbc39485f70e3608bc1678140933f13b42798d8a933b3774729499b800a17dc4fa8a0b07da2892108cdc10422370a4ccc00508461094722413b82764e724c9c9d50f9628624c7c00507c64d924c6c2cf04d1262e6fa82111bc518a63148a2693130194031911a930f08ac182498596420db461349838dae25c24bfd32912e125f613095a892f71b6424894070e051fce3f982fe91bf1bc461e457191be30c21efc7a30ae106861ef81a1032a3f5a1efcf7d031e3daa190c3df06423bdc0cf8f7c864306340c58ed085db0c74190846305d924ce78e8933206525e6a7887ac89ff13fc24449758f1a1e4485c49718e0a4bf43814485890a332a4b6c77b0609150e20b854292d7331c3e38cc892d324746224967a8c62ddc1878bc890eb2b943e3887492cb1f4c3e68ba492c74e0c3e3877c91631b64a0d87028c671c0c38286d52abd029e31980a68a632d0c4588b0684131dec104452b8a6214aa4afd46f115925765938af501d62c1a3bec77d19dd256e5828b2501d62bca4acc4d30a19254e1888b4a929b0764355825688eb1db4368847492972e242cd80eb16a125265c28b6101d62d32495c92b1c190b161628e708b13162425042a5854a1bf24a3d47b19310dce2f886d10fdd0c362f882ad03ee0c341b9942688eb07dc1b982ad061a514a20ac86508e90a663bc9557277e105414c49458fa64f124a1c7cd198d24fe58b838d179124f625e86b708fd24ee05f930092731f64650492f978603ac634492d8f9e31b2495c36911d924760758bf492330c6c5ee49118ece16cc8a247578eae3352484c8c519950fd61fa949292072d0c3e68b3e90df27b43e88a628caf326c0758bce87b30f6443744118cae1042480c31b16a9237e18d8be291b71f3c58b48c58f9e3192458c31b15e9220e3ea88ac90fb32940758bda90f709f4abf48759016250464a483f8f924aba418c7d31a390ce619c94c68207040c0ee48278e8a10fa2a0c921123e54a42a048238c92276219fc2af067d20663c6878f21651426391850888231044aab4225870e0894479400f8d1a003c25248158d121a4437e46e9a97656a2329c6530dd240c2409c7131fb206bc7b34811852e55fa23ec00507c611f2241c483147a3222284c71b0e621cbc28447c18cba196c03d47078e0e3bda3b2c6f90de6501a329c6e90ca51d06216842921cd1cb61c5883e8e4f0e241be8c0a8e431c840c792548e433fd40cc8ef08dd31ba41138f75033a3db2389c1a303523dfa383cfd7034a407a374c18f03163ed2373c93b1d8d) (ReplayFast.packedGroup 6 0x15f425c86d91676516c2d885c1159233ec08b9505114e1f949338345173917e635993af0caa46dc32d863882330464613436b95ee0dac58445f79866513c6198709156d17d635786ad1551170e66d8c4101d62fc22d1caf901d62bb22b2c38716210c365c68cd70e8a494a064c06901920c3496885a70b26346ca8f85a70b262fcc2d08cdd069214260758c42861b01a496880c90fa604542c989450b26168466d80eb06923102064c06901924b442d085a50b4e0c346638cef022a44fc46e8d08861b23742d385a50b420c3428485a70aca1f645e44565a6421f6463d8b171922530c8a7955c8a1314245ec80eb06923092284d4310eae16d446788c3232e22f445488bf0d462574a6186cd083a2eea186c5a10b4a169c2be830d0fb231ba186cca311ba2f8c3b18cd5099616d408b907b117a473c45484eb286230c4159838126d21e2c17340c980d2142446e87d30b421694968922d022a1ce42a280c90faa318a064c0eb0a7230dc35684450ec61e6c48291870a722cac6828c7901920c3455e834d172515163ea8c6c8a1301a43e992d1022a23742d087390b4a0d2428480eb184630dc29ccc5121ae530a284ccd3185e159465040698b4e164c03485091a361f3468f453787963442284c7c700d2164c41844f78dba462c999841722da13742a243298ec64a6a034c5a10b4a169c2be84f7065201a43e385370f9a142229bc445186233bc0a986cb0d4616dc2b388bf1186465c20e8b26893f30c45f181530be90ca62d3887509ee169c2d085a5065233cc6658c592a26230c8cb8359175e0abc9418b42865313dc2d085a50652127a01ec1530e860abc3d5803d121a19fca9f432986521ab422286150a5b054c01e452b8fa64e0a284cb3f0a071d74aa744f78b4e0d2443a44a599e610fc652449f8fa6332222cc74b08b1120e5938be319aa1da495684cb123e457c83d42738ede09ca23eccf3194a2e3466b84798e8a541a1bbc919185500de3a58377055a132401b914488ef17142f44459855a493a228c6d3087b4ab411d90f8884f1d7495644258f9a24b220ec24125061c443f741e3872a078a20dc7d50811102e08b8bc8880f313422c8bfc87bf1f1c418400180020f7a1fac00111bd0f0e000852a878300043b243bb8002109a1dbc00108390ece0008610839300040e4438d80021c0204ec00101390dd60008cc4854f000415340f3800203ca049c00101250d6e000940686970004a08432380024cfa189c0010a6d0c26000850286070004887408f8002023a074c00101d10c06000869c85c3000439a42df87162f2a146c6af0d5a2aba063c2bd0726123c3bd83cf06020c0c08d80c684e717c4936852c84bb0c3c3ee406798e2019c61942598fa2320a117c7d71909089e36586cf1a5907b600086d90d161a6c0f642118d161a4c37e41ed92f6127a0b3c16703d907be0cc8fa283db34342da8d1e83bf25d440c90da836b34745f8831b188106a66008d30834b1b9c75f41678b6e45da0b2cbe1083630ba0a5c14b1dfe066c0cb8eda82973ca482340b78f5e02da0a0c37d127d035e32980d71026089c7b6413b833a204a098c131027606a40ce81b11dc504ee09887211fc206947814131826204ec0f68fd8827706440cd8ee882631c84818411fa94a33ca08ccc4d112e30ca084c38f15d9041e18b895281ff1ba422f40dd8e92114203ec2ad00f9035e0c8871281431ce416f40978b7a24c203ec38d0c5d01ce01988fe80bb1dbc1ba40558b460a3201bc67509ed003e0998258800b0e040a540038e8e210a000c001001e000c2ea85df0575000e000803700f9000600780030e461a3434281bb000217542ef81b50f7a037437e8874800300040018737001e06ec3948509000a01cc02a817710b5015602e800f00061c8c346871b02820edc20595390bae1bb43de87cf012d001639480030a12000400280a11ca613b40398d5508d2015402e800f0376316c001871b2a7224e2050c00f02ee000402e80030e6e003c0dd87290a121c6c2fc85f70cbe54e437680730142216c02a40a1800a11a420580a11bca35141d98d4680ab017400080030e6e003c0dd86ed00a71f546514001800206d402a40018006000472b878d1c9d000600280031c9e109400785f70bf2197c02986e11c8e01cc6a88465017e12bc44a889310f24704000407382f6003a02ec00f000600141f187230d1a1a1438d84790bbe175c9bb84bd0f7a03fc04b40578f8e328a02ac00f00061c8c34686850baa177c3de80dd0dfa035c04b400180024f446c6808102ca36f2029c5f90bee12e432f400f801e015c01b85d30d1a013c34a8049094900de4c4804f0096000c00287290bee1c6c08c8509020e00dc25e80731336059c029858507da54e45264053803a006c2fb866b0c86283a01bc10700062624027804d009600141f1805500ba1b6c29c84770626014c00280371ca636b40988e42820f04644c4804f009a012c00185f91cae37e471f82730c5101f6001800507c611e44c4804f0626012c029804d006e1ca408c8509133609cc039840b08c614e47228e3b02623682039c04f0096262439480030a1204644cd8167009a17e44fd81410a9637da02bd1c3001d015600187290a1201f2007c00301ba077c09d811f020e12e4001800507c61a148bf868d0e46174c3de80970d2a))) (q (q (ReplayFast.packedGroup 6 0x9ae12d8c1d16fa1f1c65892d126422f3c655830f09b62c7212dd3db0f8e50c46584229871216dc12d41eb83ee1b248aa88e683c709043b581f722e102f617f81eb25f202f2002d1170a9e13942cf94050e9e0d7c1b285a906aa00140f1800906c608a43e68b788453153c272859f280a1d3c1af83650b520d5400281e3001223ec11487cd191908a62a784e50b3e50143a7835f06ca16a41aa800503c6002411487cd154508a6272854f0b3e50143a7835f06ca16a41aa800503c61924a81867283c71eb434f849918c630547e48a9f190231e44f382af0e7e1e742f7823f03b2132c3b080dd086220741f4883510ce212491f9259067a0b1c165821f02aa2342002c35506c616a447d8365280a153c00287d903c608a41b7826b0f9e2eb2135c7cf287e2b6a114c7cf18ad001600481e3000a086e968811483c7343c62480ad19fe054c2da836f047e132c28984451975001600485ef0e76078c5c98b99000a2d920f1c73b0bde002410d950f00121ebc0f1805d1579086e620805d186d083663187cf1991078e5628009159104c638c872b0a19043e08789028233054c95e410f8f8e0832063c5a3161902f6087836b03d5024625c8025012247e4053c5510aa618aa048c091004a15f42d285a10b260d6405384c30982123c063835d079e0da439c87c70179029e05391f9004902f614687ab121a22e488a80bd186617f461340bd867208a2053c5d9069200942a883590b261694382863f04c2153c2e687a70afa1b640de91b724c2462ca2d84ff04364f0434383c3079e0aac1b4873902321eaa048c1e3004a01f42a985510bb218ac37a834906b20e941864025817a4b4404887a710ea024401285930b6216842d287d50f8e11da012d0f7012202f42e685d90b42009415e860d00de1b6413583930ab2053ca1182610e0a1b64930897f12e245cc3bc8304804b16842c985d90b9a024405e83a100de1b641c9946902620094813845f2836029c8f5439388822054a4542a3828a4d242ac926108822052131c70527ae098a098c3a101ae04c49f19474812302f4048953b0191024604880c884d701bc9a4947527c6117a048c4b9012211642f44091812202f2125c6d9094102460b985a10bb217342c985a50afa02448a681c681231b64a2d806f04961e9c0578027004602441ac947509c6498439c80d7240e0da41de93290ef21c148db8489043618fc34382e10f560aac08cc90d222a1f1c08c8bb90451092e1c991830262092c05740bd80fa02f42d085cd230e01bc2ec8508817b02f40f1c7c7110502f603e85cd04d614ac2d0806f0c1a02f42d285930f8e1f4c08a8d1d19e2332429c8d0a817b078c1a2834727be0a8c05e452b84d601f42ec85cd0b421f1c037852d0a5509ae1a4826a861b50d41e7426b8b4209ac03e85cd0bb2164c3e3860d0b4a0c3436b91870f860ef4280430d99be384c66b8359061909ae03e85930f8e15f42a485cd0bb201bc2d2826b0a5b461c284c60b060d09ae4b4835d04d514061988982827704ec64285b918e512963b3954e861b16d4186426b894a1404284838104d514262fb85b519ad14066138c3b0b6a41fc86b84ea84d71d0c1598e4d04d62b02252cbe517b62fb43a19506893f1cb4330448382e6071a23ecb21170232fca1d8aae88ef11dc638413b8b6e43aa06bc6530276035a19cc153067111de642852118cd0dc61b8856488b3164c2d0845908ee0d242d085a50b4e1ce42d887c71866054c25244778f8e337a22cc3590afa169406485cf0b62116436c945b06921f1c1468521184e00f45c04459819216942c985cf0db2516c2fa857d069211643e38229973a08a459944598f8e311221fc50917e5081e35987c10df901f6064807d097211da089d253087e054c614407d8b42169c23e807d02260d3c5d241138b4e11f403e85a119e6164c68f84c918121694665885701922ebc3a582ad061e1c545a1838b291a34c410388bd0225081e1878763055a13248e788a9092a0b94a618d2b03e6560468641138c2a233a03ec47d0b4e1684089807d2455044e03e847d0b4e044c3e78bc8822701f423e80c9040e15f42d385a5022616dc2be85a70b4a1402089c4b90bd216c408988c50ed200dc03f42078b4e11f403e85932515044e2648c6516ee1164467407d88fa164c2d085a50b4e15f41038cdd19462f8c22287690b6e127c5938483255a248448f91cf22be41ec262807d069e2e2a03ec38f065201f4089854319d5081e23e85930b4a169c2a0857d0b4e16942c980c908fa14dc10385b70a030d3c26487690a5a14048a288c10d9e06a493184b92652312a103c57d0b4e16942c980c908fa14dc1a282068a6f14dc2a0cbf317b21d74aa78af48a6f1da429b84c90b6e17ec5bf8b1f055a150495645fb8ed217ecaa78ae68bf7233c26484588a6f1da465b8b9b071e0c3c1568b310da617ec491892123ca473c194807d05ca566468b81f3295618fc32a85368bf71854890452d9182309223ec7c711060d643e385a10a5a16945f280c90bf6169c2be8b8d061e0ab4ac48b8d156e11f428781bd19cd18562d881468a5b17ec2d085a501921f1c1a4852c8c2312e42e08b3a8a5b384c22286ad0c2214b45de461181d614e461d835d06b217f65498b690a3206f462645fb8f8e220c2c987c70b42032466f896917ea) (ReplayFast.packedGroup 6 0xccc182839f017a007a054c0490096071a00dc1630576175c2e784b90962006c43787cb0349006e0a5805f0576018400e801b06c60d9408880a90311052e15d84b90296058c0b683ff029750140b187cf0f9a27a204bc16b12b1017e02f81a50576018400e806302960d5404b414b829615f424e405f829615f402f82a9093b0aec14581690bc90efe15d84b1077e12663e38162877f15f45188a030b8e0774acd8a3a8553058c15482ba80bf16f415d816300c2017c031806509f60d54154c4b902db1f443e58a628297052c15d85d702c61ebc0b681610092012c0a5856d011505b60a5806100be0124025806300ca13ec0b6834107b906960b187af0576250425c89e882db173c15d414b8092012c0b480b302da012c02480b302c6013c1df853f02960aa42dc81a502c616e40108049009601942d385a50b42264c1fd84f10a850efe02580490166176415d42a98096012405981630f5e169c8ed8a308517001415488630f59058e145832d02c60e761df83ff0faa0e721ffc9ed0fa627a21cec7d914c5058e0dd804f003a006c024804b0b8a503c246839502c50cb62e2927125a2442a154c06100ca174c273428b8576018400e802100c601941968a210932169c1b1916106ca0d7c4cb811107fe294441e895713e60764145849d066650941ce428b93e6255c02f806314d60aa414590550af63d0224ec5a700c2013402580632a720ccc38f896d09b9126624c83bf89720aea196c32d037627cc2fa87d9280a29aa196c5a105760efc2f2800503ca0cb21dfc3bf0b420aec2e9849d141213dc88b8a3f0b0629c4a02835f14d61f644f944f78092012c282449d897a16a424cc1e514d50efe3c683bf14e20d8ca0288fb06be0d94535835513e6255c145860a877f0aec3e9832d897229aa177c3bf03110aee15d84f705de0cb43ec87cd13e50cb653587cf13d10bbe17782bb06be298c27b87c714d50bbe27b835f03c9058e0b181c68577127433e82ef009e012419682bb2b52114c39c9181141228fc2d885ae85df127402f804f0092018c2a385f70bf616ac2fe82ef0db21c0c14f849906a6271a2d5c04f00921ad407f86d90b5517de2a3835f009e01244b982ef0db24604ad4945b0e06280c2218453129e09f451d86b104761e6c1968a71297e29641c588e4865b0aec2d8832c8a8f151c1af89b1057654ec2d8832d14e1151e2fd8547136255142fb45fd94b252fc2fb4547a80a1ad42a3801e8bf718542a385fd0bf61f3c2fe461592e60de44f6460b939e265c4ab825f14a117f64f9837912ed17ee1c88960803f0d8c00f85fb130227841aa836513724c9449b45fb86c6007c3e7835514a2265c1b289cf264a255a2fbc9ed0f9e29c22a3d4050d6a007c2a3449984fa1db402f806312e60a7c12086b90dfa18fc24c45ed84760dca27bc5c50575127627b804f009203fc17791812b5218fc229832d0bda501400f8547093917b619682bb0bda17142faca710faa27ca2f6c049009e1b641de881a8b5f17049298a32865b012402795a908a6110c8c086d905de03fc2d587c70f32280c51d87cf0eba27b4a2d8973129e1b4c956823b0d62248c48f832d06e617bc52c9329149916ae027804d00c60194a02801f0cca16ac31e454780c60194a5f8665101d13de02780490b62117a273d4cd0ab1007e1b1801f004245843a683650b5e517a26ec71513691366027804b09b2537c2a389c701d61dec4d841dd8a9e077220ac7c7263508ae3ea87c718e1085ea4e8217032e062c7f841718eee1b748b2929129d608ac220855302e2219403d92190936032c1304171882a4a448b2822b0eee1b74a758ca721d2154c947886509364fcc344817116721c7430e4415a522459411587770dba53ac95884e709ba154c20a411ba522459411581dd0236219427b454185662cf42a0924a81a71954a5b40a981a602a22f1c6d109171db40fb88e0820f041c5b7830f0915168e2df903e86971b4c8da41ed8f3e16bc90d834b0966038445b81ec878b054c26582b307020f122abc55722e91596232893a89db052c2768543a0763c8c0c98fbc84f703242f140c1818209ea245c10717810b76393898518cd0216042848b05b9127e3ec8c66816f02dc24f43f787ee40ca2a0c63f10f510be356842e81db03b48dd4539902a498229bc045218914b65ab8715171914ae2e6807c8a27161492d450986820c72033c06719bd138e68f8c99175e33cca6a8c5889b71ab42cb87aa898712e49d644a18eda126224eca09144228fc1418a5089331b440fb94b8891f045c19444778aae15543154459a642345205ac76f01690fa62da88b2874b23742e2800906710dae25c85c50bcd0ce603e85e4866f1f4c582431f80fa178a0eec04b247506160c281dc861b27643c7859c85330d7c3e78c5b280a1f34631426baaae013c14c4103820632bc135835f18b909ae12d87cf1961096e0818caf04b631741358c1d25a22f3c1b28aa7163a186411d9321195611d41a88b7c85571fa42f8868084d74b440818caf04d60d8c5be426b84b631741b78103195e195c1b288fb280a2a9c65488f11959096e081835f195d040e58e825b183a1f1c658826b27b6040c5e782b307020aac19b8867239e21a48c99569264232aa155c25b183a090458e4103893a1dd41cb85ed2a920ad418f93c90205)) (q (ReplayFast.packedGroup 6 0x1fb432684ac843b2e345c083ed099215fc0e188a10d5202fc946888b118e19420e1c63f171a1aa42bf83ed088a47944468b8f08d64a3410e80bf08560c7c041825125c6070a18fcb8d07da1aa4446928d088a15fc23580bf094e17fc4308991132a17bc3f783570d8e2eb48d987fb175e149c09bc4c90afe0fb427c813709e9076e3548b8d0afe0fb42228991132a233c1418907241222fc45e821d085a223444f846b251a13e405f81370fda20840e183572365070e0e1825103b50c76264823f055e0ebc19e886910d647943f390fd09e615a2178c7cd18cd0a66211856483bb1cf439f873b170d049e2e881dc824b08dc067402ba792485409381250b961434285802b00ee47b211cc02904722be43ea8363160d08e61ac802880c7171411c9270805300a457c80630fb22c12031c06315fa00a457c940505e1018e0318b0900522be43ec8b050dae1f54583829915fe152c18e8b0115be0c5c3b083651252169c5398b032a721aac0ec87170fe2153431f91f315f50c760318b0900522be433d82f18faa2c1a031c31d005300a42e2806316110aee0dd84bd0d6e1b5c867801b0e05018e3e382ba80530a6457f82f1005216d45804029863e445c14c81bb1a4e018c2c985e52b1a00a4a3c8145066615dc0c4835d08dd0cce06d80b2863f445c57e82bb0b0a567457d42f195be0d7c583831f16020bc457d90490e4a0cdc3e38bb716110bc61af8b0705e22b7c1af8b07063e2c04199857d24e50cce56f8bc715d60ab4187829915fe0d7c58381170d5a1cfc3b087d3160a36641b482e710aa1f943d5431f8f2e1cfc14c8aff09960c7c57d858320f61f1c45e8b09178e461c57592470b350c7e19b82f10dae36641de8b9e85e31f1c584429985322c1c1af82f1161256dc58287d915f10bc6178831d8f9e2be2178c29905770d7c5834299866e1f1cadb8b0885171c5c9fe426f8e8e430c27a425ba4ee159c222805281d31f3c63040d384820dca02bc0e90221014e02b8c5b0fb2014a02bc299194a015c02ec8dd04b5015e14c8ca51636014ca07932125a20da41ca8c9f179a306c322811705664c22029c05318b60d7c651826f00ae327c58d86d100a6316c650953b2b6e2f3464d838b022e503c1ca8c1b0566122c98484050c7e171425c853880a7328402e86d71636015c64f805318360db40698aa525a22f34188854081a7014c60d805d1636015c64f827f0b5a4b445e6405380ba328402b8c9f163623e45e680d3154a09fc11d847516f60d4402940d39942017447c8bcd0d72034c1a68b7a81a7328458d8057193e47f431f91ea80bb1f3c652405799420a2c02e8ca500ae1f3c62d405780ba32941af805680bb56dc36a8299194a1dc4069805d193a50b432a8ca310224cd202ec0d3053232943b882bb00ba0d7462d405d96f62f342f78c9b0e7e2edc02e820685770a64652877119361d845bd953b18b62c6c47c8c1b0f3a0abc9d88867092a132c5db820681a70a646528b7b154a0aec0698c9d163654ec62d87eb11f2306a069c6550d66034c2f9934527a50aee5528299194a1dc464d8b7b179a0aec62d8fa722220da41de8c1b2a8e568c64e42bba4be215442587d500d6328ca168c9c85330a6402b403b8daa130401d428b85160d8c651428ba64209be3e38ca4840f081c66d82a90fa63372103c2a904de0aa466e828b0faa31a4a9d8bdd06b2081a154c35f18d20d945588363170a0a2c615836f287e24a466c426f84de337a145c355069233743ea8c6884df1f1c66e420798560b64103837719bd081e5c28cdd040e0a2c558930d10ce473c13795b7091e3332145c7d32b12336a137c7d319b5081e1bf8b228237105c2e08171023614fa0b8c5c1082e05c20f2d475276a1384ad2401b803611da0eec01b0a5506f600d831e834b006c19c416d80360e92048c01b0121058e00d82068297006c2fc40a78036029a03ec01b00f9009600d80248073006c01c413f80361f02082c01b04dd033e00d813e817b006c0de40a98036146a006c01b0019025600d86ea80f7006c9fd406580361b8a031c01b0d75018600d867880bf006c331404f8036033a026c01b0c6d012e00d80948093006c8be402f803618d2010c01b005d007e00d807a803b065c77c401b82c600743e4801b003e007415d84b1097201340b1896f13fe0e442c185168037007c00e82bb096212e400d81bb02c601240258151020a173c3e4831d0b0627fa00fc01d02c61f2400e82bb096212e400d81bb0092012c4ff8a370b2616f488b80b30b0a285200ec04f02c625cc369801f009a1d9c00d83910f6e247c02f89c72202248c15d84b914c612c450186a30376007403080210092012c032841d1476164c2de911701660fec50c855909d9017e1a4801a809b00740278a3102c60aec25c804c809f0d7c00d404d8f9228b200fc01b003a058c15d801f0b6612e4516835f0f9228c200fc1630b7216c400d81bb003a01240258a230b2602cc1af83be803b1264027804b0b8214fc00d81630f5e0aec024801d037607742ec828b1432079451d8a63097a280c2bf80b2803b1264027804b0b8214fc15d81dd0bb20a2c26c8a188037006c02f82bb003a1774054401d857612c400d814b00be018400e839d06c6044417882bb06c6218c0a581630f5e0184026804b00c64ddc1aa87170e3e) (q (ReplayFast.packedGroup 6 0x4c30181c303a6180401a8003049e17fc45c803d088a038c50f8101037e160c0ea882720f624540aa8157099a0732080c0e3143e070c0038003002600f488a860303a6180401a82af049e1d242ff85ef0f360714080881d099a133c2b0855d037e111415781d5067a245412281cd911a1f84235846d0ffa02fc04c4101943e111445c870d037e160c0ea8569122a05540ab888d08d611b421580bf02024e4a0e2c0e3143e070c0038003002600f422288b90c06074c3008035055e093c3a485ff0bde1e6c26581bf103a160c0ea851f0ad224541ea815502ae22343f0846b08da1ff405f939282031ff443987e107aa189420640e38386001c0098003007a22e4a89403d86ca329430081cc802700f41208b21038a22e401e8243048a19fc33881c3055e001c3a485ff0202287c50d81bf0b06075448a891323ca213430482cb058e0f9409a801301c6037c2b4401380264e6a080c5ef0f3613241f6857f103a1e0c137403d8bfe00f42648053020224340fa4101807a132402986a9088a286c50f84cf099a070c15780070e9217fc2f7879b222a238c0df858323f61eac19e891302ae213428382cb044604d408088031052191c3fa862305b609d40ff403d83860abc3a485ef0f36071401e881c838b000c0e185ff119a24340e28b8f03eb06fc0eac58309b50716652809b06ca332a04dc2af244500f60e18003007a22e43ad80070bfe17bc3cd84450d52238c310809b2a2606fe0ea8cf281371aa43cd85ef088a238c36381c311720abc003863f0e9217fc2c184db0ad206fc48a891302aa055c8f2884d171e182416582c7143e33b41f28135020218ec40181f3038a191a01ec55b194a0d9466586a729f600f2018c1f50fe9000e00381c30e9217fc2f7879b0062060c2648003140e28145578c270d560764157823f0c9e07e491f925904ae08840ed8067013603f43fe82cb075e20b4427884902aa479488a881d0c124c341f387e10fea0b8c13681f483f30abc0ec84c90e9207e20edc23f055e076435584c90e9247843fe81db04ae07e641a884d08621e1416341f58c4e07fa0edc0670135020611f82af03b21aac3a483af0f66055c04d40678102111c18e40038bfe00c40c184c9000e070c22286a907da15fc03381d90a3207f4904800311aa16c42a4888f08d6203462c82af0f26217a033c5ff0062060c2bf83ed0d52111400381c30e9225444aa81db00ce2b720edc0070c7e192456d86b523d500c60ed83490061076e0ed834918cd076e0ed83551995076e55781c3194a17fc2c09267122a20dc23e4031838600c455b835518e233cc2c19267122a20dca1d8b288063070c0188aa30a320d5464c4031800e070c018895112aa021c1aa8adc810f15fc1f686a9088a1d24033c7ab085e245448991e5111a227c5c7846d281a04dc0eb8081085602fc8eb4031838614640fe88d7107250ec1aa8b42800f001c01881c300ce23344ec8aaf06ca1f4c6654067800e329401881c3010e309c0338ccb0b02014455783472ab1021e88a82af010d073666580fb8b0200f2043d2831641019e1af849e802316d42b5400780ce0a0c2da879b038600c403384c909fa0a0c2bf82670e92111404380bf08520f2c46688b92912235445184f9026e0fb407d8081114a152425385b10f8a1a84370827b039a4e4c3fe87f910e6544c0ed800700220f548f0840d28061b240fa824683b707e415886470fb2076a0fcc7490bde1dfc40e41cd80ce0fb42bf84c903860f2c46a88a304ce00c43a48445010e129c3708549050616c413d87d903b6076412788cd0f3617bc1d684f901f613f445c9489010204dc46b8839114a10a43e285ff039a094438782b1047a3ebc10e81f9105e0992128c7490bde0f4c3c3881c847b129c370827b0fb2076c0ec824f0bfe0ac411e821d841e07c410e423d817e1f8c3f687df110210341ea41db837627c2033c0310bfe07543e98cf28063070c3a4803100a61aa40ed8cf30b06014411e80530b061eac4868ab700a6160c2ad835300cd08f62c1805106ba2ada0edc0310bfe07561aa8365030500c60188cc9038607540e18ccb0b0201445579589263507561b2835f06aa2abc613817918cd014687292668063070c1e588d5114613f42bf84c90e9204dc46389130506099c2228087094e10a42a485b1017e00c402881d524ce2f5c53791b283ab0f2c27e88cd117252242bf84c90e92099c2228087085202fc0ea405183860f2c27e88cd117252242bf84c904ce11143a48087085202fc02881d5a726200444c84ac80a31e6c2f784c9088a0fb435484fd0506070c3a4857f010e0f2c46688d504ce10a445188b92912020427c80fb03ae083c2d880bf006217fc12781f1095a224402888e30d8e0f6418c94e303a90146107824f03e2014411e864729c60f44200831903ab402c82d9067037606dc9e341c38bfe2e044ca8991171a11141f6857f10c213240ed85b1038613f41e58267010e02fc46688d50a9210a425388b91146522427c81370102537440488850ffe45ec04c820f049e07540f884ad043b093c10786e1050e09ec0dd91a120b24c5482a41c397021aa42228b8d0afe0fb410e846b1116231c26481c31142194210ecb8d1702070c45f9489114213e42ff8861026e53744048885100a0fb4264857f09ea10b44c88995043a) (ReplayFast.packedGroup 6 0xa4e96880138fb21f34137801306ca2a8a009c2f10f9a1f645bc801304de1b842d39161191a56e441188cd063232141aa8c1929b20a4a18cc5ef16f21a8c3cd844506aa306411f825f0dca238a178c36304dd004e137836304de0d943ec87cd0dc2169c8b0831905e22de45518c8d210a16a41aa80130e3a3064642908f02a20a4a18cc3550cf6169c8b08365182642145b58c5f152a302c6308153052509be3e9826e862b16d43b78797078a1ea4008430d8b8a0e6c938426f8dc221d446e86e110ea4b443708875062a0c34370887504de1f640f38bc9162e16d499085c502da3244959864503ee3f4caaf8f92862b0324939426f8fb209ba186c6e1128a547a181d0291e2a066c86c42eb8d5a1ce428e87aa85c7106c3be40ed81da4ea40d241ef8ef60dd2008c2b30702132c88c8011099652d2041c70701063fb40c68f0e834306847f69499203d0316062819303dd0b860d38ee71fe2066c7eb41a7834e3bdc0c88f12834f06340d390248347068c0d38edc85bf4f240c442db8d261a0c4c642cb85a60b3417042c787220b7a084c10916310aee1c783891765075611f82af0bde1e640ea87f6856302b401e8ac8832f065c73a42a998420aa2152c381091d0a4e1578823051308fcaa641bd8bde0fb422286a9047e13243ce81fd03b2037446692090f6a238a069c28917f2034c5f381bd2b6e2ff2069c28917f206f45fe80d317f61ad4152916a81a70a245fc81bd17fa1b5c1498bdf01a62fbc98c872517222f4c2c282b10faa2f12158c28917f206f45fe86d726321c945c88bd30d5a16fc3e18369072a2bc45da801706b22d3a069c29317be0a245fc81bd17fa1e842da82a501c22f4c35688cf0faa22fc0698bc4854b06f42e28bfc852706f45fe87d5178a0a4c5e986ad222e2fbc62888bf0b8a034e1448bf92672461c5da8bf701a62bc2149c28905762fe2144c2890fa62fea144c35f0fb22f120dec7c717f60d7c3e78bc48257170408d841702e24fc422f93050379010e0958042850f01f42f542858476128213dc4b904eb17ac08f85e884df102c63d40cd8f4a0334047426d845a4ad2021c043006623da133c4d1238a0c0c92840558b7a0154132d32f0b7a114c2c786bd22fe12c423f939927e9095e8d692b527121ae415342519a3a00f4694424fa59232143ea8d1e827b3bbc0d68f72826b04f409a8f60848f16142c18206848b142c26a936084871f34a73423d8ae22e92111c3bd1b31075e0eb8c98844310544844003800632fa05dc0430175021604284671cc639e40c98e8e843b52841fd84370bc107fe082957e83f3508443a41db83b631cc0fc835f19f107e63e38cfa83eb104410080ce83e300942f341db8f9e33ea0e6c4cb05d5047e2e281e303b617442e680c90b26169c2d285a10b62332c68f8cf31932233c45e87e71192245c39e85c1023e343448387611a564ebc31f8795076a0eac18b902d039a0d3c1d041e38ba2170401241db83b6164c2d392c883b71d742e085d1004a169c2d081e303b63354aa78b2c83b7078c0ed857d0b62132c83d87e7124a0dec2e085d1004a169c46d41e38b82174401285a70b4a23120edc5d10b4e16942d085c103af009463d8c6518de129458b41d5918e213418641d3a62a545438241cd971a2ebc2898b80811f1b6404741c989be0f8201ac4e5006907161c581e282db4b440b641c3839207c20dfcd2b007a347a0cccb7f184a089458f418f97760e1457a417982f214a45b4417987120e4411c415787160e0411c4155801a012c2f04067821e082c1c2839100cd04de2928598820333946188b8b04be2ad207ec3c30935038e0a48562813717542ef9212801f45ec89b8809001d026606485e4810f10dc9b093ef07f5012611a804881071c1c0c781991dcd001e0038ce681030a4c88f91d8807b17fc00180130d6e12f42d28449295e45fc45b93992b5100c625986d90d6e0a947c840138062202c0188013007a21d41a480678fa6316201ec01318ae0d2464b4031802600c41af90ae80631f641aa8c568027001c0188013175a2de41af86a10bfe21845d785810f56243488a929515d1004e0098007099217fc43085ef0f360abc01e8adb0c5a019c699858100a2143c04d87851039019e01e803106be325a01ec2af0062004c01e835f154608fc411953f119900f600186a10bfe001c430803d01f62b7201ec2af08b608fca9f823f03b21a8415788cd1066212491187db13b249641658a6f0c96193407e81da8063000c00380130fb217fc430845b175a2b6c3168a6914ca1aaca6481790fd608fc15784c90bde1e6c1428289007a217c2ce83eb07ce213c42481db106e445440e80fd129a463419e808100ce05543fe882d00621f8201ec289050a05e435583a9062a4c340ed886907d65002003c0070bfe060c009d4370005001e1aa8cf3069208aa001c0350006004c619800706aa33cc31f86490c8633c467694850daa204201ac00306a6000c1b280350026093c00381c3139227340438c58806b004c0018353184d004e001800703861d242ad80130c0200f44868035194a0d9466594fb0f5500d601e890d1136222400380130c06070c0eb8601006a0abc001824f0e9217fc22281d5037e13242bf928d026e13d423580bf085a038c3f691c127260264041942a81c70d94537403d800e))))) (q (q (q (ReplayFast.packedGroup 6 0x24a4a0283550026315c1b7815a812f0d541b280970e9e0d8c010892902be060c1af81548307057c0c1801306be12e460a41838026060c0af835f012e1d3c1b1802112521d740c284b91259061626484b919122dd406e84b105ad060e0af835f0f9a12e454f415f8972025c3a783630042156c494815e812f24a41b180970b4e54e4010855b02be025c2d3953906c600844948183000e0d7c212418392520d8c04b85a70f5a1b0ca9c90850042156c264801304a21d741aa835f05ae322460a8b7501ba2a7a0afc7cf00260942014c03d0051025e84285a71252001404b82450a19025e00285a702ee179424885a706aa05dc0b5835f000a025c2f2415b975a2b6c694943f18ad025e2e093c9012d055601e8c8c8193054c2db88bb233a096a010c355004205541b28363125203243e78b9d15925494622415586be0d8c01083651252321463f8a9b16e20d540c28c0e80432dcc01040e58bce17841308815029a055204bc3a1007d01561628e9a804300840b4859129ad00862c894d7004216f402a406d80b2455c85f40558b22179c00980db0b220154a218097043a0d54494835f074203943e782d70605016e0098c968043164401094d68053004c694402182a207041b2836306aa24a404b818306be00840148b7918322a8c157828903f900a60e0836506c60d544948097030600840ad815f02a2016c5498b6903fa235c41c943b0051016e494818307da0d7c0368a7f00b60dbc20992a310d247941e5930b22a218fc3168ad70d6a1b5410086fd0dfe52a402f406da99e08fc296833b10d247941e5863f04d653da010c15b02be05441b2836306aa24a404b8183015a24a4626835f191a16441b18ba3055e01b4433836f0f3a2184203841303a2442438e84c509be1eb494380210d160afc69241c186ca16441b183551252025c1af81c1191a31345d18cbf06de1b04226897902a205bc209844b002618b20e0c3650b220d8c1aa8929012e060c0e08b810d8211344bc816f0896004c5d640978b2200143a780970b2907061aa836506be16440e08c6718322a8c360932f089a0abc11f8c7d12f2131c3b08151086255820e0c4e503820d541af81d305ba50fc61341d386aa164449486c1089a25e40b7844b09020f8c87e88d710a207643ec932d18ad07061aa83650b222abc54986c1265e11341b78ac112f21d8426381510862548a0c2c3712649046e2dc85b703b5040694f82de80ab445c02a40c9819250140098d0e81930aa43e780d325a2344a034c5a1023601a42d8811f0ba217342e780c90b4a169c2c983590e0a18fc1a485c103c619dc8db86b30202310c5cd8ac712563442080c1dd10ae06fc0808185050630945bf825f155906162648cbd1a022e8462588cf0ece152c15788bd1c12472a0bec22b0405051e11b84e8827f4b3436c945880d301a42d0811b02fa070409f81bb030a051a09fc5930b4e169409f85db0bb200940b3826303ad04fe2c985a70b4a08840e98025027e1f5409d41d38b4a169c110859302ce04fc13d41c18b26169c08d824f0b4e164c0be811b00d206ec0488cf902ce1684103854b214e06162ec8173054607020bec5930b4e1694034811b0b4212e436c88b1236e1c141309459259a1acc9f992612316103c4b893c1046205f40c2824e82fb169c2d2817d030a08842db90a31d4e119484e418583762cec9a48173038105f62c985a70b4a05f40dd8359012206fa0bec22102fa1f541018add037e54240c282b718b105f64568c8d007a0ad40c2413f8b4a17740db81b902fa1c148518ea7027e11940e9909c840731bc3e78cf280d3046c03441ef8692315a0f2c1e503de08bc68f41ef8f9209620f2cd1d107e346a08dc5a1023603220d4c01305c5046e08d811f2a76049a08dd5b7230e243c08d877502fe01f208dc5d90c1a1402087c5bf178d019e1c4947080c30e240a9833e80270bc400987cd06be1f4c0338d1f103e1f3417887d300260d7c03082d900ce347c88b896480cf004c3e6835f0fa60bc418f80130f9a0d7c03082d905e20cd44b282b302a6156c3e985312506559c43381a9194e22a468682e709d5018617880130f9a0d7c3e9831f05e2004c1af83350486004c3e6835f0fa60bc462c80611a3e07946988c090dc2043c08d8d0d0ec20c62030d1170f9a0bc43e9801306be30240f28d310b2609e403385bb08ba07bc030869b0d22122410182bf0c1e493213cc7331859019e00987cd06be1f4c1788c0906921b84087806703ca34c41ac81370e7a1de46868761098e0d7462c82410d9a2ebc1578add050253d441d88ef22a609e40f9863f277d09e636686a5050209e437780ab094e16f429d41e585e21f4c00987cd06be079418fc34918b1079618f80130dc2191430f8453222e16f40dd85931a4e11742f28577096a12ec0f2860d204e199c219431f80261f341af82f10dc2043c3af87d31a3e054c18f8d0d0632090e121835900250c7e00986e10b820c7c199c1bb01310c7e2e087cd05e2004c1af87d31a3e0cd43708067021e153c09b873d0e161d54665431d8376311a173c11707020acc3b1879d0f221e24173801110aa571459843198e7e0abc1f442f180260a4e0dd816c84df05dc0bf850c802709bc1aa826f0fb20bc4009829312520cac28886e11b360e6c004919b0cbe077c0ab83851761) (ReplayFast.packedGroup 6 0x21a083c3ef034604f2072c8bb07120462070c4b90255036e2d881f081370eac103407182ae063a004cfc30eb61dcc3b8877501c2503c1b487bb072a026c0d285490012274c038811501b60a04121826304a2045c0fb83110b9213aa06dc107022901c6a0787750ee61eec04d81a5242a0e543b8834f02fa0cac1d682171eb2506406d902700e2140204dc1a9281e1eec3dc87710ee606e40ff817f0bc203940f5911d013507fe25c81a883d712e418385e08353503c1a087750ee64acca0783950f7603843ba877100260454a488117020e0944140824304c616d40fb83111f2647d47d6410780261e5c3ea8739128a323c58a84cb04e60ab41a78b7481ab03541a982a1053e08d4108816906850386a1880e10ee60d4c0ee87d515310386a1887750ee21dcc0708bc118ee2c3c11d838b03d631e436b834f1782041c5b782ad04ba06a41f8863f04fa4f2c63a40e18ee6079c3ea87750ee21dcc1a382c706ca0cdc13f82850c7e190c9d781d481571e942e080e080c7018c61387c703fd018e1ef8c0b07b254ec5d980630b8a4c84a0784b90d661ae4a0d859b06d208e460f8a8b015608ec2c643df8faa07fa1ecc01318450f562d08188867f1f1c3ae831f044a0cfa1e8c7c704450f2e0dd809081d303a416243c59f8a186c7dd43c380260f7c12841e7802606b663c87d503cd00760d6801c850f06ec14340c789ca031a168c441029e007a01fc16f007d0b2e3d182d1059615bc0c441a98da21db4a2a4003800606a20f2c00303c9093e001824e83cf000c0f3423d800608f2110c003044107e600181f8837f000c0df4137800604da0ccc0030331063e001818e877f000c3be43af8006138a1d6c00312cd050600181408757000c21f43a98006495a113c003044d059e0018166874b000c46d439d8006121217ac00305e90dfe00184fe86f7000c3ab43778006251a1bac00311890dc60018ba486db000c23d40a18006028203fc00300fd050e001814286cf000c4934365800651921b1c00324690d7e001885686af000c6454355800634aa1a8c00315410d360018bc8868f000c5f5433f80062cc219dc003162d0ce60018ae6866f000c5964335800630e2196c00316cd0c7e0018c428633000c67c43038006345a178c00317550ba60018cf285cf000c59342e38006324216fc00318110b760018c1685af000c5a142c78006341a162c0031a190afe0018c7a856f000c62c42a9800634c2149c0031a110a260018c048503000c59f427b8006326213cc003199509ae0018d3284c7000c64a425f80062b7212dc00318a909660018d1e84a3000c68d42458006320a121c0031a5908c60018366845f000c5d7422b80062e52111c003173508760018a7c8433000c663420d80062c7a101c003196d08060018b7e83ff000c61241fd800629e20f6c003158d07760018abe83b7000c54841d9800634420ebc003174107560018d0083a7000c62541d18006348a0e0c00319dd06f60018c6e8357000c66a419780062e2a0c8c00318610616001848882bb05740c28191032d0616741818b1d15060e001887482b3000c3ea8c5481df087c10c9060818f031c0778b73030503be0758013022a031c263876101d603ba063c7d501d61d843a184c7002604540ac892f0b6a1184063415982b203ac3b0818482b31f1c3b0891d0b6a05620c2c4c70b8a1b5c3a18d9904460da45cf890b0b0a16045e840ef8b7e461c3a18bb7291e36643928369121619b42be85850b4615cc5778bd502a2110c9bf4011800607040778011037a03ac5aa81ab030a171425c81f10faa06ec42c41c1802206f4075801316a506f60de801316c906f60778b5f037a16d45b98948837b06ac0c28b4501de2d7c08b80110f42541445588af232621740de8949227e2d6c2e280e0837b2d143b18bb70ee2252c0ab8239244a07dc3c782e881df06ac46e8184802306ac0c288dd035606145c1800301422e2c3cb8b4916ba1d8c0088207022e0e0415985bf230e2b8c4a582410da207dc2f180ef080a02ac24641ab800606ac3e38b668357000c3e38900830b2da45ab80eb1719060e001801312c502a62f280a90bcd057e28483dc82b7000c0ad8a890f8e2a1a0adc003150e056c54081bb02be2a14adb817d804a0daa0afc15b05262a020adc0030faa2a1a0aac00302f90426001880a81d3000c08b8c08807b00f45d140dd8d6217b2062c9d901a5025e30b861d0cb651f2033c2c7021100a636a801f0cb207fa010c0c51efa3bdc0d5901e80070cb40014007a782261c33240058eea170a001c00500060d8c010892906ca001c1af83550052019c54b8c6b16da014ca198c0d088a4c943d881d480cf24a41b2835f00420d8c001800700520d542db8067119e230c8cb88bb24c63042033cc0b01d22dac54a87272649016e0a2852f020100a6494802106c6025c0018005000e0d7c0f6835500260d940ee879b16ea322454f8c6d182a1d742f786ab09920abc99281bd047e03743d8820d26460f8c36084431b49001e3e78002800b000c3e78355012e167c00285e10b62450436185eb0b521d3ca0280030042004c003835f02ee083460a850d088a08fc2628066800f0d7c54f400386c60084494835f00060554a02805a80070d54010836302b624a401e8c4d1746001ca6a802903da000a0adc36506c6)) (q (ReplayFast.packedGroup 6 0xe0459588d910d2219c8c991cf264255a4682402191ba000a00bc00311ba006c0f387d5002e002460a4017800a006c00183150435000e0c18003069202a2001c01b000a00b42c1809f000602c41ae809921e2005c021823f06b2029c01082af0c0e49ea040c3b10101040e36c839280430084316401d835e007200bc021002d03ee3d7811a81e70ef412b40eb877a09b2063c3bd21e502de1c8834a816b0ef48d640b1804233c2054c02118ad029e0108bac813f0084664409980422b6a04bc4570391024e2908112806f15fc01b408182720202029c3bd074100b60218021000a006c0298d0b030600b43d5890d117207a40a981ee80a7060c010800319e2153c0dd80988087008400d86ad0d4e005a016c7390035005e0018cf1199243c46944005802e00b467b800505b2010c0da8c41165e071422c4043805a006c1e19431128900b688b8017000a0b64001820719a600b40b28c2f0b7e461c67481c512b500b6016801b00061512016c003286204da00bd58b002e237468e40178f5e562c1e14005800a2fc400b927d0785005e0028bf125a20792002d117000a000c5f08017000600b46784017800624b2002c115222e043c09b80038006008400b40038012000c2728877000a3f0a001c003281e010c004805318f230dc1cb80eb0229014e0048003003616043a184e525a2171408a8409227e02d43aa8062800713941d380090005005e0848c9706b2006c00b8d1d175a025c0f74017903e060c1ac8c570086342c26384e5175a082c00b8cc9168223cc43387610862099469440178036161435680171681010e02983a70085014e029835900a6237400d80932512006c46e80970f8e07ba04bc15301f60abc338866f067a4674a36409380a623740108d1d175a0d249978c570416332400d85850d5a07ec00b8151220e2cba029c8dd192e00863e3801b8126014c00d8117068a060a00dc0930042094400d825b012e027c135875d05021b4c4364053803623740c183490126006c04f826b0eba014c178825b055e008412881530f020a02050c5a52889024e144801b0ec6024c13585c1071e025c199801b0b82014c01082510a9e05c40e08227228a1d5410c40978306024e46e801a80a70084128801b0b6e23741354021ab16006e00d828900424b44135402d8eea5482010c7af0306006c144802124fa09aa010c2930b720084016403f89a65692016c2f105020a4c1a4825b0ece0892010c2c30299006e16c8021003609aa010c2d907520e3c14985b90ede0a049568921239e123c1a782f080370454149940f06d20024990825b077e090c88b82510b6a07340fb82808003008400086b700360a740dd84bd063a16942f5844f015e1adc36c956d288245fc24983d70caa5202008c02502cd000600d8297077a06ec1ac8349281e0004008802116e600fc2d880932572025c0298063056e00b462240538482014c13c82e904b20e1487a4053851a028402980fb197102860168385040e161400b409785ae2ccc0168b20812706ec1de801b069200040088021007e16c45b983590f8e006c049823900c60644281831e81270db400d82970eba06641128147067e50bc173403f897217a415180d6805b494c2908cd68043029c3084011877a503c1a48359078e06ec00880a702f2077c37d91f880230d6400d80a1077a503c0088b73004200b43e385b5172d00b63e38b9724a62e02010c3d1173900461a4835900360ef4a078367045e065c115832d04021b4c1c3891116e6088a000c0210df606ec0b985e728320d641a4882b014e0ef4a07801b052e0004054803f0021000601086fb037605cc2f38359069220ac22086f70de20f1c14d802d077a006c14b821305fe0a2c0499345225e0c0400080970cca18c407940a986920ef4a0780b680230044031805302060e7415780c6805b05149de80a8804305cc41580a7276a50641e383bd037600843c780b10249006e14b829b0376006c85484bd0b421bec37c86f300be1794085816b06b20d242ab8131090e024c19181c3005a0932085c29b0376006c854805f0de61be425e82970b42042c1ea8131077506a63b38346806b335c67d80351a0502662e080988097012c2c441a3a81e0df41bc87d505ad068625c8a8e831f1f5416f417d84a641920acc58300a105361ac82f0828f087411281fc824b06ec092941903421e3c1fb412592661e3c010404f82ae0f12017c887218100560dd8015029a00bc1b09184805f013c01781f8809f00542ed85df0882003411b81e1028e013c16882cf059a135c16d93630a6a0954334877923461afc134869906120f6a017c01506c24b4419540158bbe00542a8802f019e08dc382804391ba060a00ac12506560b0c7e6820f029a54042ac85df290605f40a3818f02ee17542ed834f002a4acc1cf95d50e4a05ec0b485750086056460a4043808632043ea82508087054c02185b50359010e7fe90071eea3cdc74580bf0856010a092c18f05e617548088183079a07e41988124831f0f34a07818f046e07e20c7c18f0662033a0c7d40f030505f60a3870482af0a4423484631cfd04f63ea825e810b02143ea87cf056d021616e87c7183100fe04294a70abe00fa042c05b010a0f72095d379236e12e4017811987e609d208bc399281d000e9688002810f12dc711402d805a) (q (ReplayFast.packedGroup 6 0x4c0e4404d802600ec04f804d009318342ef85d5019e004c081401d8c1a004c04f801d0baa040c067401d80ee007408f8049281e067c037824f02aa00342c083dd204e0e0a03bc01d0026027ca07804d83e200340aa4049803a004c04f806f0c1a05149da88f502424f242ac8023087211041218013023e07a405c814c803b00540dd81a4801b004c2a4803b033e093c0268009001a022c02e8906801b00340268009033e004c01d824f013e01bc306810b002a02a40b281470882017402487a506a60d3c124838d005a086ca3e806d0b9a00ba006c04d0012067c009803b049e027c037860d0216152402e8907011602a40b2815302c6051c220800d028a01dc2e682f901e6007406b40778026042c04f806f0076067c1278549009a002402e89070116058c054814700ee0d4ca54408b86ae1f3c1aa4077833e004c01d824f0a920134004805d120e15fc04f806f02160214048808b00ee07fc0b181d104520d52045c0130076021430680150ab2033c0a2808b001201b400583b5019209ea045d39901150246306843901c6542ca5080cf0432009c21d818e809b004c03785a502ea00c2024c085031a0dec0738370802b004c9eb80150bb2010c000806f07e60d847c340398d0e1a3c02440158026053c00a81eb0ab10056009814f002a4f5c2a48001007208440fd8091039600242ac83f30076179c21c82d3069e05542d8800b03be0214026824f088a233c483857f1186465c39e829501f206241b08151036202b4027819511d101360a785590872004c00083f3268e08cc00a87a3012e0b2c3928157009a15e207fc1fb042207bc96680fe8123004c9eb8091024f04240a6409181a200047c3406384be09fc16b405f82164b34aca821280bb067c0b340098012049c0cd82788013017400483a70441017601d87d70013002402e81bb00be05b401d405f824e017c1ac8b8080bf018c0098091024e000415781bb06ba2abc02f81af06d24c9465f814b8152051a02fc12706ba2abc000830b064e0c9402f80430c7e0f4c0a58cbe812306ec00980910e8a018c09381c110fa073c1ae8aae839f049c5ed830f055e568c9868cbf10ce1d4c42691cf05920ca407c91d30b1501760938c6700ba4b445df405d8012018c0cf8c5f024e319c18a805c8013049c1a4800918cd050e04f8042824f1f1c1ba819f040616dc3ae834906b2018c0a18201055e1e0410640998132010c054931680fb01f40938fa9042d072e058847e838f027c11341c180c60aec42341b18bce4ef413a40dd81ba2452069c31b01a506be00083ce834b00141e7413d827a2a8a0d1c473104a010a0cfc013038106761d1801da83200720cdc013007506360c687cf0f8e0d3201dc009007504c67d58f11033e3fba01dc1310376171401d41318b8a04c40d2819b029206bca07839b000207ac2ac85a1047d066e098940f03360e6c0d78131034a48540e39187281e00049cc83d505de18342ec8236833705cc11f403b82620c3200ec01d0075063e0c484a9294d023e084808e831b063c45641318eea04c20abc4e9230a0b3c15c83b305ee073a020c013013d0076020801d1da6066c7bf403b80761b7a033d40f0346019a06cc0d9236612aa09cc0130212051a096c427074900ee14784208053042401d8028808300740ce81b11d95003e0078e651d6e107c24b8750801f3aec0968eb7018601040c681931d0e055c4d593b527924afc17d8eb9039639b40368e9f085213bc10a800e825b04e4096806d257e055a0adc60502b6064c78f84691e49056e0ab8fc4818b03140ad4021800204da001c021000506860d08002825704ac00140e181c2000a000c001000502ae055800284af0f2c0014255a7de000a043c087000500a60148002827f04fc00140cd819a000a0fac1f50005094eac48002811f023c00142118422000a01dc03b000500c6018800284a3201c001424d8986000a125c97d0005090e29c8002847f0dac00140918122000a0b1c1630005052e0a58002846f140400142278496000a081c1030005089649e800284370fd4001421992fe000a109c8b10005082e319800283ff104400140ff81fe000a0fed3f9000507ee40a800283f30f0400141f784c2000a0f7c3b700050416082800283d70cc400141e9a436000a0f3c759000502f605e800283cb09c400141e1aa4e000a0efd5430005073690c80028393475400141c5aada000a0e1cb9f000507065b98002836b0fe40014095812a000a03dc07b000506beadb8002835b112c0014199a956000a0c1d4ff000505e6a09800282eb45bc001405f80be000a0b8d45b000505969d7800282a74ca4001414da3d6000a0a3d1b7000504de7c880028263243c00141258caa000a08dc65d0005045e32d8002822b1be400141138dee000a087c6f30005042e36c800282131ae400140b18d6e000a054c6b30005029e25e8002813f12e400140998e06000a024c6fd0005010e3828002805b0eb401687c712bd00b6004830c804312e40db81b90db2058c010817512f9008636c8163009205d407f401b8c2644741fe4017915a1f1c15f40058002004c001c003002e50c400b8003000a006c93e811500420c5411c801b0e7200840028003002e49f408a831509961e6c990859b04e60d649184021800a000c00b802124fa045461b81530566) (ReplayFast.packedGroup 6 0x12448a87630075012e009819f0afa160c0d080c080931ab43a287ab05d62454187803ba3ca0312012c7d50f8e052200bc7d5002d001e009819f0252027c08582c3000e09f40008113046a012401285c101c21dec095809500124fcc07b803b04ea179c22085530afa012c04481050886115422f806526920c1410481f306d2015c0aa816d0f8e1f5409e810702060374899405780561f3c015836306760d44171823b04ee1ac4155403b8026000408985c1046a033c29e82a7010d0096009800700020094009800700021f1c01d40498026027c2d09563004a00d401dc7d501dd00d600985a1013e558c3e3802580561f3c15f40078026027c085863f0272001c2d081c3028e558c0548025005607740ea89d9119a44543e79551057e0d2419a40258026168404f95630012067c01287c701820564024402583aa1f1c01d40078586015c00982bd0692067c04f810b0c7e079c0a381f7001202a401280350b8203840c28007093500d60ad8062804b004c054834903ce067c04f802504ea05fc12687c70069009600980a9057a027c08580250baa07d424d8185000e0032012c0130f4a00940d0800c804b004c04f810b03c600941bf80fc80af004c09c809f0216070c0a381f7002602a4004819f0c7e0b0c02b803501f6018c2cb8093040e225c67a406383560754141831880af004c05486870012067c04f810b0c7e0b0c2e080e10ef6061402f941b093610d48b98665278201d402b80070582464403982ff01e20bbc0dd857d02e600ac03b80c903da0764031830280ef00ac0c8831f03a6061c14140738026027c2e085330bc205fc2f44007802610d43bd80a90d0e0c4c003407181a600aa037c0c701ea3e1c15e896c80d7004c2d28178807f004c085402b802601bc01f815100e202e41a7832b00d61d4c0598081062202a401584d10b42153c8e9826f04ce17ac0b580cd064100ae009803f00de054403880b9069e0cac03580b301020c440da85a101d200ac1b280f51f4501c601f806f02a202cc1a7813e80df004c000814b00d701ac1ae806b06a600fc0a8406b807e01ac037834f02a101be1ac806b80e602640868013007e02cc3b1806f061e0ab403b806b07a6212431f864310a602440cc81f305ca01c401f814e80e700fc059806f00ee0434035884910a601cc92f814880e700fc059807700de01ac424885306920a9404b403f814201bc39f809d01321d840cf8073007e025c15783e90159028604e8099033e01cc265805d014202e41ac8081007e025c1b78117001223ac12080ac822f004c2d081c8813b028405c854f014202e400985a10499018e321892a807f028405c803f06a601dca72810d069202043d2809d00de018c90180ac80c718fc3219291012100fe01f834f00dd00fe031810d069200fc1a98077013201cc265808102b602b40098761240650ec31f8643106a0244454878d0ef2148c0fe40638692020401f835300c602b403980a1017202640ad834f00260de40da8009088a042c3a9876100ee132c0378317013e045c43888ab117e0ee499e81b3031649ac8544117802608ec358883706e6045c0c1403f814202e40b0803e8143067c0504117824a0242050c073032602640c680810142025c08b800909ca54240ca8152822f004c2d285c104a1028600981930132028405580088143004c0c9809906a601dc3d280a1015206340408073099211142bf86b1069e01bc18b80ad0476042c2e080e102ca051c0958091022e046c1ad85f10da2033c0d38840814306340408193013201cc2728157014200240cd834f012d066ea84819586c204f2050c013014e16940d680a50142004c15a85530aa2007c0c081a28327139428a800d0a2a01cc0c6805d0026027c0858275036e06e40b1810d17fe00242d2844900f5063600984e500020d640a5815683131da40d44071869201c201ec03d01c5061e2db819f063d034e06981d282fb05b42bf815480c7066c031405d8336017209ec19b027905d60cd819c802f066c00b40e9833603a201ac19b006902160cd808482e7066c12b403d833600f20b6c19b049d059e0cd82b082bb066c11e4155833605520adc19b02cd055e0cd81be82a7066c1d7413b833604ea0a8c19b05e9053e0cd837680a7066c0294149833622b209fc19b0e2904a60cd835e8243066c549410d83360d52083c19b1925040e0cd8b1881f3066c5cb40f583360e8a078c19b074103be0cd8c7c81cf066c62240e383362e72060c19b19f502e60cd82e88167066c16f40ad83360b5a04cc19b0589025e0cd82b68123066c1544081833609ea03bc19b04bd01ce0cd825880df066c117406983362de2026c19b159101260cd8ac08077066c681401d8336344a00ac19b171900460cd8c70801f003c24180b2801f05a40bf8106801b004c00a800d003a0ef41ac804906ba067c037860d0216027c01d802103d602642ac8219025205240a2950b1e86003c2e6801100d205cc0c3810d01de085c0ae804d1fc2410c79e80732075013608682d501020a640be400f813e042c1de835906ba02647a180210012010c1d385e7009a0bb4125816f22e6013c036800b0b0e03c40c9815b043e030446980f5001d01361de813f204e0bba006c04d023e01dc004804d0b62004c01d819f049e0554290800c8117004c01d957880ef)))) (q (q (ReplayFast.packedGroup 5 0xe40fd9399011e072ca5e800903c20bfc07980f101d601bc0578079041e042c0b2802700361064036804f040a2114023812f006a05dc00592cf119500d60098007095600d402a40298026001c0078143002616841618001023e50640bf80130196000406b80b5007607e4118806f001a09d2007c01300660004014811f001d00a600980290066000416183dd0076057c1184029806e00a201dc0130002022a01bc5d7001d00a6009800703f6071c00980330052001c000811f0baa02ec0b4817702f604c419784ab08e204d402a8741006b02fc06c4029802606e40db802d003e0d4c01480530fe5007e00981b7037208b400f8001283d00ce0098007028500b601a803700ce012c1a98037007601041618035005a0cac00390b52162013400990b1217210ac00480b100d602940c0817b1eaa407c0198133018612bc44a853720ee43cc105404d88b6119c75592cd02de05ec041404b858600d411880070093004c093403b82fe004c1618035065600b408f80070082010c01d807d05c2008c251403b802601040038043006a047c0768174806f03d401ac013002f001c0008142800f001c28a801700120076009806b014a008422485a5013e042c08b807b001a06dc13a4017802e067c0b6800708f20072017c13b24a5007601587cf000e00ac00b801d005e018416e402f8026001c00b801d005e233401585b3088a1d9c31f835306a21ac44ec8357024a0b8c2f886cf033e00ac094843d067500be015891b016e0e92012c7cf005500760cf816c802f004c003819f013e042c31f800102e206ec0a380a90692005c00e81d903da24ac18f401d8026001c31f809f033e042c0b88001028e1a7c05480170252111401585b30ece0d2403081d303b608e42f78450802f0d2400b80250f8e0072012c7450376145406d9252802f1d140dd82c3002e24ac01284bf24a6059c2d886c4804b1f1c02640178e8a005c25f858300a2048200bc7c701cd001e009809f021618fc1618007002e00ac0128009005e06241a3803500020a1c0b881bb028e50d40ee80a9035e07541b483491c1a0cd201ac19f063200ac01a82bf0356017401b402f8586001c00b8025001218fc0178013033e027c14381bb017a15242a781a1069215f40ae809b011a01c2017c0130b820b0c0038017004a00240cf802b013e042c195802d006a05049f9803b005e42dc045805e807700ac2db87cf0489009600985a50042079408b803b06f5005e00382c3004a002400b803b80260084a1b80ab0461005e00980090042005a012c0130d5a1d14003809f021618fc0128001050e05c40dd81470a9202a43e3804b0f56) (ReplayFast.packedGroup 4 0x6416194a9230a15f400385b7000642a42f3854f0aaa016c0b2801b00161f9c492812c8037004c085801b019622d2005c583005616dc222857d009e0164005818b076a4cf415f4003858652a48c281b9003e0a7c03c81770026001c12a8009000215f443f85d50a160ff401384a300050066009802d0f4a001c06890f3053e078403c817b0026006400390a90a9e071407f8123294d00660098022801f004c0038689029900360098007001a0714004400d82fa0006009809f002600a4009803f013e004c0078035001a05fc0bd800703f6072c004802d0062000415e80d505fa01240dc829f045a05dc2558169041e01e487987a5036e058c00c8f5b1fde3ac483e806d01be02fc022840309ca0c249db90cc8033004c00681b90002001c0bf817700920a7c116878f003100c60098007009200041618230801b00340098001008209d2011c0a7022a043c1dd400d801e00b41618145001a04742a78111004600c40659399014500c6009800f001a14bc29981cc8047004c29980070a5e1764121400d8046168400640238026003ca3a8023028a4a7c9e48001095204040c780a5006100d60098001058653f2007c0130586003c019800100820f2408c4029800e010a007c013002e004c00381430026027c009802d001e50640658029000e)) (q (ReplayFast.packedGroup 3 0x87434f80a90456075c3b385ef087900360008007001211140cf8222801706ec0014005800a000e00187d5004a000a003c013016204dc0a6801d046a170404a40038026000c2d281c88007000c1a7819f02da001c39c800b0a2a00240cf802e801702140cf800d02da001c39c80090d5a067c0018935048e1eac48688b90016544c008400d800e1f1c077400b8f8e001e0018007126a06f40cf802b0eba0914004954f0675001e15f802b033e091400180e5069e0212001c00100fe01a2000c01300020424003814c8003004c00b82c30462067c0098033000215f4006800f0032089404f8013000205b400485830056) (q (ReplayFast.packedGroup 2 0x400980150b421ce404f819f0042558c2f380e3001203e42d89252800b1394002800d0002004c0cf8147015200f2006c3590005001e00183590002004c19c8007013e0032003c0010056001c00485930b42088c2818196801b000419c8003000a002c00980010bce16c401586d3001a1e6412981470342) (ReplayFast.packedGroup 0 0x21f1c0034001800a000c0058007001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32289 : (runProg 6 (evenMask 217) (s32289,get4 s32289 0) p32289).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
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
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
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
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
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
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h60 h64 h78 h87 h94 h103 h112 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u30 := (R u94 Z1500 94)
  have u39 := (R u103 Z1977 103)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32289 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3380,Z7388,(R u1 Z4 1)⟩,⟨Z952,Z4506,Z952,Z952⟩,⟨Z1763,Z5501,Z1763,Z1763⟩,⟨Z2573,Z6458,Z2573,Z2573⟩⟩,⟨⟨(R u1 Z180 1),Z3642,Z7586,(R u1 Z180 1)⟩,⟨Z1186,Z5089,Z1186,Z1186⟩,⟨Z1975,Z5628,Z1975,Z1975⟩,⟨(R u53 Z2736 53),Z6760,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z462 u14 14),Z3858,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1389,(R Z5227 u87 87),Z1389,Z1389⟩,⟨Z2175,Z5805,Z2175,Z2175⟩,⟨Z2908,Z6942,Z2908,Z2908⟩⟩,⟨⟨(R u94 (R u78 Z695 78) 94),Z4264,(R u94 (R u78 Z695 78) 94),(R u94 (R u78 Z695 78) 94)⟩,⟨(R u15 Z1565 15),Z5362,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2354,Z6122,Z2354,Z2354⟩,⟨(R u64 (R u60 Z3059 60) 64),Z7194,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3489,Z7436,(R u65 Z27 65)⟩,⟨(R u4 Z989 4),Z4588,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1828 4),Z5527,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2618,Z6519,Z2618,Z2618⟩⟩,⟨⟨(R u78 Z262 78),Z3712,Z7674,(R u78 Z262 78)⟩,⟨(R Z1230 u87 87),Z5125,(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨(R u103 Z2027 103),Z5668,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u53 Z2754 53),Z6821,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z541 u79 79),Z3883,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1422,(R Z5257 u87 87),Z1422,Z1422⟩,⟨Z2207,Z5853,Z2207,Z2207⟩,⟨(R u121 Z2935 121),Z7012,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u15 Z717 15),Z4338,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R (R Z1603 u79 79) u87 87),Z5406,(R (R Z1603 u79 79) u87 87),(R (R Z1603 u79 79) u87 87)⟩,⟨(R u112 (R u78 Z2387 78) 112),Z6210,(R u112 (R u78 Z2387 78) 112),(R u112 (R u78 Z2387 78) 112)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7236,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3543,Z7475,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1038 53),Z4674,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1864 68),Z5562,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2667,Z6642,Z2667,Z2667⟩⟩,⟨⟨(R u4 Z351 4),Z3739,Z7709,(R u4 Z351 4)⟩,⟨(R u121 Z1277 121),Z5164,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u112 Z2073 112),Z5698,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u117 Z2787 117),Z6887,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z577 68),Z4165,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u94 Z1476 94),(R Z5309 u87 87),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2238,Z5974,Z2238,Z2238⟩,⟨(R u57 Z2951 57),Z7083,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4406,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1637,Z5434,Z1637,Z1637⟩,⟨(R u112 (R u103 Z2432 103) 112),Z6294,(R u112 (R u103 Z2432 103) 112),(R u112 (R u103 Z2432 103) 112)⟩,⟨(R Z3260 u128 128),Z7275,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3586,Z7519,(R u68 Z161 68)⟩,⟨(R u94 Z1116 94),Z4715,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z1933,Z5592,Z1933,Z1933⟩,⟨(R Z2714 u124 124),Z6719,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u1 Z395 1),Z3792,Z7801,(R u1 Z395 1)⟩,⟨Z1358,(R Z5195 u87 87),Z1358,Z1358⟩,⟨(R u121 Z2128 121),Z5774,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2859,Z6915,Z2859,Z2859⟩⟩,⟨⟨(R u78 Z635 78),(R Z4204 u87 87),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u94 (R u78 Z1543 78) 94),Z5332,(R u94 (R u78 Z1543 78) 94),(R u94 (R u78 Z1543 78) 94)⟩,⟨Z2308,Z6050,Z2308,Z2308⟩,⟨(R u60 (R u57 Z3002 57) 60),Z7163,(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨Z892,Z4448,Z892,Z892⟩,⟨Z1706,Z5469,Z1706,Z1706⟩,⟨(R (R u112 Z2501 112) u128 128),Z6370,(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩,⟨Z3321,Z7304,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3417,Z7399,(R u1 Z12 1)⟩,⟨Z967,Z4512,Z967,Z967⟩,⟨(R Z1788 u39 39),Z5508,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2585,Z6473,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z207 65),Z3671,Z7630,(R u65 Z207 65)⟩,⟨Z1196,Z5101,Z1196,Z1196⟩,⟨(R u103 Z2007 103),Z5639,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2740 117),Z6772,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z473 78),Z3866,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1393,(R Z5234 u87 87),Z1393,Z1393⟩,⟨Z2183,Z5812,Z2183,Z2183⟩,⟨(R u57 Z2917 57),Z6978,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z700 78),Z4290,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u15 Z1569 15),Z5377,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R (R Z2371 u14 14) u48 48),Z6146,(R (R Z2371 u14 14) u48 48),(R (R Z2371 u14 14) u48 48)⟩,⟨(R u64 (R u60 Z3064 60) 64),Z7198,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3498,Z7453,(R u65 Z31 65)⟩,⟨(R u68 Z1004 68),Z4606,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1836 4),Z5542,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2623,Z6578,Z2623,Z2623⟩⟩,⟨⟨Z277,Z3719,Z7680,Z277⟩,⟨Z1234,Z5130,Z1234,Z1234⟩,⟨Z2042,Z5674,Z2042,Z2042⟩,⟨(R u53 Z2759 53),Z6827,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z546,Z3891,Z546,Z546⟩,⟨Z1432,(R Z5276 u87 87),Z1432,Z1432⟩,⟨Z2215,Z5859,Z2215,Z2215⟩,⟨(R u121 Z2939 121),Z7028,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z721 15),Z4354,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1611,Z5411,Z1611,Z1611⟩,⟨Z2391,Z6222,Z2391,Z2391⟩,⟨(R u64 Z3170 64),Z7243,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3563,Z7481,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1058 117),Z4680,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5573,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u60 Z2677 60),Z6662,(R u60 Z2677 60),(R u60 Z2677 60)⟩⟩,⟨⟨(R u68 Z365 68),Z3756,Z7720,(R u68 Z365 68)⟩,⟨(R Z1311 u30 30),Z5171,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u57 Z2089 57),Z5704,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2807 53),Z6901,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z587 68),Z4174,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u94 (R u78 Z1529 78) 94),Z5317,(R u94 (R u78 Z1529 78) 94),(R u94 (R u78 Z1529 78) 94)⟩,⟨Z2242,Z5998,Z2242,Z2242⟩,⟨(R u57 Z2955 57),Z7111,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4417,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u94 Z1644 94),Z5441,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u103 Z2441 103),Z6306,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨(R u64 Z3266 64),Z7281,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3594,Z7553,(R u68 Z165 68)⟩,⟨Z1125,Z4719,Z1125,Z1125⟩,⟨Z1942,Z5609,Z1942,Z1942⟩,⟨(R Z2718 u124 124),Z6734,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u65 Z421 65),Z3806,Z7840,(R u65 Z421 65)⟩,⟨Z1366,(R Z5207 u87 87),Z1366,Z1366⟩,⟨Z2141,Z5779,Z2141,Z2141⟩,⟨(R u64 Z2877 64),Z6923,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u94 (R u78 Z681 78) 94),(R Z4236 u87 87),(R u94 (R u78 Z681 78) 94),(R u94 (R u78 Z681 78) 94)⟩,⟨Z1553,Z5339,Z1553,Z1553⟩,⟨Z2320,Z6070,Z2320,Z2320⟩,⟨(R u57 Z3012 57),Z7176,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z911,Z4456,Z911,Z911⟩,⟨Z1724,Z5477,Z1724,Z1724⟩,⟨(R (R u112 Z2505 112) u128 128),Z6394,(R (R u112 Z2505 112) u128 128),(R (R u112 Z2505 112) u128 128)⟩,⟨Z3339,Z7340,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3424,Z7412,(R u1 Z17 1)⟩,⟨(R u4 Z973 4),Z4570,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u103 Z1797 103),Z5515,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2602,Z6486,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z214 65),Z3689,Z7638,(R u65 Z214 65)⟩,⟨Z1207,Z5113,Z1207,Z1207⟩,⟨(R u103 Z2012 103),Z5645,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2744 117),Z6785,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z490,Z3875,Z490,Z490⟩,⟨(R u60 Z1401 60),(R Z5239 u87 87),(R u60 Z1401 60),(R u60 Z1401 60)⟩,⟨Z2187,Z5826,Z2187,Z2187⟩,⟨(R u57 Z2927 57),Z6988,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z709 15),Z4309,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u15 Z1573 15),Z5385,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u112 Z2377 112),Z6170,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u64 (R u60 Z3071 60) 64),Z7216,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3517,Z7458,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1012 68),Z4616,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1851 68),Z5549,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2648,Z6606,Z2648,Z2648⟩⟩,⟨⟨Z334,Z3725,Z7699,Z334⟩,⟨(R u57 Z1244 57),Z5149,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u112 (R u103 Z2058 103) 112),Z5679,(R u112 (R u103 Z2058 103) 112),(R u112 (R u103 Z2058 103) 112)⟩,⟨(R u53 Z2763 53),Z6835,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z555 4),Z4134,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1445 u124 124),(R Z5290 u87 87),(R Z1445 u124 124),(R Z1445 u124 124)⟩,⟨Z2223,Z5868,Z2223,Z2223⟩,⟨(R u121 Z2943 121),Z7041,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z725 15),Z4364,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1623,Z5418,Z1623,Z1623⟩,⟨Z2401,Z6238,Z2401,Z2401⟩,⟨(R u64 Z3220 64),Z7259,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3570,Z7490,(R u4 Z146 4)⟩,⟨Z1082,Z4692,Z1082,Z1082⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5579,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u60 Z2681 60),Z6678,(R u60 Z2681 60),(R u60 Z2681 60)⟩⟩,⟨⟨(R u68 Z372 68),Z3778,Z7725,(R u68 Z372 68)⟩,⟨(R u94 Z1326 94),Z5182,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u121 Z2112 121),Z5756,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u53 Z2819 53),Z6906,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z599,Z4185,Z599,Z599⟩,⟨(R u94 Z1533 94),Z5322,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u112 Z2273 112),Z6014,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u121 Z2979 121),Z7115,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z864,Z4422,Z864,Z864⟩,⟨Z1659,Z5446,Z1659,Z1659⟩,⟨(R u112 Z2484 112),Z6326,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨(R u64 Z3273 64),Z7287,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3617,Z7567,(R u68 Z169 68)⟩,⟨Z1138,Z4732,Z1138,Z1138⟩,⟨Z1961,Z5616,Z1961,Z1961⟩,⟨(R u53 Z2725 53),Z6744,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3830,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1373,(R Z5216 u87 87),Z1373,Z1373⟩,⟨Z2151,Z5785,Z2151,Z2151⟩,⟨Z2892,Z6929,Z2892,Z2892⟩⟩,⟨⟨(R u78 Z687 78),(R Z4246 u87 87),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1557,Z5344,Z1557,Z1557⟩,⟨Z2336,Z6086,Z2336,Z2336⟩,⟨(R u121 Z3036 121),Z7182,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z916,Z4467,Z916,Z916⟩,⟨Z1736,Z5484,Z1736,Z1736⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6418,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3353,Z7350,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3473,Z7428,(R u65 Z22 65)⟩,⟨(R u4 Z982 4),Z4584,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1815,Z5520,Z1815,Z1815⟩,⟨Z2609,Z6510,Z2609,Z2609⟩⟩,⟨⟨(R Z249 u14 14),Z3696,Z7661,(R Z249 u14 14)⟩,⟨Z1224,Z5118,Z1224,Z1224⟩,⟨(R u103 Z2022 103),Z5652,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2750 117),Z6798,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z517,Z3879,Z517,Z517⟩,⟨(R u60 Z1409 60),(R Z5246 u87 87),(R u60 Z1409 60),(R u60 Z1409 60)⟩,⟨Z2196,Z5831,Z2196,Z2196⟩,⟨(R u121 Z2931 121),Z7005,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u15 Z713 15),Z4314,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1592,Z5393,Z1592,Z1592⟩,⟨(R u78 Z2383 78),Z6190,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7232,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3534,Z7464,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,Z4642,Z1023,Z1023⟩,⟨(R u68 Z1859 68),Z5557,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2660,Z6622,Z2660,Z2660⟩⟩,⟨⟨(R u4 Z341 4),Z3733,Z7703,(R u4 Z341 4)⟩,⟨(R u121 Z1270 121),Z5157,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u112 (R u103 Z2064 103) 112),Z5686,(R u112 (R u103 Z2064 103) 112),(R u112 (R u103 Z2064 103) 112)⟩,⟨(R u117 Z2783 117),Z6858,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z563 4),Z4142,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1470 u30 30),(R Z5303 u87 87),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2233,Z5958,Z2233,Z2233⟩,⟨(R u60 (R u57 Z2947 57) 60),Z7070,(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),Z4372,(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R Z1627 u30 30),Z5427,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u15 Z2420 15),Z6262,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3255,Z7266,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3577,Z7510,(R u4 Z156 4)⟩,⟨(R u94 Z1104 94),Z4704,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u117 Z1917 117),Z5586,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2699,Z6702,Z2699,Z2699⟩⟩,⟨⟨Z384,Z3784,Z7773,Z384⟩,⟨Z1341,Z5188,Z1341,Z1341⟩,⟨(R u121 Z2121 121),Z5762,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z6911,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4190 u87 87),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u94 (R u78 Z1538 78) 94),Z5327,(R u94 (R u78 Z1538 78) 94),(R u94 (R u78 Z1538 78) 94)⟩,⟨(R Z2292 u124 124),Z6034,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R Z2998 u124 124),Z7123,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z882,Z4436,Z882,Z882⟩,⟨(R u65 Z1692 65),Z5452,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u112 Z2491 112),Z6342,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨(R u64 (R u60 Z3282 60) 64),Z7298,(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3635,Z7580,(R u68 Z173 68)⟩,⟨Z1153,(R Z5071 u87 87),Z1153,Z1153⟩,⟨Z1971,Z5621,Z1971,Z1971⟩,⟨(R u53 Z2729 53),Z6755,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z440,Z3839,Z440,Z440⟩,⟨Z1377,(R Z5222 u87 87),Z1377,Z1377⟩,⟨Z2161,Z5794,Z2161,Z2161⟩,⟨Z2901,Z6937,Z2901,Z2901⟩⟩,⟨⟨(R u78 Z691 78),Z4254,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u15 Z1561 15),Z5351,(R u15 Z1561 15),(R u15 Z1561 15)⟩,⟨Z2346,Z6106,Z2346,Z2346⟩,⟨(R u121 Z3040 121),Z7188,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z938,Z4491,Z938,Z938⟩,⟨Z1755,Z5495,Z1755,Z1755⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6434,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3372,Z7374,Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3412,Z7389,(R u1 Z8 1)⟩,⟨Z958,Z4508,Z958,Z958⟩,⟨Z1764,Z5502,Z1764,Z1764⟩,⟨Z2576,Z6462,Z2576,Z2576⟩⟩,⟨⟨(R u1 Z181 1),Z3644,Z7603,(R u1 Z181 1)⟩,⟨Z1191,Z5096,Z1191,Z1191⟩,⟨Z1976,Z5630,Z1976,Z1976⟩,⟨(R u117 Z2737 117),Z6761,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z465 u14 14),Z3859,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1390,(R Z5229 u87 87),Z1390,Z1390⟩,⟨Z2176,Z5806,Z2176,Z2176⟩,⟨(R Z2909 u128 128),Z6943,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u78 Z696 78),Z4266,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1566,Z5373,Z1566,Z1566⟩,⟨Z2356,Z6126,Z2356,Z2356⟩,⟨(R u60 Z3060 60),Z7195,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3491,Z7438,(R u65 Z28 65)⟩,⟨(R u4 Z990 4),Z4592,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1831 4),Z5528,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2620,Z6525,Z2620,Z2620⟩⟩,⟨⟨(R u78 Z263 78),Z3713,Z7675,(R u78 Z263 78)⟩,⟨(R Z1231 u87 87),Z5126,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u103 Z2028 103),Z5670,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u53 Z2756 53),Z6823,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z543,Z3884,Z543,Z543⟩,⟨Z1423,(R Z5269 u87 87),Z1423,Z1423⟩,⟨Z2210,Z5855,Z2210,Z2210⟩,⟨(R u121 Z2936 121),Z7013,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 Z718 15),Z4346,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R (R Z1604 u79 79) u87 87),Z5407,(R (R Z1604 u79 79) u87 87),(R (R Z1604 u79 79) u87 87)⟩,⟨(R u112 Z2388 112),Z6214,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7239,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3546,Z7476,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1041 53),Z4676,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1871,Z5564,Z1871,Z1871⟩,⟨(R u60 Z2668 60),Z6646,(R u60 Z2668 60),(R u60 Z2668 60)⟩⟩,⟨⟨(R u4 Z352 4),Z3741,Z7713,(R u4 Z352 4)⟩,⟨Z1288,Z5166,Z1288,Z1288⟩,⟨(R u112 Z2076 112),Z5700,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u117 Z2788 117),Z6888,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z580 68),Z4166,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1499,(R Z5312 u87 87),Z1499,Z1499⟩,⟨Z2239,Z5978,Z2239,Z2239⟩,⟨(R u57 Z2952 57),Z7087,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u1 Z817 1),Z4407,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1638,Z5435,Z1638,Z1638⟩,⟨(R u112 Z2433 112),Z6298,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R Z3261 u128 128),Z7276,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3589,Z7520,(R u68 Z162 68)⟩,⟨(R u94 Z1117 94),Z4716,(R u94 Z1117 94),(R u94 Z1117 94)⟩,⟨Z1935,Z5594,Z1935,Z1935⟩,⟨Z2715,Z6722,Z2715,Z2715⟩⟩,⟨⟨(R u1 Z396 1),Z3801,Z7819,(R u1 Z396 1)⟩,⟨Z1359,(R Z5198 u87 87),Z1359,Z1359⟩,⟨Z2131,Z5775,Z2131,Z2131⟩,⟨Z2865,Z6917,Z2865,Z2865⟩⟩,⟨⟨(R Z651 u79 79),(R Z4214 u87 87),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u94 (R u78 Z1545 78) 94),Z5335,(R u94 (R u78 Z1545 78) 94),(R u94 (R u78 Z1545 78) 94)⟩,⟨Z2316,Z6054,Z2316,Z2316⟩,⟨(R u60 (R u57 Z3003 57) 60),Z7167,(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨Z894,Z4450,Z894,Z894⟩,⟨Z1712,Z5471,Z1712,Z1712⟩,⟨(R u112 Z2502 112),Z6378,(R u112 Z2502 112),(R u112 Z2502 112)⟩,⟨Z3323,Z7305,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3418,Z7403,(R u1 Z13 1)⟩,⟨(R Z968 u87 87),Z4556,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1789,Z5509,Z1789,Z1789⟩,⟨Z2598,Z6474,Z2598,Z2598⟩⟩,⟨⟨(R u65 Z208 65),Z3674,Z7635,(R u65 Z208 65)⟩,⟨Z1197,Z5103,Z1197,Z1197⟩,⟨(R u103 Z2008 103),Z5641,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2741 117),Z6776,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z479 78),Z3868,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1394,(R Z5235 u87 87),Z1394,Z1394⟩,⟨Z2184,Z5813,Z2184,Z2184⟩,⟨(R u57 Z2920 57),Z6979,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u15 Z706 15),Z4294,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u15 Z1570 15),Z5380,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R (R Z2372 u14 14) u48 48),Z6150,(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩,⟨(R u60 Z3068 60),Z7199,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3500,Z7455,(R u65 Z32 65)⟩,⟨(R u68 Z1006 68),Z4607,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1837 4),Z5543,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2634,Z6582,Z2634,Z2634⟩⟩,⟨⟨Z281,Z3721,Z7683,Z281⟩,⟨Z1235,Z5132,Z1235,Z1235⟩,⟨(R (R Z2052 u39 39) u48 48),Z5675,(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,⟨(R u53 Z2760 53),Z6830,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4122 u87 87),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1442 u124 124),(R Z5281 u87 87),(R Z1442 u124 124),(R Z1442 u124 124)⟩,⟨Z2217,Z5862,Z2217,Z2217⟩,⟨(R u121 Z2940 121),Z7031,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z722 15),Z4355,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u64 Z1613 64),Z5413,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u78 Z2392 78),Z6224,(R u78 Z2392 78),(R u78 Z2392 78)⟩,⟨(R Z3183 u30 30),Z7244,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3564,Z7483,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1069 117),Z4686,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1903 117),Z5575,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2678,Z6666,Z2678,Z2678⟩⟩,⟨⟨(R u68 Z366 68),Z3763,Z7721,(R u68 Z366 68)⟩,⟨(R Z1313 u30 30),Z5178,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u57 Z2095 57),Z5707,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2808 53),Z6902,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z589 68),Z4175,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u94 Z1530 94),Z5318,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u60 Z2245 60),Z6002,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u57 Z2956 57),Z7112,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4418,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u94 Z1646 94),Z5442,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u103 Z2444 103),Z6314,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨(R u64 Z3268 64),Z7283,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3595,Z7554,(R u68 Z166 68)⟩,⟨Z1130,Z4720,Z1130,Z1130⟩,⟨Z1945,Z5611,Z1945,Z1945⟩,⟨(R u53 Z2722 53),Z6736,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3809,Z7843,(R u65 Z422 65)⟩,⟨Z1367,(R Z5208 u87 87),Z1367,Z1367⟩,⟨Z2145,Z5781,Z2145,Z2145⟩,⟨Z2878,Z6924,Z2878,Z2878⟩⟩,⟨⟨(R u94 (R u78 Z684 78) 94),(R Z4238 u87 87),(R u94 (R u78 Z684 78) 94),(R u94 (R u78 Z684 78) 94)⟩,⟨Z1554,Z5340,Z1554,Z1554⟩,⟨Z2321,Z6074,Z2321,Z2321⟩,⟨(R u57 Z3013 57),Z7177,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z913,Z4462,Z913,Z913⟩,⟨Z1726,Z5479,Z1726,Z1726⟩,⟨(R (R u112 Z2506 112) u128 128),Z6402,(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩,⟨Z3341,Z7341,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3470,Z7416,(R u1 Z18 1)⟩,⟨(R u4 Z976 4),Z4572,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 Z1802 103),Z5516,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2605,Z6497,Z2605,Z2605⟩⟩,⟨⟨(R u65 Z218 65),Z3690,Z7639,(R u65 Z218 65)⟩,⟨Z1208,Z5114,Z1208,Z1208⟩,⟨(R u103 Z2014 103),Z5646,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2745 117),Z6787,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z493,Z3876,Z493,Z493⟩,⟨(R u60 Z1404 60),(R Z5241 u87 87),(R u60 Z1404 60),(R u60 Z1404 60)⟩,⟨Z2188,Z5827,Z2188,Z2188⟩,⟨(R u57 Z2928 57),Z6989,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u15 Z710 15),Z4310,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1580,Z5386,Z1580,Z1580⟩,⟨(R u112 (R u78 Z2378 78) 112),Z6174,(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,⟨(R u60 Z3072 60),Z7224,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3527,Z7459,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1013 68),Z4620,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1853 68),Z5550,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2649,Z6610,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z335 4),Z3726,Z7700,(R u4 Z335 4)⟩,⟨(R u57 Z1248 57),Z5151,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u103 Z2059 103),Z5681,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u117 Z2780 117),Z6836,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z557 4),Z4138,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1446 u124 124),(R Z5291 u87 87),(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨Z2224,Z5871,Z2224,Z2224⟩,⟨(R u121 Z2944 121),Z7042,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z758,Z4366,Z758,Z758⟩,⟨(R u64 Z1624 64),Z5419,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2413,Z6246,Z2413,Z2413⟩,⟨(R u64 Z3221 64),Z7261,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3572,Z7501,(R u4 Z152 4)⟩,⟨Z1088,Z4694,Z1088,Z1088⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5580,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u60 Z2683 60),Z6682,(R u60 Z2683 60),(R u60 Z2683 60)⟩⟩,⟨⟨(R u68 Z373 68),Z3780,Z7727,(R u68 Z373 68)⟩,⟨(R u94 Z1327 94),Z5183,(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨(R u121 Z2115 121),Z5757,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u53 Z2821 53),Z6908,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u15 Z615 15),Z4186,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u94 (R u78 Z1534 78) 94),Z5323,(R u94 (R u78 Z1534 78) 94),(R u94 (R u78 Z1534 78) 94)⟩,⟨(R u112 Z2275 112),Z6018,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u121 Z2980 121),Z7116,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z873,Z4430,Z873,Z873⟩,⟨(R u1 Z1663 1),Z5448,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u112 Z2485 112),Z6330,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨(R u64 (R u60 Z3275 60) 64),Z7290,(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3620,Z7572,(R u68 Z170 68)⟩,⟨Z1146,(R Z5059 u87 87),Z1146,Z1146⟩,⟨Z1962,Z5617,Z1962,Z1962⟩,⟨(R u53 Z2726 53),Z6745,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3833,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1374,(R Z5218 u87 87),Z1374,Z1374⟩,⟨Z2154,Z5788,Z2154,Z2154⟩,⟨Z2895,Z6932,Z2895,Z2895⟩⟩,⟨⟨(R u94 (R u78 Z688 78) 94),(R Z4248 u87 87),(R u94 (R u78 Z688 78) 94),(R u94 (R u78 Z688 78) 94)⟩,⟨Z1558,Z5346,Z1558,Z1558⟩,⟨Z2342,Z6090,Z2342,Z2342⟩,⟨(R u121 Z3037 121),Z7184,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z917,Z4468,Z917,Z917⟩,⟨Z1737,Z5486,Z1737,Z1737⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6422,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3355,Z7366,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3475,Z7431,(R u65 Z24 65)⟩,⟨(R u4 Z984 4),Z4585,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1818,Z5522,Z1818,Z1818⟩,⟨Z2610,Z6514,Z2610,Z2610⟩⟩,⟨⟨(R Z250 u14 14),Z3707,Z7663,(R Z250 u14 14)⟩,⟨Z1226,Z5119,Z1226,Z1226⟩,⟨(R u103 Z2024 103),Z5663,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2751 117),Z6802,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z529,Z3880,Z529,Z529⟩,⟨(R u60 Z1410 60),(R Z5248 u87 87),(R u60 Z1410 60),(R u60 Z1410 60)⟩,⟨Z2198,Z5833,Z2198,Z2198⟩,⟨(R u121 Z2932 121),Z7006,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 Z714 15),Z4318,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R (R Z1600 u79 79) u87 87),Z5395,(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨(R u78 Z2384 78),Z6197,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7233,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3538,Z7465,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1027 53),Z4644,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1860 68),Z5558,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2661,Z6630,Z2661,Z2661⟩⟩,⟨⟨(R u4 Z345 4),Z3735,Z7706,(R u4 Z345 4)⟩,⟨(R u121 Z1271 121),Z5159,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u112 (R u103 Z2065 103) 112),Z5694,(R u112 (R u103 Z2065 103) 112),(R u112 (R u103 Z2065 103) 112)⟩,⟨(R u117 Z2784 117),Z6859,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z564 4),Z4143,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1471 u30 30),(R Z5305 u87 87),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2235,Z5962,Z2235,Z2235⟩,⟨(R u60 (R u57 Z2948 57) 60),Z7071,(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨(R u112 (R u78 Z800 78) 112),Z4382,(R u112 (R u78 Z800 78) 112),(R u112 (R u78 Z800 78) 112)⟩,⟨(R u94 Z1633 94),Z5429,(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨(R u112 Z2428 112),Z6270,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3256,Z7268,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3578,Z7514,(R u4 Z157 4)⟩,⟨(R u94 Z1110 94),Z4706,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z1924,Z5588,Z1924,Z1924⟩,⟨Z2704,Z6713,Z2704,Z2704⟩⟩,⟨⟨Z387,Z3786,Z7789,Z387⟩,⟨Z1346,Z5189,Z1346,Z1346⟩,⟨(R u121 Z2123 121),Z5764,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2843 117),Z6912,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4194 u87 87),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u94 Z1539 94),Z5328,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2295,Z6038,Z2295,Z2295⟩,⟨Z2999,Z7124,Z2999,Z2999⟩⟩,⟨⟨Z885,Z4438,Z885,Z885⟩,⟨(R u65 Z1694 65),Z5453,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u112 Z2493 112),Z6350,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨(R u64 (R Z3288 u48 48) 64),Z7299,(R u64 (R Z3288 u48 48) 64),(R u64 (R Z3288 u48 48) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3637,Z7583,(R u68 Z174 68)⟩,⟨Z1155,(R Z5072 u87 87),Z1155,Z1155⟩,⟨Z1972,Z5623,Z1972,Z1972⟩,⟨(R u53 Z2731 53),Z6756,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z450,Z3840,Z450,Z450⟩,⟨Z1384,(R Z5223 u87 87),Z1384,Z1384⟩,⟨Z2164,Z5795,Z2164,Z2164⟩,⟨Z2904,Z6938,Z2904,Z2904⟩⟩,⟨⟨(R u94 (R u78 Z692 78) 94),Z4258,(R u94 (R u78 Z692 78) 94),(R u94 (R u78 Z692 78) 94)⟩,⟨Z1562,Z5353,Z1562,Z1562⟩,⟨Z2347,Z6110,Z2347,Z2347⟩,⟨(R u121 Z3041 121),Z7190,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z940,Z4496,Z940,Z940⟩,⟨Z1760,Z5497,Z1760,Z1760⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6441,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3373,Z7384,Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3413,Z7392,(R u1 Z9 1)⟩,⟨(R Z964 u87 87),Z4509,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1765,Z5504,Z1765,Z1765⟩,⟨Z2581,Z6466,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z202 65),Z3645,Z7621,(R u65 Z202 65)⟩,⟨Z1193,Z5098,Z1193,Z1193⟩,⟨(R u103 Z2004 103),Z5631,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 Z2738 117),Z6764,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z466 u14 14),Z3860,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1391,(R Z5231 u87 87),Z1391,Z1391⟩,⟨Z2177,Z5807,Z2177,Z2177⟩,⟨(R Z2910 u128 128),Z6944,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u94 (R u78 Z697 78) 94),Z4274,(R u94 (R u78 Z697 78) 94),(R u94 (R u78 Z697 78) 94)⟩,⟨(R u15 Z1567 15),Z5374,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2365,Z6138,Z2365,Z2365⟩,⟨(R u60 Z3061 60),Z7196,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3493,Z7441,(R u65 Z29 65)⟩,⟨(R u68 Z999 68),Z4600,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1833 4),Z5530,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2621,Z6526,Z2621,Z2621⟩⟩,⟨⟨(R u78 Z269 78),Z3716,Z7676,(R u78 Z269 78)⟩,⟨(R Z1232 u87 87),Z5128,(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R u103 Z2029 103),Z5671,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u53 Z2757 53),Z6825,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z544 u79 79),Z3885,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1425,(R Z5273 u87 87),Z1425,Z1425⟩,⟨Z2212,Z5856,Z2212,Z2212⟩,⟨(R u121 Z2937 121),Z7023,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z719 15),Z4350,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R (R Z1605 u79 79) u87 87),Z5408,(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨(R u112 (R u78 Z2389 78) 112),Z6217,(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7241,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3548,Z7479,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1043 53),Z4678,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1879 53),Z5565,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u60 Z2671 60),Z6654,(R u60 Z2671 60),(R u60 Z2671 60)⟩⟩,⟨⟨(R u4 Z353 4),Z3747,Z7715,(R u4 Z353 4)⟩,⟨Z1302,Z5168,Z1302,Z1302⟩,⟨Z2083,Z5701,Z2083,Z2083⟩,⟨(R u117 Z2789 117),Z6889,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z581 68),Z4167,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u94 Z1527 94),Z5313,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2240,Z5982,Z2240,Z2240⟩,⟨(R u57 Z2953 57),Z7096,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z833,Z4414,Z833,Z833⟩,⟨Z1640,Z5437,Z1640,Z1640⟩,⟨(R u112 (R u103 Z2435 103) 112),Z6302,(R u112 (R u103 Z2435 103) 112),(R u112 (R u103 Z2435 103) 112)⟩,⟨Z3263,Z7279,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3591,Z7543,(R u68 Z163 68)⟩,⟨(R u94 Z1119 94),Z4717,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z1937,Z5596,Z1937,Z1937⟩,⟨(R Z2716 u124 124),Z6723,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u65 Z415 65),Z3803,Z7835,(R u65 Z415 65)⟩,⟨Z1363,(R Z5199 u87 87),Z1363,Z1363⟩,⟨Z2136,Z5777,Z2136,Z2136⟩,⟨(R u64 Z2868 64),Z6920,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4230 u87 87),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u94 (R u78 Z1546 78) 94),Z5336,(R u94 (R u78 Z1546 78) 94),(R u94 (R u78 Z1546 78) 94)⟩,⟨Z2318,Z6058,Z2318,Z2318⟩,⟨(R u57 Z3010 57),Z7168,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z899,Z4454,Z899,Z899⟩,⟨Z1718,Z5472,Z1718,Z1718⟩,⟨(R (R u112 Z2503 112) u128 128),Z6386,(R (R u112 Z2503 112) u128 128),(R (R u112 Z2503 112) u128 128)⟩,⟨Z3331,Z7337,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3420,Z7408,(R u1 Z14 1)⟩,⟨(R Z969 u87 87),Z4566,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z1790 u39 39),Z5511,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2599,Z6478,Z2599,Z2599⟩⟩,⟨⟨(R u65 Z212 65),Z3675,Z7636,(R u65 Z212 65)⟩,⟨Z1203,Z5109,Z1203,Z1203⟩,⟨(R u103 Z2009 103),Z5642,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2742 117),Z6781,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z482,Z3873,Z482,Z482⟩,⟨Z1395,(R Z5237 u87 87),Z1395,Z1395⟩,⟨Z2185,Z5816,Z2185,Z2185⟩,⟨(R u57 Z2921 57),Z6980,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u15 Z707 15),Z4298,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1571,Z5381,Z1571,Z1571⟩,⟨(R u112 Z2375 112),Z6154,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u64 (R u60 Z3069 60) 64),Z7200,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3501,Z7456,(R u65 Z33 65)⟩,⟨(R u68 Z1008 68),Z4608,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1838 4),Z5546,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2635,Z6594,Z2635,Z2635⟩⟩,⟨⟨(R u15 Z289 15),Z3722,Z7685,(R u15 Z289 15)⟩,⟨(R u57 Z1239 57),Z5136,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2055 u39 39) u48 48),Z5676,(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,⟨(R u53 Z2761 53),Z6831,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z551 4),Z4126,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1443 u124 124),(R Z5283 u87 87),(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨Z2220,Z5864,Z2220,Z2220⟩,⟨(R u121 Z2941 121),Z7034,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u15 Z723 15),Z4356,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1614,Z5414,Z1614,Z1614⟩,⟨(R u78 Z2393 78),Z6226,(R u78 Z2393 78),(R u78 Z2393 78)⟩,⟨(R Z3205 u128 128),Z7245,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3566,Z7484,(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1070 u87 87),Z4688,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u117 Z1905 117),Z5576,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2679,Z6673,Z2679,Z2679⟩⟩,⟨⟨(R u68 Z367 68),Z3775,Z7723,(R u68 Z367 68)⟩,⟨(R u94 Z1315 94),Z5179,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R u57 Z2100 57),Z5753,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 Z2810 53),Z6904,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z590 68),Z4182,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u94 Z1531 94),Z5319,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨(R Z2264 u48 48),Z6006,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u121 Z2977 121),Z7113,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4419,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1649,Z5444,Z1649,Z1649⟩,⟨(R u112 Z2481 112),Z6318,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨(R u64 (R u60 Z3269 60) 64),Z7284,(R u64 (R u60 Z3269 60) 64),(R u64 (R u60 Z3269 60) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3596,Z7561,(R u68 Z167 68)⟩,⟨Z1134,Z4730,Z1134,Z1134⟩,⟨Z1949,Z5613,Z1949,Z1949⟩,⟨(R u53 Z2723 53),Z6740,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3823,Z7846,(R u65 Z424 65)⟩,⟨Z1370,(R Z5209 u87 87),Z1370,Z1370⟩,⟨Z2147,Z5782,Z2147,Z2147⟩,⟨(R u64 Z2879 64),Z6926,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4239 u87 87),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1555,Z5342,Z1555,Z1555⟩,⟨Z2325,Z6078,Z2325,Z2325⟩,⟨(R u57 Z3014 57),Z7179,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z914,Z4464,Z914,Z914⟩,⟨Z1729,Z5480,Z1729,Z1729⟩,⟨Z2507,Z6406,Z2507,Z2507⟩,⟨Z3351,Z7344,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3471,Z7421,(R u65 Z20 65)⟩,⟨(R u4 Z978 4),Z4576,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u103 Z1803 103),Z5517,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2607,Z6498,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z219 65),Z3691,Z7640,(R u65 Z219 65)⟩,⟨Z1221,Z5115,Z1221,Z1221⟩,⟨(R u103 Z2016 103),Z5648,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 Z2747 117),Z6789,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u15 Z500 15),Z3877,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1406,(R Z5243 u87 87),Z1406,Z1406⟩,⟨Z2189,Z5828,Z2189,Z2189⟩,⟨(R u57 Z2929 57),Z7001,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u15 Z711 15),Z4311,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1583,Z5388,Z1583,Z1583⟩,⟨Z2380,Z6178,Z2380,Z2380⟩,⟨(R u60 Z3076 60),Z7225,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3530,Z7461,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1015 68),Z4626,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1854 68),Z5554,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2658,Z6614,Z2658,Z2658⟩⟩,⟨⟨(R u4 Z339 4),Z3727,Z7701,(R u4 Z339 4)⟩,⟨(R u121 Z1265 121),Z5155,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u112 (R u103 Z2061 103) 112),Z5683,(R u112 (R u103 Z2061 103) 112),(R u112 (R u103 Z2061 103) 112)⟩,⟨(R u117 Z2781 117),Z6856,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z560 4),Z4139,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1447,(R Z5299 u87 87),Z1447,Z1447⟩,⟨Z2228,Z5923,Z2228,Z2228⟩,⟨(R u121 Z2945 121),Z7050,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z784 u14 14) u48 48),Z4368,(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨(R u64 Z1625 64),Z5425,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u15 Z2414 15),Z6249,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3228,Z7262,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3574,Z7504,(R u4 Z153 4)⟩,⟨(R Z1098 u30 30),Z4696,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5582,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2693,Z6690,Z2693,Z2693⟩⟩,⟨⟨(R u68 Z377 68),Z3782,Z7728,(R u68 Z377 68)⟩,⟨(R u94 Z1331 94),Z5185,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u121 Z2117 121),Z5759,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u117 Z2833 117),Z6909,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z618,Z4187,Z618,Z618⟩,⟨(R u94 (R u78 Z1536 78) 94),Z5325,(R u94 (R u78 Z1536 78) 94),(R u94 (R u78 Z1536 78) 94)⟩,⟨(R u112 Z2279 112),Z6022,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u121 Z2981 121),Z7119,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z877,Z4432,Z877,Z877⟩,⟨Z1680,Z5449,Z1680,Z1680⟩,⟨(R u112 Z2487 112),Z6334,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨(R u64 (R u60 Z3277 60) 64),Z7295,(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3621,Z7576,(R u68 Z171 68)⟩,⟨Z1147,(R Z5060 u87 87),Z1147,Z1147⟩,⟨Z1963,Z5619,Z1963,Z1963⟩,⟨(R u53 Z2727 53),Z6748,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3835,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1375,(R Z5220 u87 87),Z1375,Z1375⟩,⟨Z2157,Z5790,Z2157,Z2157⟩,⟨Z2897,Z6934,Z2897,Z2897⟩⟩,⟨⟨(R u78 Z689 78),(R Z4250 u87 87),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u15 Z1559 15),Z5348,(R u15 Z1559 15),(R u15 Z1559 15)⟩,⟨Z2344,Z6094,Z2344,Z2344⟩,⟨(R u121 Z3038 121),Z7185,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z924,Z4480,Z924,Z924⟩,⟨Z1743,Z5487,Z1743,Z1743⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6426,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3357,Z7367,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3477,Z7432,(R u65 Z25 65)⟩,⟨(R u4 Z986 4),Z4586,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1822 4),Z5523,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2611,Z6517,Z2611,Z2611⟩⟩,⟨⟨Z251,Z3708,Z7664,Z251⟩,⟨Z1228,Z5121,Z1228,Z1228⟩,⟨(R u103 Z2025 103),Z5666,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2752 117),Z6803,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z535,Z3881,Z535,Z535⟩,⟨Z1415,(R Z5249 u87 87),Z1415,Z1415⟩,⟨Z2204,Z5834,Z2204,Z2204⟩,⟨(R u121 Z2933 121),Z7007,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 Z715 15),Z4322,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R Z1601 u87 87),Z5396,(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨(R u112 Z2385 112),Z6202,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7234,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3539,Z7466,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1030 53),Z4646,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u68 Z1862 68),Z5560,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2665,Z6634,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z346 4),Z3737,Z7707,(R u4 Z346 4)⟩,⟨(R u121 Z1274 121),Z5161,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u112 Z2070 112),Z5696,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u117 Z2785 117),Z6865,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z566 4),Z4150,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1472 u30 30),(R Z5306 u87 87),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2236,Z5966,Z2236,Z2236⟩,⟨(R u60 (R u57 Z2949 57) 60),Z7079,(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨(R u112 Z803 112),Z4390,(R u112 Z803 112),(R u112 Z803 112)⟩,⟨(R u94 Z1634 94),Z5430,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u112 (R u103 Z2429 103) 112),Z6278,(R u112 (R u103 Z2429 103) 112),(R u112 (R u103 Z2429 103) 112)⟩,⟨(R Z3258 u128 128),Z7269,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3579,Z7517,(R u4 Z158 4)⟩,⟨(R u94 Z1113 94),Z4708,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z1925,Z5589,Z1925,Z1925⟩,⟨Z2705,Z6715,Z2705,Z2705⟩⟩,⟨⟨(R u1 Z389 1),Z3787,Z7797,(R u1 Z389 1)⟩,⟨Z1347,Z5192,Z1347,Z1347⟩,⟨(R u121 Z2125 121),Z5766,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6913,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4198 u87 87),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u94 (R u78 Z1540 78) 94),Z5330,(R u94 (R u78 Z1540 78) 94),(R u94 (R u78 Z1540 78) 94)⟩,⟨Z2296,Z6042,Z2296,Z2296⟩,⟨(R u60 (R u57 Z3000 57) 60),Z7159,(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨Z887,Z4446,Z887,Z887⟩,⟨(R u65 Z1698 65),Z5465,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u112 Z2495 112),Z6354,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3317,Z7301,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z175,Z3639,Z7584,Z175⟩,⟨Z1182,Z5086,Z1182,Z1182⟩,⟨Z1973,Z5624,Z1973,Z1973⟩,⟨(R u53 Z2732 53),Z6757,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z456,Z3841,Z456,Z456⟩,⟨Z1386,(R Z5225 u87 87),Z1386,Z1386⟩,⟨Z2173,Z5802,Z2173,Z2173⟩,⟨(R Z2906 u128 128),Z6940,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u78 Z693 78),Z4262,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u15 Z1563 15),Z5354,(R u15 Z1563 15),(R u15 Z1563 15)⟩,⟨Z2348,Z6114,Z2348,Z2348⟩,⟨(R u64 (R u60 Z3057 60) 64),Z7191,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨Z941,Z4499,Z941,Z941⟩,⟨Z1761,Z5498,Z1761,Z1761⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6442,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3375,Z7385,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3415,Z7395,(R u1 Z11 1)⟩,⟨(R Z966 u87 87),Z4511,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R Z1787 u39 39),Z5505,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2582,Z6470,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z206 65),Z3649,Z7625,(R u65 Z206 65)⟩,⟨Z1195,Z5100,Z1195,Z1195⟩,⟨(R u103 Z2005 103),Z5638,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2739 117),Z6771,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z472 78),Z3861,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1392,(R Z5233 u87 87),Z1392,Z1392⟩,⟨Z2180,Z5809,Z2180,Z2180⟩,⟨(R Z2911 u128 128),Z6976,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u94 (R u78 Z698 78) 94),Z4282,(R u94 (R u78 Z698 78) 94),(R u94 (R u78 Z698 78) 94)⟩,⟨Z1568,Z5376,Z1568,Z1568⟩,⟨(R (R Z2370 u14 14) u48 48),Z6142,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,⟨(R u60 Z3062 60),Z7197,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3495,Z7442,(R u65 Z30 65)⟩,⟨(R u68 Z1002 68),Z4604,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1834 4),Z5531,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2622,Z6570,Z2622,Z2622⟩⟩,⟨⟨(R u78 Z274 78),Z3718,Z7679,(R u78 Z274 78)⟩,⟨(R Z1233 u87 87),Z5129,(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨Z2030,Z5672,Z2030,Z2030⟩,⟨(R u53 Z2758 53),Z6826,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z545 u79 79),Z3886,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1426,(R Z5275 u87 87),Z1426,Z1426⟩,⟨Z2213,Z5858,Z2213,Z2213⟩,⟨(R u121 Z2938 121),Z7027,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z720 15),Z4353,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1606,Z5410,Z1606,Z1606⟩,⟨(R u112 (R u78 Z2390 78) 112),Z6218,(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩,⟨Z3158,Z7242,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3550,Z7480,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1044,Z4679,Z1044,Z1044⟩,⟨(R u53 Z1891 53),Z5572,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u60 Z2674 60),Z6658,(R u60 Z2674 60),(R u60 Z2674 60)⟩⟩,⟨⟨(R u68 Z361 68),Z3749,Z7719,(R u68 Z361 68)⟩,⟨(R Z1310 u30 30),Z5170,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u57 Z2086 57),Z5703,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2806,Z6898,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z586 68),Z4170,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u94 Z1528 94),Z5314,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2241,Z5986,Z2241,Z2241⟩,⟨(R u57 Z2954 57),Z7107,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4416,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u94 Z1643 94),Z5439,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u103 Z2438 103),Z6305,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨(R u64 (R u60 Z3265 60) 64),Z7280,(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3593,Z7544,(R u68 Z164 68)⟩,⟨(R u94 Z1122 94),Z4718,(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z1939,Z5597,Z1939,Z1939⟩,⟨(R Z2717 u124 124),Z6725,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u65 Z418 65),Z3805,Z7838,(R u65 Z418 65)⟩,⟨Z1364,(R Z5206 u87 87),Z1364,Z1364⟩,⟨Z2140,Z5778,Z2140,Z2140⟩,⟨(R u64 Z2876 64),Z6921,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4234 u87 87),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u94 Z1548 94),Z5338,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2319,Z6066,Z2319,Z2319⟩,⟨(R u57 Z3011 57),Z7173,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z908,Z4455,Z908,Z908⟩,⟨Z1720,Z5475,Z1720,Z1720⟩,⟨(R (R u112 Z2504 112) u128 128),Z6390,(R (R u112 Z2504 112) u128 128),(R (R u112 Z2504 112) u128 128)⟩,⟨Z3337,Z7339,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3422,Z7411,(R u1 Z15 1)⟩,⟨Z970,Z4568,Z970,Z970⟩,⟨(R u103 Z1796 103),Z5513,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2601,Z6482,Z2601,Z2601⟩⟩,⟨⟨(R u65 Z213 65),Z3677,Z7637,(R u65 Z213 65)⟩,⟨Z1205,Z5110,Z1205,Z1205⟩,⟨(R u103 Z2010 103),Z5643,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2743 117),Z6784,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u78 Z485 78),Z3874,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u60 Z1398 60),(R Z5238 u87 87),(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨Z2186,Z5824,Z2186,Z2186⟩,⟨(R u57 Z2922 57),Z6983,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u15 Z708 15),Z4306,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u15 Z1572 15),Z5382,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u112 Z2376 112),Z6162,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u64 (R u60 Z3070 60) 64),Z7212,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3505,Z7457,(R u65 Z34 65)⟩,⟨(R u68 Z1010 68),Z4614,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1848 68),Z5547,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2639,Z6602,Z2639,Z2639⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z3724,Z7697,(R (R Z328 u79 79) u87 87)⟩,⟨(R u57 Z1242 57),Z5137,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2056 u48 48),Z5678,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u53 Z2762 53),Z6833,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z554 4),Z4130,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1444 u124 124),(R Z5288 u87 87),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2222,Z5865,Z2222,Z2222⟩,⟨(R u121 Z2942 121),Z7038,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z724 15),Z4362,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u64 Z1615 64),Z5417,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u78 Z2394 78),Z6234,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3211,Z7246,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3568,Z7486,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1076,Z4690,Z1076,Z1076⟩,⟨(R u117 Z1907 117),Z5577,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u60 Z2680 60),Z6674,(R u60 Z2680 60),(R u60 Z2680 60)⟩⟩,⟨⟨(R u68 Z371 68),Z3776,Z7724,(R u68 Z371 68)⟩,⟨(R u94 Z1325 94),Z5181,(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R u57 Z2102 57),Z5755,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2817 53),Z6905,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z592 68),Z4184,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u94 (R u78 Z1532 78) 94),Z5321,(R u94 (R u78 Z1532 78) 94),(R u94 (R u78 Z1532 78) 94)⟩,⟨(R u112 Z2269 112),Z6010,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u121 Z2978 121),Z7114,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z859,Z4420,Z859,Z859⟩,⟨(R Z1657 u128 128),Z5445,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u112 Z2482 112),Z6322,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨(R u64 (R u60 Z3271 60) 64),Z7285,(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3613,Z7562,(R u68 Z168 68)⟩,⟨Z1135,Z4731,Z1135,Z1135⟩,⟨Z1954,Z5615,Z1954,Z1954⟩,⟨(R u53 Z2724 53),Z6742,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3827,Z7849,(R u65 Z427 65)⟩,⟨Z1372,(R Z5210 u87 87),Z1372,Z1372⟩,⟨Z2149,Z5784,Z2149,Z2149⟩,⟨Z2882,Z6928,Z2882,Z2882⟩⟩,⟨⟨(R u94 (R u78 Z686 78) 94),(R Z4240 u87 87),(R u94 (R u78 Z686 78) 94),(R u94 (R u78 Z686 78) 94)⟩,⟨(R u15 Z1556 15),Z5343,(R u15 Z1556 15),(R u15 Z1556 15)⟩,⟨Z2334,Z6082,Z2334,Z2334⟩,⟨(R u57 Z3015 57),Z7180,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z915,Z4466,Z915,Z915⟩,⟨Z1734,Z5482,Z1734,Z1734⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6414,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3352,Z7349,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3472,Z7423,(R u65 Z21 65)⟩,⟨(R u4 Z980 4),Z4582,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u103 Z1808 103),Z5519,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2608,Z6502,Z2608,Z2608⟩⟩,⟨⟨Z225,Z3692,Z7641,Z225⟩,⟨Z1223,Z5117,Z1223,Z1223⟩,⟨(R u103 Z2021 103),Z5649,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2748 117),Z6790,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u15 Z512 15),Z3878,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u60 Z1407 60),(R Z5245 u87 87),(R u60 Z1407 60),(R u60 Z1407 60)⟩,⟨Z2194,Z5830,Z2194,Z2194⟩,⟨(R u121 Z2930 121),Z7003,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u15 Z712 15),Z4312,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1586,Z5389,Z1586,Z1586⟩,⟨(R u78 Z2381 78),Z6186,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7227,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3531,Z7462,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1016 68),Z4636,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1857 68),Z5555,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2659,Z6618,Z2659,Z2659⟩⟩,⟨⟨(R u4 Z340 4),Z3729,Z7702,(R u4 Z340 4)⟩,⟨(R u121 Z1268 121),Z5156,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u103 Z2062 103),Z5685,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 Z2782 117),Z6857,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z561 4),Z4140,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1469 u30 30),(R Z5302 u87 87),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2230,Z5954,Z2230,Z2230⟩,⟨Z2946,Z7065,Z2946,Z2946⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),Z4370,(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨(R u64 Z1626 64),Z5426,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u15 Z2417 15),Z6250,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3237,Z7263,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3575,Z7508,(R u4 Z154 4)⟩,⟨(R Z1101 u30 30),Z4702,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u117 Z1914 117),Z5583,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2698,Z6694,Z2698,Z2698⟩⟩,⟨⟨(R u68 Z379 68),Z3783,Z7730,(R u68 Z379 68)⟩,⟨Z1338,Z5186,Z1338,Z1338⟩,⟨(R u121 Z2119 121),Z5760,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u117 Z2834 117),Z6910,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z619,Z4188,Z619,Z619⟩,⟨(R u94 Z1537 94),Z5326,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨(R u112 Z2281 112),Z6030,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u121 Z2982 121),Z7120,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z879,Z4434,Z879,Z879⟩,⟨(R u65 Z1689 65),Z5450,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u112 Z2489 112),Z6338,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨(R u64 Z3279 64),Z7296,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3633,Z7579,(R u68 Z172 68)⟩,⟨Z1151,(R Z5067 u87 87),Z1151,Z1151⟩,⟨Z1968,Z5620,Z1968,Z1968⟩,⟨(R u53 Z2728 53),Z6749,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z436,Z3837,Z436,Z436⟩,⟨Z1376,(R Z5221 u87 87),Z1376,Z1376⟩,⟨Z2159,Z5792,Z2159,Z2159⟩,⟨Z2898,Z6935,Z2898,Z2898⟩⟩,⟨⟨(R u94 (R u78 Z690 78) 94),(R Z4252 u87 87),(R u94 (R u78 Z690 78) 94),(R u94 (R u78 Z690 78) 94)⟩,⟨Z1560,Z5350,Z1560,Z1560⟩,⟨Z2345,Z6102,Z2345,Z2345⟩,⟨(R u121 Z3039 121),Z7186,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z935,Z4490,Z935,Z935⟩,⟨Z1746,Z5494,Z1746,Z1746⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6430,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3359,Z7368,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3483,Z7435,(R u65 Z26 65)⟩,⟨(R u4 Z987 4),Z4587,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1825 4),Z5526,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2613,Z6518,Z2613,Z2613⟩⟩,⟨⟨(R Z254 u14 14),Z3710,Z7667,(R Z254 u14 14)⟩,⟨(R Z1229 u87 87),Z5123,(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨(R u103 Z2026 103),Z5667,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2753,Z6810,Z2753,Z2753⟩⟩,⟨⟨(R Z540 u79 79),Z3882,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1421,(R Z5256 u87 87),Z1421,Z1421⟩,⟨Z2206,Z5837,Z2206,Z2206⟩,⟨(R u121 Z2934 121),Z7010,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 Z716 15),Z4330,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R Z1602 u79 79),Z5404,(R Z1602 u79 79),(R Z1602 u79 79)⟩,⟨(R u112 Z2386 112),Z6206,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7235,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3540,Z7472,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1032 53),Z4648,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1863 68),Z5561,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2666,Z6638,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z347 4),Z3738,Z7708,(R u4 Z347 4)⟩,⟨(R u121 Z1276 121),Z5163,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u112 Z2071 112),Z5697,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u117 Z2786 117),Z6886,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z574 68),Z4158,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1473,(R Z5308 u87 87),Z1473,Z1473⟩,⟨Z2237,Z5970,Z2237,Z2237⟩,⟨(R u60 (R u57 Z2950 57) 60),Z7080,(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨(R u112 Z804 112),Z4398,(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R u94 Z1635 94),Z5431,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R u112 Z2430 112),Z6286,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R Z3259 u128 128),Z7274,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3583,Z7518,(R u68 Z160 68)⟩,⟨Z1114,Z4714,Z1114,Z1114⟩,⟨Z1929,Z5590,Z1929,Z1929⟩,⟨(R Z2713 u124 124),Z6716,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u1 Z392 1),Z3789,Z7799,(R u1 Z392 1)⟩,⟨Z1349,(R Z5194 u87 87),Z1349,Z1349⟩,⟨(R u121 Z2126 121),Z5767,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6914,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4202 u87 87),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u94 (R u78 Z1542 78) 94),Z5331,(R u94 (R u78 Z1542 78) 94),(R u94 (R u78 Z1542 78) 94)⟩,⟨Z2299,Z6046,Z2299,Z2299⟩,⟨(R u60 (R u57 Z3001 57) 60),Z7160,(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨Z888,Z4447,Z888,Z888⟩,⟨(R u65 Z1700 65),Z5467,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u112 Z2498 112),Z6358,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3319,Z7303,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3641,Z7585,(R u1 Z176 1)⟩,⟨Z1184,Z5087,Z1184,Z1184⟩,⟨Z1974,Z5626,Z1974,Z1974⟩,⟨(R u53 Z2735 53),Z6758,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z461 u14 14),Z3854,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1388,(R Z5226 u87 87),Z1388,Z1388⟩,⟨Z2174,Z5803,Z2174,Z2174⟩,⟨(R Z2907 u128 128),Z6941,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u94 (R u78 Z694 78) 94),Z4263,(R u94 (R u78 Z694 78) 94),(R u94 (R u78 Z694 78) 94)⟩,⟨Z1564,Z5361,Z1564,Z1564⟩,⟨Z2353,Z6118,Z2353,Z2353⟩,⟨(R u64 (R u60 Z3058 60) 64),Z7193,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨Z942,Z4500,Z942,Z942⟩,⟨Z1762,Z5499,Z1762,Z1762⟩,⟨Z2560,Z6450,Z2560,Z2560⟩,⟨Z3376,Z7386,Z3376,Z3376⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32289 ok32289)
