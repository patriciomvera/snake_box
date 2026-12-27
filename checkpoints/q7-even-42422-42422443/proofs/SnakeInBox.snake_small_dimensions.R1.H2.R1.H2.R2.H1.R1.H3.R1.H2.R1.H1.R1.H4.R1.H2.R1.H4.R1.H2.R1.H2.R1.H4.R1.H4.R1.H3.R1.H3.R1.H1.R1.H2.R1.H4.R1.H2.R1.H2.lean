import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s18429 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 102262634922014) (lf 155659) (lf 155659)) (node (lf 11745468587) (lf 8486484175180238897236) (lf 11745468587) (lf 11745468587)) (node (lf 14430134467) (lf 7674539170375017906196) (lf 14430134467) (lf 14430134467)) (lf 3178761)) (node (node (lf 1171471) (lf 8043735273822407524396) (lf 1171471) (lf 1171471)) (node (lf 31339638579237) (lf 1022439170599796748) (lf 31339638579237) (lf 31339638579237)) (node (lf 122060489244826) (lf 8560145016600784257046) (lf 122060489244826) (lf 122060489244826)) (lf 3457381)) (node (node (lf 5972893719) (lf 927840484519936052) (lf 5972893719) (lf 5972893719)) (node (lf 1548469) (lf 6789041407241773760524) (lf 1548469) (lf 1548469)) (node (lf 135805189808295) (lf 6936804524210208047140) (lf 135805189808295) (lf 135805189808295)) (lf 837765197128482862)) (node (node (lf 52231030431771) (lf 963872581281824826) (lf 52231030431771) (lf 52231030431771)) (node (lf 14027399367) (lf 8191201122429109239820) (lf 14027399367) (lf 14027399367)) (lf 13577312605488510992432) (lf 116557293027412))) (node (node (node (lf 7158066364012550996100) (lf 1026937269984591902) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421184014633310388236) (lf 981902374564741206) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1098997070630109332) (lf 7969732111551181389844) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3227941)) (node (node (lf 3288473613) (lf 1035922479812231212) (lf 3288473613) (lf 3288473613)) (node (lf 9002857885867424759956) (lf 1022439171270885398) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332690034767) (lf 6936768489915630878746) (lf 53332690034767) (lf 53332690034767)) (lf 3424627)) (node (node (lf 14564139161) (lf 954862085102796852) (lf 14564139161) (lf 14564139161)) (node (lf 12819341497) (lf 8191020978444014092300) (lf 12819341497) (lf 12819341497)) (node (lf 1049465172316979368) (lf 7674674288259443916838) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 954862085975212084)) (node (node (lf 11476983971) (lf 116554675683404) (lf 11476983971) (lf 11476983971)) (node (lf 14698504387) (lf 7674512145478718750734) (lf 14698504387) (lf 14698504387)) (lf 2023635) (lf 9060614240))) (node (node (node (lf 1630343) (lf 8456503326) (lf 1630343) (lf 1630343)) (node (lf 34637904994319) (lf 1026940569861783642) (lf 34637904994319) (lf 34637904994319)) (node (lf 135804250415303) (lf 8191201126827155750932) (lf 135804250415303) (lf 135804250415303)) (lf 3359035)) (node (node (lf 1204243) (lf 837765194645454894) (lf 1204243) (lf 1204243)) (node (lf 66524279136281) (lf 1022413883174158368) (lf 66524279136281) (lf 66524279136281)) (node (lf 14967062742) (lf 6493992592248802672672) (lf 14967062742) (lf 14967062742)) (lf 3506559)) (node (node (lf 270363) (lf 125351037075510) (lf 270363) (lf 270363)) (node (lf 13624713411) (lf 6493974566855176880140) (lf 13624713411) (lf 13624713411)) (node (lf 1958059) (lf 7674692312553558081592) (lf 1958059) (lf 1958059)) (lf 8926396470)) (node (node (lf 88858040197222780681601030) (lf 126450683084876) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 131405666967695) (lf 7969687072256372719630) (lf 131405666967695) (lf 131405666967695)) (lf 2023543) (lf 9060679792))) (node (node (node (lf 7379454317793767374980) (lf 837764092583657516) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11216124826914795094032) (lf 125352782266468) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 66526426882133) (lf 7010483406417541988374) (lf 66526426882133) (lf 66526426882133)) (lf 3244369)) (node (node (lf 117110136283283) (lf 981880382721572910) (lf 117110136283283) (lf 117110136283283)) (node (lf 855787295844221098) (lf 1022421581634715708) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1859747) (lf 7969849211738563002400) (lf 1859747) (lf 1859747)) (lf 810742499852582956)) (node (node (lf 499725) (lf 8456503350) (lf 499725) (lf 499725)) (node (lf 127007486173379) (lf 6936723446222775697420) (lf 127007486173379) (lf 127007486173379)) (node (lf 7584211047) (lf 8191246185913173721150) (lf 7584211047) (lf 7584211047)) (lf 119852807847943)) (node (node (lf 7046832169) (lf 963883578008715342) (lf 7046832169) (lf 7046832169)) (node (lf 62128917192777) (lf 8560136005003482988558) (lf 62128917192777) (lf 62128917192777)) (lf 113643491687329514818043960) (lf 95663954444318)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119852807847966) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550791339) (lf 1026937269984690260) (lf 12550791339) (lf 12550791339)) (node (lf 1744981) (lf 6789122476433113088020) (lf 1744981) (lf 1744981)) (lf 3293449)) (node (node (lf 81604190059559036492267526) (lf 954857687056285740) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 31339638464533) (lf 1022405085873045518) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510305365) (lf 8560289131788860375062) (lf 6510305365) (lf 6510305365)) (lf 3359083)) (node (node (lf 3825475609) (lf 1026919677798481972) (lf 3825475609) (lf 3825475609)) (node (lf 34638576148527) (lf 7969633027961332547596) (lf 34638576148527) (lf 34638576148527)) (node (lf 9076843046387410583718) (lf 7010609514903689986084) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 95666572099630)) (node (node (lf 52231030431759) (lf 1035930175722487866) (lf 52231030431759) (lf 52231030431759)) (node (lf 14564270277) (lf 8560145011103226118156) (lf 14564270277) (lf 14564270277)) (lf 974947) (lf 116557293158484))) (node (node (node (lf 565253) (lf 981902372551442462) (lf 565253) (lf 565253)) (node (lf 97318390243469) (lf 117655798022230) (lf 97318390243469) (lf 97318390243469)) (node (lf 1761367) (lf 6789194534027151147028) (lf 1761367) (lf 1761367)) (lf 3260711)) (node (node (lf 5436219409) (lf 6862999539014284247086) (lf 5436219409) (lf 5436219409)) (node (lf 31339772796967) (lf 1022413882771505178) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332690001951) (lf 7010591495007622332442) (lf 53332690001951) (lf 53332690001951)) (lf 3408249)) (node (node (lf 6107389979) (lf 981883682330198068) (lf 6107389979) (lf 6107389979)) (node (lf 1564849) (lf 6936651388628737638412) (lf 1564849) (lf 1564849)) (node (lf 909411) (lf 8560289140584953397286) (lf 909411) (lf 909411)) (lf 98963563118597)) (node (node (lf 55528894341157) (lf 116556286296140) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436448781) (lf 6124994650483552600078) (lf 5436448781) (lf 5436448781)) (lf 1728691) (lf 9060679776))) (node (node (node (lf 1384583) (lf 8456634398) (lf 1384583) (lf 1384583)) (node (lf 91277957943849737030778894) (lf 119855224127578) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 122609976631447) (lf 7969930269934786052116) (lf 122609976631447) (lf 122609976631447)) (lf 3522875)) (node (node (lf 10134659219) (lf 954858784151928878) (lf 10134659219) (lf 10134659219)) (node (lf 101716906541208) (lf 1022424878290599968) (lf 101716906541208) (lf 101716906541208)) (node (lf 6510338129) (lf 6789194540624220913696) (lf 6510338129) (lf 6510338129)) (lf 9060319262)) (node (node (lf 4093861901) (lf 981901273039798326) (lf 4093861901) (lf 4093861901)) (node (lf 97926090784102505085681668) (lf 7305631306099873546252) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1071986468854513834) (lf 8560172056890246201400) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 927843786880041018)) (node (node (lf 783718705347707014) (lf 1035953265466703948) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 122609439662223) (lf 6789122473134578204686) (lf 122609439662223) (lf 122609439662223)) (lf 8121147447) (lf 837764092583575582))) (node (node (node (lf 13624254603) (lf 94566456148012) (lf 13624254603) (lf 13624254603)) (node (lf 11879686289) (lf 1022398488668962828) (lf 11879686289) (lf 11879686289)) (node (lf 103972048137830297449857048) (lf 8560009908611962896406) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3293529)) (node (node (lf 954862087250813060) (lf 1026916379263762478) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1548349) (lf 1044959920871243838) (lf 1548349) (lf 1548349)) (node (lf 107598678076773038304280612) (lf 8191246169420499304480) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 981879282806915079)) (node (node (lf 52229017165851) (lf 927843783054819386) (lf 52229017165851) (lf 52229017165851)) (node (lf 8486466154191170060422) (lf 7010555458514021908492) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8523735143) (lf 7969930296323065118788) (lf 8523735143) (lf 8523735143)) (lf 8926462028)) (node (node (lf 12416524455) (lf 981897976920883278) (lf 12416524455) (lf 12416524455)) (node (lf 14027440272) (lf 8560145012202737745934) (lf 14027440272) (lf 14027440272)) (lf 2007277) (lf 981883680853491742)))) (node (node (node (node (lf 1335431) (lf 8456339486) (lf 1335431) (lf 1335431)) (node (lf 6862972516324592599178) (lf 116556689047636) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5973385237) (lf 7674566191972782178324) (lf 5973385237) (lf 5973385237)) (lf 3195157)) (node (node (lf 927820697673220230) (lf 981879284820557868) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 93091568007182266614972436) (lf 1022405086275698708) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 745557) (lf 7010483408616565243930) (lf 745557) (lf 745557)) (lf 3285391)) (node (node (lf 10805780631) (lf 7822347327737772490804) (lf 10805780631) (lf 10805780631)) (node (lf 69823216705583) (lf 6051198665889813790732) (lf 69823216705583) (lf 69823216705583)) (node (lf 66527500755045) (lf 8560136017098110894116) (lf 66527500755045) (lf 66527500755045)) (lf 95666572230702)) (node (node (lf 6509830175) (lf 102263038017594) (lf 6509830175) (lf 6509830175)) (node (lf 15638143177) (lf 8191327223218675843084) (lf 15638143177) (lf 15638143177)) (lf 811059) (lf 1026938371845161046))) (node (node (node (lf 1613957) (lf 119853210615838) (lf 1613957) (lf 1613957)) (node (lf 8707709976289488486564) (lf 117656200872022) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232641372183) (lf 7969786154746709934100) (lf 52232641372183) (lf 52232641372183)) (lf 3457325)) (node (node (lf 14026940559) (lf 95662612332590) (lf 14026940559) (lf 14026940559)) (node (lf 34638307581975) (lf 1022424877887946778) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825364451415) (lf 8191201130125690634266) (lf 69825364451415) (lf 69825364451415)) (lf 3187075)) (node (node (lf 102264984453258) (lf 98964100350004) (lf 102264984453258) (lf 102264984453258)) (node (lf 1548449) (lf 5903651734897633214476) (lf 1548449) (lf 1548449)) (node (lf 614443) (lf 7010609521500759752752) (lf 614443) (lf 614443)) (lf 98964973010996)) (node (node (lf 8412490009117514285188) (lf 117655261069388) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535523106831) (lf 7969669057857863204878) (lf 44535523106831) (lf 44535523106831)) (lf 8121131061) (lf 125353251962980))) (node (node (node (lf 1384581) (lf 783720899605282860) (lf 1384581) (lf 1384581)) (node (lf 7010555477762724118670) (lf 125352782102624) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 9076798002144061571270) (lf 6493947550754970746902) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3547567)) (node (node (lf 10403111059) (lf 1026916379263598638) (lf 10403111059) (lf 10403111059)) (node (lf 94905178124558541550665754) (lf 1022439171941974048) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510288929) (lf 7969786161343779700768) (lf 6510288929) (lf 6510288929)) (lf 119855827861534)) (node (node (lf 4093911061) (lf 117655797940278) (lf 4093911061) (lf 4093911061)) (node (lf 8412670170696942895236) (lf 8560009903114404757516) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7584194605) (lf 7674701321951836094524) (lf 7584194605) (lf 7584194605)) (lf 102263507779642)) (node (node (lf 1035923583015338118) (lf 126451354222668) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8781650092566125297806) (lf 7969714093854136991758) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 7986798647) (lf 94565516541982))) (node (node (node (lf 11476885643) (lf 963864884029259820) (lf 11476885643) (lf 11476885643)) (node (lf 3959857203) (lf 1022407284762116108) (lf 3959857203) (lf 3959857203)) (node (lf 119311374647448) (lf 7674674279463350894614) (lf 119311374647448) (lf 119311374647448)) (lf 3440987)) (node (node (lf 83573018345606) (lf 1035923579323858990) (lf 83573018345606) (lf 83573018345606)) (node (lf 4094074925) (lf 1044959922079203408) (lf 4094074925) (lf 4094074925)) (node (lf 9003056068993060733092) (lf 8191327234213792120864) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 94566926385196)) (node (node (lf 34636831121423) (lf 102261024456762) (lf 34636831121423) (lf 34636831121423)) (node (lf 7047028807) (lf 8560081960708442816524) (lf 7047028807) (lf 7047028807)) (node (lf 7449731119) (lf 8191291226307494019142) (lf 7449731119) (lf 7449731119)) (lf 963883579015348302)) (node (node (lf 15637749925) (lf 113258154164302) (lf 15637749925) (lf 15637749925)) (node (lf 5839167571) (lf 5903633724897170210836) (lf 5839167571) (lf 5839167571)) (lf 14093884496544902529118) (lf 5100716062)))) (node (node (node (node (lf 1597579) (lf 113258154016798) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 116556689178708) (lf 26941055082509) (lf 26941055082509)) (node (lf 134704738771093) (lf 6493992585651732906004) (lf 134704738771093) (lf 134704738771093)) (lf 3490079)) (node (node (lf 2214731791) (lf 94566053838892) (lf 2214731791) (lf 2214731791)) (node (lf 101716973625493) (lf 1022401787874983958) (lf 101716973625493) (lf 101716973625493)) (node (lf 794701) (lf 8560009910810986151962) (lf 794701) (lf 794701)) (lf 3457393)) (node (node (lf 12416393365) (lf 8043735278220454035508) (lf 12416393365) (lf 12416393365)) (node (lf 69823216672799) (lf 7010429357724455305228) (lf 69823216672799) (lf 69823216672799)) (node (lf 108807751488355205487591464) (lf 8191291207615796346916) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 95666572345390)) (node (node (lf 2886000675) (lf 113257751363660) (lf 2886000675) (lf 2886000675)) (node (lf 6107553867) (lf 6493920524759159963662) (lf 6107553867) (lf 6107553867)) (lf 2007267) (lf 119855827910746))) (node (node (node (lf 581639) (lf 119855223881758) (lf 581639) (lf 581639)) (node (lf 8707709976289488437388) (lf 119854821277786) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122610110882003) (lf 7674674278363839266836) (lf 122610110882003) (lf 122610110882003)) (lf 3424565)) (node (node (lf 11879587985) (lf 95665028251694) (lf 11879587985) (lf 11879587985)) (node (lf 1515577) (lf 1022439171539320858) (lf 1515577) (lf 1515577)) (node (lf 69825364451359) (lf 8191210137324945391642) (lf 69825364451359) (lf 69825364451359)) (lf 3383707)) (node (node (lf 981886983751221386) (lf 102263037575222) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 855787295642878112) (lf 7010456379322219577356) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1941707) (lf 8560136023695180660784) (lf 1941707) (lf 1941707)) (lf 116557292929078)) (node (node (lf 1368103) (lf 119854284357708) (lf 1368103) (lf 1368103)) (node (lf 122609573945543) (lf 6493947546356924235790) (lf 122609573945543) (lf 122609573945543)) (lf 2007253) (lf 125353252077668))) (node (node (node (lf 1646737) (lf 8043591158634331406380) (lf 1646737) (lf 1646737)) (node (lf 1450033) (lf 8456634464) (lf 1450033) (lf 1450033)) (node (lf 9076798002144061472918) (lf 8191048005539336503318) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3342663)) (node (node (lf 14161240211) (lf 927837187193028654) (lf 14161240211) (lf 14161240211)) (node (lf 105016045559963) (lf 1044959919260631078) (lf 105016045559963) (lf 105016045559963)) (node (lf 843875) (lf 7969840204539308245024) (lf 843875) (lf 843875)) (lf 126452897726494)) (node (node (lf 499745) (lf 119855223881782) (lf 499745) (lf 499745)) (node (lf 98530627489893313900199942) (lf 7674584201973245181964) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941733) (lf 7969930291925018607676) (lf 1941733) (lf 1941733)) (lf 113258757996620)) (node (node (lf 3825541159) (lf 8456699980) (lf 3825541159) (lf 3825541159)) (node (lf 62127843434573) (lf 8191102044336818536462) (lf 62127843434573) (lf 62127843434573)) (lf 66527500640313) (lf 95661135872030))) (node (node (node (lf 774698310208405636) (lf 94565516804140) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12550824099) (lf 1022424876948422668) (lf 12550824099) (lf 12550824099)) (node (lf 104576584825607806998102042) (lf 8560136009401529499670) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3514795)) (node (node (lf 1253401) (lf 98964502659124) (lf 1253401) (lf 1253401)) (node (lf 1548475) (lf 5903597691702104670220) (lf 1548475) (lf 1548475)) (node (lf 108203214782563847118798886) (lf 6936768495413189017636) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 810743593928343557)) (node (node (lf 34636696870935) (lf 927843784262795322) (lf 34636696870935) (lf 34636696870935)) (node (lf 5973352521) (lf 7010609501709550452748) (lf 5973352521) (lf 5973352521)) (lf 131407076245678) (lf 113258758275150)) (node (node (lf 3154485291) (lf 963886874932985940) (lf 3154485291) (lf 3154485291)) (node (lf 14430150867) (lf 5903651739295679725588) (lf 14430150867) (lf 14430150867)) (lf 115457101795695841518534718) (lf 8456159262))))) (node (node (node (node (node (lf 286731) (lf 113254932774942) (lf 286731) (lf 286731)) (node (lf 11611234467) (lf 981901274516242516) (lf 11611234467) (lf 11611234467)) (node (lf 14430134419) (lf 8191048004439824875540) (lf 14430134419) (lf 14430134419)) (lf 3211529)) (node (node (lf 25840603766799) (lf 954857685445673004) (lf 25840603766799) (lf 25840603766799)) (node (lf 31339638579221) (lf 1044959917515800588) (lf 31339638579221) (lf 31339638579221)) (node (lf 122060489179290) (lf 7674728322658879438870) (lf 122060489179290) (lf 122060489179290)) (lf 3424615)) (node (node (lf 2214797333) (lf 954862082686812212) (lf 2214797333) (lf 2214797333)) (node (lf 1548461) (lf 6936615359831718608908) (lf 1548461) (lf 1548461)) (node (lf 9076870068535266394310) (lf 7010591500505180471332) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 95666437718062)) (node (node (lf 34636696838159) (lf 981886979791339578) (lf 34636696838159) (lf 34636696838159)) (node (lf 14564270279) (lf 8560136003903971360780) (lf 14564270279) (lf 14564270279)) (lf 13577312605488510795824) (lf 1026937272199315540))) (node (node (node (lf 106501) (lf 116555749425182) (lf 106501) (lf 106501)) (node (lf 90673421238057828838834188) (lf 981902374967394390) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 9002984002601856041108) (lf 8560027921910960783380) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3326245)) (node (node (lf 5435957261) (lf 94566456623148) (lf 5435957261) (lf 5435957261)) (node (lf 9002839869819446395028) (lf 1044959918186889238) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 69825498701915) (lf 7010555466210603302938) (lf 69825498701915) (lf 69825498701915)) (lf 3539315)) (node (node (lf 1269787) (lf 963869284357554228) (lf 1269787) (lf 1269787)) (node (lf 1564861) (lf 8559955859918876213260) (lf 1564861) (lf 1564861)) (node (lf 128108541313192) (lf 8560118003799113007142) (lf 128108541313192) (lf 128108541313192)) (lf 954862086109429812)) (node (node (lf 12013854883) (lf 1026937269984591948) (lf 12013854883) (lf 12013854883)) (node (lf 14698504331) (lf 7969660050658608447502) (lf 14698504331) (lf 14698504331)) (lf 2023603) (lf 8053850117))) (node (node (node (lf 79791760605869320014184452) (lf 1035953265466703902) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34637770711055) (lf 1026940570264436826) (lf 34637770711055) (lf 34637770711055)) (node (lf 119311441649815) (lf 8560136008302017871892) (lf 119311441649815) (lf 119311441649815)) (lf 3391803)) (node (node (lf 1543675923) (lf 837765195719196718) (lf 1543675923) (lf 1543675923)) (node (lf 66524279119897) (lf 1022418281220735008) (lf 66524279119897) (lf 66524279119897)) (node (lf 14967062734) (lf 8191093047033168429088) (lf 14967062734) (lf 14967062734)) (lf 3539327)) (node (node (lf 1812111373) (lf 7516815414) (lf 1812111373) (lf 1812111373)) (node (lf 8338874188302428700867) (lf 6789122472035066576908) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859787) (lf 8560136028093227171896) (lf 1859787) (lf 1859787)) (lf 8926462006)) (node (node (lf 88859811120685952352403462) (lf 7516979276) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 122609439695047) (lf 8191048001141289992206) (lf 122609439695047) (lf 122609439695047)) (lf 8523817079) (lf 8926511216))) (node (node (node (lf 9597722763) (lf 94563100704812) (lf 9597722763) (lf 9597722763)) (node (lf 11216124826914660876304) (lf 126452293828710) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 66526963769431) (lf 7674566193072293806102) (lf 66526963769431) (lf 66526963769431)) (lf 3424599)) (node (node (lf 810731505810817156) (lf 981880383795314734) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 855787295844221082) (lf 1022424880169648188) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1876069) (lf 8191210140623480274976) (lf 1876069) (lf 1876069)) (lf 94566925910060)) (node (node (lf 18144022454295) (lf 125352782102582) (lf 18144022454295) (lf 18144022454295)) (node (lf 127008023044291) (lf 7010510422517748121612) (lf 127008023044291) (lf 127008023044291)) (node (lf 8523751535) (lf 8560181067388035842110) (lf 8523751535) (lf 8523751535)) (lf 119855827861580)) (node (node (lf 7046897705) (lf 963883578411368526) (lf 7046897705) (lf 7046897705)) (node (lf 101553310987325458780586000) (lf 7674701296663068655630) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1040507) (lf 95665028186142)))) (node (node (node (node (lf 1204357) (lf 6443073566) (lf 1204357) (lf 1204357)) (node (lf 11745452171) (lf 1035944469373648980) (lf 11745452171) (lf 11745452171)) (node (lf 48933972369477) (lf 6936696429023057936404) (lf 48933972369477) (lf 48933972369477)) (lf 3326217)) (node (node (lf 81605370651179753903570950) (lf 954857687458938924) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 33538661720085) (lf 936826794463068174) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510305357) (lf 6493974574551758274586) (lf 6510305357) (lf 6510305357)) (lf 3391851)) (node (node (lf 5972959257) (lf 98963563315252) (lf 5972959257) (lf 5972959257)) (node (lf 34638576148511) (lf 8190993956846249820172) (lf 34638576148511) (lf 34638576148511)) (node (lf 9076870067985174806694) (lf 7674692301558441803812) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1026916381478387758)) (node (node (lf 86441664369572614550798358) (lf 102262098362426) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 15638012101) (lf 8191237151226128269324) (lf 15638012101) (lf 15638012101)) (lf 974931) (lf 116557159006292))) (node (node (node (lf 1155205) (lf 117654187327518) (lf 1155205) (lf 1155205)) (node (lf 103915728511117) (lf 117656200675414) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232775721031) (lf 6936768486617095995412) (lf 52232775721031) (lf 52232775721031)) (lf 3326247)) (node (node (lf 9731956877) (lf 810743596881182766) (lf 9731956877) (lf 9731956877)) (node (lf 34638441930791) (lf 1022418280818081818) (lf 34638441930791) (lf 34638441930791)) (node (lf 69825498701903) (lf 8191183115727181119514) (lf 69825498701903) (lf 69825498701903)) (lf 3424633)) (node (node (lf 50031738740763) (lf 981883683269722164) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564833) (lf 7010438364923710062604) (lf 1564833) (lf 1564833)) (node (lf 909387) (lf 6936804530807277813808) (lf 909387) (lf 909387)) (lf 98964972896308)) (node (node (lf 88253503491431971867082756) (lf 116556688949324) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7315497029) (lf 6493929531958414721038) (lf 7315497029) (lf 7315497029)) (lf 1108019663920054450) (lf 8926511200))) (node (node (node (lf 1646727) (lf 8456699934) (lf 1646727) (lf 1646727)) (node (lf 97318524477583) (lf 1035953265466703968) (lf 97318524477583) (lf 97318524477583)) (node (lf 135804653068487) (lf 8191291198819703324692) (lf 135804653068487) (lf 135804653068487)) (lf 3244349)) (node (node (lf 10403094675) (lf 963865983540887598) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 1022425977802244128) (lf 1531963) (lf 1531963)) (node (lf 6510338081) (lf 6936768493214165762080) (lf 6510338081) (lf 6510338081)) (lf 113258757996574)) (node (node (lf 221197) (lf 116554675683382) (lf 221197) (lf 221197)) (node (lf 97926681115943860034904068) (lf 7674566187574735667212) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1941613) (lf 8191291218610912624696) (lf 1941613) (lf 1941613)) (lf 954865384510095418)) (node (node (lf 8486285992611741450374) (lf 125351842578508) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 131406606491791) (lf 7010483402019495477262) (lf 131406606491791) (lf 131406606491791)) (lf 8523800679) (lf 94563100622878))) (node (node (node (lf 10403045515) (lf 837764096207568940) (lf 10403045515) (lf 10403045515)) (node (lf 797232803100295312) (lf 1022399588180606988) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 119311441764553) (lf 7305658333195195957270) (lf 119311441764553) (lf 119311441764553)) (lf 3342681)) (node (node (lf 47832447049751) (lf 95665028595758) (lf 47832447049751) (lf 47832447049751)) (node (lf 33539064504365) (lf 1022435875957178438) (lf 33539064504365) (lf 33539064504365)) (node (lf 107598678076771388835266596) (lf 7969930276531855818784) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 94567060471852)) (node (node (lf 18144022421519) (lf 954865381221695546) (lf 18144022421519) (lf 18144022421519)) (node (lf 1646665) (lf 7674638245168773726220) (lf 1646665) (lf 1646665)) (node (lf 7449927727) (lf 8191291225207982391364) (lf 7449927727) (lf 7449927727)) (lf 8926511180)) (node (node (lf 15637749927) (lf 1026933971449806926) (lf 15637749927) (lf 15637749927)) (node (lf 114912791167120) (lf 7674728318260832927758) (lf 114912791167120) (lf 114912791167120)) (lf 2007229) (lf 98962489376798)))) (node (node (node (node (lf 1597575) (lf 981897974504865822) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 1026937270790029396) (lf 1417261) (lf 1417261)) (node (lf 119311307530389) (lf 7969714097152671875092) (lf 119311307530389) (lf 119311307530389)) (lf 3227927)) (node (node (lf 7600842263877932630150) (lf 981879285223211052) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101716973740181) (lf 1022424877485293588) (lf 101716973740181) (lf 101716973740181)) (node (lf 745549) (lf 7674566195271317061658) (lf 745549) (lf 745549)) (lf 3375473)) (node (node (lf 12416393367) (lf 927840485727911988) (lf 12416393367) (lf 12416393367)) (node (lf 69823216705567) (lf 6493920523659648335884) (lf 69823216705567) (lf 69823216705567)) (node (lf 66528037642343) (lf 7674701308757696561188) (lf 66528037642343) (lf 66528037642343)) (lf 95665565057029)) (node (node (lf 10625756950164884619280) (lf 954876376337989708) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1663051) (lf 8560289126291302236172) (lf 1663051) (lf 1663051)) (lf 679987) (lf 1035945571099918422))) (node (node (node (lf 122887) (lf 1026940568519524382) (lf 122887) (lf 122887)) (node (lf 8707655931444491223180) (lf 1026940568519573594) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 103367511432038939215151126) (lf 8191147083631627206676) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3359023)) (node (node (lf 10805715085) (lf 954858784151748654) (lf 10805715085) (lf 10805715085)) (node (lf 93696104730989123407855654) (lf 1022425977399590938) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232909938719) (lf 8560136011600552755226) (lf 52232909938719) (lf 52232909938719)) (lf 3219847)) (node (node (lf 119857170497674) (lf 98964503003188) (lf 119857170497674) (lf 119857170497674)) (node (lf 1515697) (lf 6493947545257412608012) (lf 1515697) (lf 1515697)) (node (lf 109412288176133264657432618) (lf 7674692308155511570480) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 9060319286)) (node (node (lf 8412526037914533249156) (lf 117655797940300) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 100949364644900102929465414) (lf 8191029986742780477454) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 7852564565) (lf 125353386180708))) (node (node (node (lf 1646725) (lf 783720901618548780) (lf 1646725) (lf 1646725)) (node (lf 8781505959783715651750) (lf 126451354222688) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8191327264458147414166) (lf 7010456384819777716246) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3342661)) (node (node (lf 12013723795) (lf 95665028431918) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550600218) (lf 1044959918857977888) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510223393) (lf 8191147090228696973344) (lf 6510223393) (lf 6510223393)) (lf 6442696709)) (node (node (lf 270357) (lf 119853210615862) (lf 270357) (lf 270357)) (node (lf 1026937276495052932) (lf 6493992581253686394892) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315693645) (lf 7969849227131725791292) (lf 7315693645) (lf 7315693645)) (lf 102263641997370)) (node (node (lf 1384489) (lf 126451891093580) (lf 1384489) (lf 1384489)) (node (lf 8781650092566125265038) (lf 8191075022739054264334) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 7986667575) (lf 94566053412894))) (node (node (node (lf 13624369291) (lf 981879282807177260) (lf 13624369291) (lf 13624369291)) (node (lf 3959873587) (lf 1022418279878557708) (lf 3959873587) (lf 3959873587)) (node (lf 119311374549144) (lf 7010609507207108591638) (lf 119311374549144) (lf 119311374549144)) (lf 3539291)) (node (node (lf 963853893275631750) (lf 95665968250926) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1423171021246464044) (lf 1022439175700070488) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 9003074083391570215076) (lf 8560262115688654241824) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 94565516541959)) (node (node (lf 52229017165839) (lf 102262098198586) (lf 52229017165839) (lf 52229017165839)) (node (lf 5436416069) (lf 6936804511016068513804) (lf 5436416069) (lf 5436416069)) (node (lf 16040911055) (lf 8191327260602071187536) (lf 16040911055) (lf 16040911055)) (lf 981897977524863054)) (node (node (lf 12416589993) (lf 113258154295374) (lf 12416589993) (lf 12416589993)) (node (lf 6107603027) (lf 6789077440436839301140) (lf 6107603027) (lf 6107603027)) (lf 14093884496544902529086) (lf 119852807667742)))) (node (node (node (node (lf 1335443) (lf 963886874261880862) (lf 1335443) (lf 1335443)) (node (lf 33538393350157) (lf 116556689244244) (lf 33538393350157) (lf 33538393350157)) (node (lf 134704470204565) (lf 6936714443421567451156) (lf 134704470204565) (lf 134704470204565)) (lf 3522847)) (node (node (lf 3288473615) (lf 94566456492076) (lf 3288473615) (lf 3288473615)) (node (lf 103915996881045) (lf 1022405086409916438) (lf 103915996881045) (lf 103915996881045)) (node (lf 696397) (lf 6936714446720102334490) (lf 696397) (lf 696397)) (lf 3482023)) (node (node (lf 14563877013) (lf 954862083492184116) (lf 14563877013) (lf 14563877013)) (node (lf 69823216607263) (lf 7305577262904345001996) (lf 69823216607263) (lf 69823216607263)) (node (lf 128108608659625) (lf 8560289139485441769508) (lf 128108608659625) (lf 128108608659625)) (lf 837768495663366196)) (node (node (lf 11208532131) (lf 113258154016844) (lf 11208532131) (lf 11208532131)) (node (lf 13893198019) (lf 6789068429939049660430) (lf 13893198019) (lf 13893198019)) (lf 2007251) (lf 119855828156506))) (node (node (node (lf 1171591) (lf 125351037239326) (lf 1171591) (lf 1171591)) (node (lf 1433647) (lf 119855223930970) (lf 1433647) (lf 1433647)) (node (lf 122610110881991) (lf 8560117993903508357140) (lf 122610110881991) (lf 122610110881991)) (lf 3473717)) (node (node (lf 14027071633) (lf 95665565122606) (lf 14027071633) (lf 14027071633)) (node (lf 31339772813337) (lf 1044959918455324698) (lf 31339772813337) (lf 31339772813337)) (node (lf 69825364418591) (lf 8560145018799807512602) (lf 69825364418591) (lf 69825364418591)) (lf 3408255)) (node (node (lf 2214813717) (lf 116553870311478) (lf 2214813717) (lf 2214813717)) (node (lf 4765294659) (lf 7674539165976971395084) (lf 4765294659) (lf 4765294659)) (node (lf 1941675) (lf 8560145030894435418160) (lf 1941675) (lf 1941675)) (lf 8926265398)) (node (node (lf 30239724216359) (lf 119854821228620) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912858267791) (lf 6789095451536813932558) (lf 114912858267791) (lf 114912858267791)) (lf 2007221) (lf 125353386295396))) (node (node (node (lf 1384601) (lf 810742497369554988) (lf 1384601) (lf 1384601)) (node (lf 62125695688749) (lf 8456700000) (lf 62125695688749) (lf 62125695688749)) (node (lf 9076798001593970114710) (lf 6051252714582900473878) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3408207)) (node (node (lf 1220629) (lf 8043735274921919152174) (lf 1220629) (lf 1220629)) (node (lf 103916399648923) (lf 1044959919931719728) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876195) (lf 8191201133424225517600) (lf 1876195) (lf 1876195)) (lf 9060614174)) (node (node (lf 4093812749) (lf 125351037239350) (lf 4093812749) (lf 4093812749)) (node (lf 98531217785703672605851654) (lf 7969732107153134878732) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676909) (lf 8191327249606954909756) (lf 15906676909) (lf 15906676909)) (lf 116557158711372)) (node (node (lf 7046766631) (lf 954876377143345230) (lf 7046766631) (lf 7046766631)) (node (lf 62128917192783) (lf 7010555459613533536270) (lf 62128917192783) (lf 62128917192783)) (lf 13872496543863466164312) (lf 95662612267038))) (node (node (node (lf 79174300680324) (lf 94566053675052) (lf 79174300680324) (lf 79174300680324)) (node (lf 12550824083) (lf 1022425976460066828) (lf 12550824083) (lf 12550824083)) (node (lf 122610245066907) (lf 7674701301061115166742) (lf 122610245066907) (lf 122610245066907)) (lf 3375461)) (node (node (lf 1677910037) (lf 837768493180338228) (lf 1677910037) (lf 1677910037)) (node (lf 103916399665325) (lf 6051171644292049518604) (lf 103916399665325) (lf 103916399665325)) (node (lf 131407277777095) (lf 7969786163542802956324) (lf 131407277777095) (lf 131407277777095)) (lf 810743599364210734)) (node (node (lf 52228882915351) (lf 927843785336537146) (lf 52228882915351) (lf 52228882915351)) (node (lf 7047094345) (lf 7231970430594467725324) (lf 7047094345) (lf 7047094345)) (lf 62129856716849) (lf 113258758340686)) (node (node (lf 3959791659) (lf 963886876006727764) (lf 3959791659) (lf 3959791659)) (node (lf 14698586323) (lf 6493947549655459119124) (lf 14698586323) (lf 14698586323)) (lf 3293443) (lf 102259682131998))))) (node (node (node (node (node (lf 548875) (lf 116553870311454) (lf 548875) (lf 548875)) (node (lf 12550774955) (lf 981901275053113428) (lf 12550774955) (lf 12550774955)) (node (lf 14698569923) (lf 8559982885914686996500) (lf 14698569923) (lf 14698569923)) (lf 3227913)) (node (node (lf 25840603750411) (lf 8412670155297269645356) (lf 25840603750411) (lf 25840603750411)) (node (lf 33538930286629) (lf 1022399588314824718) (lf 33538930286629) (lf 33538930286629)) (node (lf 120410617757850) (lf 8191246163922941165590) (lf 120410617757850) (lf 120410617757850)) (lf 3457383)) (node (node (lf 3825410069) (lf 963869282075770932) (lf 3825410069) (lf 3825410069)) (node (lf 12685058221) (lf 7010402336126691033100) (lf 12685058221) (lf 12685058221)) (node (lf 9076870068535266394278) (lf 7231952429390097743908) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 954858787440328750)) (node (node (lf 52228882882575) (lf 981886981401952314) (lf 52228882882575) (lf 52228882882575)) (node (lf 15638012103) (lf 7674701295563557027852) (lf 15638012103) (lf 15638012103)) (lf 13577312604388730732592) (lf 116555749425157))) (node (node (node (lf 172037) (lf 116556286296094) (lf 172037) (lf 172037)) (node (lf 97318390292621) (lf 1026938369496318038) (lf 97318390292621) (lf 97318390292621)) (node (lf 1098995421161226388) (lf 6494001592850987663380) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3162407)) (node (node (lf 3288604689) (lf 94566456688684) (lf 3288604689) (lf 3288604689)) (node (lf 9002857884217955877012) (lf 1022405086678351898) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332690034719) (lf 7674638252865355120666) (lf 53332690034719) (lf 53332690034719)) (lf 3252619)) (node (node (lf 3959676955) (lf 981883681256456244) (lf 3959676955) (lf 3959676955)) (node (lf 12819308705) (lf 5903633720499123699724) (lf 12819308705) (lf 12819308705)) (node (lf 128108407095464) (lf 7674692302657953431590) (lf 128108407095464) (lf 128108407095464)) (lf 98965106982964)) (node (node (lf 12013887651) (lf 1035944469373550668) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921925) (lf 5682272792713718054926) (lf 44535388921925) (lf 44535388921925)) (lf 1859795) (lf 8926462048))) (node (node (node (lf 1187975) (lf 125352379449374) (lf 1187975) (lf 1187975)) (node (lf 91277957943850287122169894) (lf 1035947769116541018) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 135804250415255) (lf 8191210134026410508308) (lf 135804250415255) (lf 135804250415255)) (lf 3440955)) (node (node (lf 1812111379) (lf 837765196658720814) (lf 1812111379) (lf 1812111379)) (node (lf 11511025036863824265240) (lf 1022420480244023328) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14967029966) (lf 6494001599448057430048) (lf 14967029966) (lf 14967029966)) (lf 98965106622494)) (node (node (lf 4093861909) (lf 8053686326) (lf 4093861909) (lf 4093861909)) (node (lf 1613893) (lf 6936696424625011425292) (lf 1613893) (lf 1613893)) (node (lf 1859755) (lf 7674701319752812838968) (lf 1859755) (lf 1859755)) (lf 8926511158)) (node (node (lf 127005338443943) (lf 8053850188) (lf 127005338443943) (lf 127005338443943)) (node (lf 122609439694991) (lf 6051252710184853962766) (lf 122609439694991) (lf 122609439694991)) (lf 8121147495) (lf 8926511224))) (node (node (node (lf 10403029131) (lf 954857684640120876) (lf 10403029131) (lf 10403029131)) (node (lf 11879702701) (lf 126452293894246) (lf 11879702701) (lf 11879702701)) (node (lf 66526963769429) (lf 7969714098252183502870) (lf 66526963769429) (lf 66526963769429)) (lf 3227993)) (node (node (lf 954846693886673028) (lf 981880384332185646) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 855787295844155546) (lf 1044959920737026108) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 57731139018789) (lf 8560145022098342395936) (lf 57731139018789) (lf 57731139018789)) (lf 837764097616855084)) (node (node (lf 18144022454287) (lf 126451891093558) (lf 18144022454287) (lf 18144022454287)) (node (lf 127008023109831) (lf 6789194529629104635916) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211023) (lf 8191291221909447508030) (lf 7584211023) (lf 7584211023)) (lf 9060483148)) (node (node (lf 11342766245) (lf 981897974907617358) (lf 11342766245) (lf 11342766245)) (node (lf 101553901350691461164236816) (lf 7969849201842958352398) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 1007707) (lf 95665565057054)))) (node (node (node (node (lf 1138823) (lf 7516815390) (lf 1138823) (lf 1138823)) (node (lf 12550758563) (lf 116555749523540) (lf 12550758563) (lf 12550758563)) (node (lf 48933972369429) (lf 7010483405318030360596) (lf 48933972369429) (lf 48933972369429)) (lf 3244303)) (node (node (lf 81605370723237347941498886) (lf 963864886311043116) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 93091568025198314593337380) (lf 1022431474152505358) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 794715) (lf 6789122479731647971354) (lf 794715) (lf 794715)) (lf 3441003)) (node (node (lf 5973155865) (lf 98964100186164) (lf 5973155865) (lf 5973155865)) (node (lf 69823216705591) (lf 5682263784414951669772) (lf 69823216705591) (lf 69823216705591)) (node (lf 1908841) (lf 7969840206738331500580) (lf 1908841) (lf 1908841)) (lf 95665028186117)) (node (node (lf 86441664369572614550798350) (lf 102262635233338) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 14564335817) (lf 8191291194421656813580) (lf 14564335817) (lf 14564335817)) (lf 974899) (lf 116557159055444))) (node (node (node (lf 1220741) (lf 117655261069342) (lf 1220741) (lf 1220741)) (node (lf 103915460010125) (lf 117655798153302) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232775720983) (lf 7010555462912068419604) (lf 52232775720983) (lf 52232775720983)) (lf 3375405)) (node (node (lf 10805715087) (lf 810743598894448686) (lf 10805715087) (lf 10805715087)) (node (lf 34638441930775) (lf 846761398985261082) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332689936415) (lf 7010609509406131847194) (lf 53332689936415) (lf 53332689936415)) (lf 3449251)) (node (node (lf 120409073868947) (lf 1026919677798645812) (lf 120409073868947) (lf 120409073868947)) (node (lf 1548473) (lf 7674521151578461880332) (lf 1548473) (lf 1548473)) (node (lf 909355) (lf 7231952435987167510576) (lf 909355) (lf 909355)) (lf 98964972961844)) (node (node (lf 125906229502117) (lf 117654187327564) (lf 125906229502117) (lf 125906229502117)) (node (lf 5167947789) (lf 7010438366023221690382) (lf 5167947789) (lf 5167947789)) (lf 8121131109) (lf 9060728928))) (node (node (node (lf 1187973) (lf 783720896786710572) (lf 1187973) (lf 1187973)) (node (lf 105015240155279) (lf 125351842578528) (lf 105015240155279) (lf 105015240155279)) (node (lf 122609976533143) (lf 8560289130689348747284) (lf 122609976533143) (lf 122609976533143)) (lf 3309885)) (node (node (lf 12013707411) (lf 981880382318805038) (lf 12013707411) (lf 12013707411)) (node (lf 34638710399003) (lf 1022431475360464928) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332690018337) (lf 7010555469509138186272) (lf 53332690018337) (lf 53332690018337)) (lf 116557292929054)) (node (node (lf 499739) (lf 116556688949302) (lf 499739) (lf 499739)) (node (lf 954873085387358340) (lf 7969714092754625363980) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7584194661) (lf 8560289150480558047288) (lf 7584194661) (lf 7584194661)) (lf 102263641866298)) (node (node (lf 1035920284480454790) (lf 125352379449420) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8191291231262545068174) (lf 7231844330904412749838) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 8523800663) (lf 981879282806915102))) (node (node (node (lf 11476787339) (lf 837764097147093036) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 1022401787203895308) (lf 1466419) (lf 1466419)) (node (lf 119311441764505) (lf 7674593214670058078230) (lf 119311441764505) (lf 119311441764505)) (lf 3359067)) (node (node (lf 84022336846697872777953286) (lf 95665565466670) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4094124085) (lf 1022439174492110918) (lf 4094124085) (lf 4094124085)) (node (lf 9003074085041039229124) (lf 8191291205416773091360) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 1026915281966759980)) (node (node (lf 34636831121431) (lf 963872580610654266) (lf 34636831121431) (lf 34636831121431)) (node (lf 4899528773) (lf 7969786150348663422988) (lf 4899528773) (lf 4899528773)) (node (lf 8523735119) (lf 8560226106682844512324) (lf 8523735119) (lf 8523735119)) (lf 9060728908)) (node (node (lf 11879653541) (lf 113257214640206) (lf 11879653541) (lf 11879653541)) (node (lf 14027391120) (lf 7674737325460087685134) (lf 14027391120) (lf 14027391120)) (lf 1941693) (lf 98963563118622)))) (node (node (node (node (lf 1204363) (lf 113256140750878) (lf 1204363) (lf 1204363)) (node (lf 33538124898341) (lf 1026937271729553492) (lf 33538124898341) (lf 33538124898341)) (node (lf 117112149942421) (lf 8191075026037589147668) (lf 117112149942421) (lf 117112149942421)) (lf 3277079)) (node (node (lf 927837190347636870) (lf 1026915279752134700) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 103915996995733) (lf 1022435872601735188) (lf 103915996995733) (lf 103915996995733)) (node (lf 6510256205) (lf 7969714100451206758426) (lf 6510256205) (lf 6510256205)) (lf 3408241)) (node (node (lf 14563877015) (lf 927840486801653812) (lf 14563877015) (lf 14563877015)) (node (lf 34638307647519) (lf 6789068428839538032652) (lf 34638307647519) (lf 34638307647519)) (node (lf 66528037642341) (lf 8560145024297365651492) (lf 66528037642341) (lf 66528037642341)) (lf 95666438078510)) (node (node (lf 10805772432) (lf 1026933971449659468) (lf 10805772432) (lf 10805772432)) (node (lf 5302231115) (lf 6051198666989325418510) (lf 5302231115) (lf 5302231115)) (lf 111830139851395718072385586) (lf 117656804786262))) (node (node (node (lf 188423) (lf 119854284357662) (lf 188423) (lf 188423)) (node (lf 8707709976289488486540) (lf 1035947767908532314) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 103367511432038939215052822) (lf 6936804515414115024916) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3457327)) (node (node (lf 11879456909) (lf 981880382318624814) (lf 11879456909) (lf 11879456909)) (node (lf 93696104730989123407855638) (lf 1022431474957811738) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 69825364451407) (lf 7674701303260138422298) (lf 69825364451407) (lf 69825364451407)) (lf 3416479)) (node (node (lf 119859250946194) (lf 102259682132022) (lf 119859250946194) (lf 119859250946194)) (node (lf 1515681) (lf 6789095450437302304780) (lf 1515681) (lf 1515681)) (node (lf 1958125) (lf 7969840213335401267248) (lf 1958125) (lf 1958125)) (lf 113258757996598)) (node (node (lf 8412526040113556504708) (lf 117656200593484) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 100949364644900102929465358) (lf 5903651735997144842254) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7852564533) (lf 125353252028516))) (node (node (node (lf 1253521) (lf 810742496027377708) (lf 1253521) (lf 1253521)) (node (lf 8781505959783715651726) (lf 126451891093600) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 9076798002144061571222) (lf 7674539171474529533974) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162439)) (node (node (lf 14161207443) (lf 95665565302830) (lf 14161207443) (lf 14161207443)) (node (lf 94905178115550791936065562) (lf 1022420480512458788) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12986944728738332016672) (lf 8191183119025716002848) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 9060483102)) (node (node (lf 4093911053) (lf 1026940568519524406) (lf 4093911053) (lf 4093911053)) (node (lf 1026937276696404100) (lf 6789140486433576091660) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7315693613) (lf 8191210156016643063868) (lf 7315693613) (lf 7315693613)) (lf 102263507845178)) (node (node (lf 2751782949) (lf 8053981260) (lf 2751782949) (lf 2751782949)) (node (lf 8781650092016033906830) (lf 6936723447322287325198) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16577781975) (lf 94566456066078))) (node (node (node (lf 1155085) (lf 94564443062316) (lf 1155085) (lf 1155085)) (node (lf 12550840499) (lf 846753702403866636) (lf 12550840499) (lf 12550840499)) (node (lf 119311240331416) (lf 7674692293861860409366) (lf 119311240331416) (lf 119311240331416)) (lf 3318163)) (node (node (lf 117657945956486) (lf 981883680853508148) (lf 117657945956486) (lf 117657945956486)) (node (lf 12685107381) (lf 1044959922616074328) (lf 12685107381) (lf 12685107381)) (node (lf 1892455) (lf 8560289137286418513952) (lf 1892455) (lf 1892455)) (lf 94566926450732)) (node (node (lf 52231030448159) (lf 102262635069498) (lf 52231030448159) (lf 52231030448159)) (node (lf 5973286981) (lf 7231952416195958210572) (lf 5973286981) (lf 5973286981)) (node (lf 16040911023) (lf 8560262142076933308496) (lf 16040911023) (lf 16040911023)) (lf 113258758144078)) (node (node (lf 15637815465) (lf 113258154360910) (lf 15637815465) (lf 15637815465)) (node (lf 6107619411) (lf 7010438369321756573716) (lf 6107619411) (lf 6107619411)) (lf 14093884496544902398014) (lf 6442893342)))) (node (node (node (node (lf 1597587) (lf 981901273039798302) (lf 1597587) (lf 1597587)) (node (lf 33538124849165) (lf 981902372954128470) (lf 33538124849165) (lf 33538124849165)) (node (lf 1098997070630109380) (lf 7010501419716539875348) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3244321)) (node (node (lf 5435957263) (lf 1026915280557473836) (lf 5435957263) (lf 5435957263)) (node (lf 6936804533563976614036) (lf 1022425977131155478) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1826911) (lf 7010510430214329516058) (lf 1826911) (lf 1826911)) (lf 3359091)) (node (node (lf 12416458905) (lf 8412670159695316156468) (lf 12416458905) (lf 12416458905)) (node (lf 12819325103) (lf 7674512144379207122956) (lf 12819325103) (lf 12819325103)) (node (lf 128108541542600) (lf 6789194543922755797030) (lf 128108541542600) (lf 128108541542600)) (lf 98965106819124)) (node (node (lf 11476967587) (lf 963886874261880908) (lf 11476967587) (lf 11476967587)) (node (lf 14698537163) (lf 6936642382528994508814) (lf 14698537163) (lf 14698537163)) (lf 2007219) (lf 125353386082400))) (node (node (node (lf 1237127) (lf 7516979230) (lf 1237127) (lf 1237127)) (node (lf 34637904994343) (lf 8486529214475047567450) (lf 34637904994343) (lf 34637904994343)) (node (lf 135804653084887) (lf 7010609506107596963860) (lf 135804653084887) (lf 135804653084887)) (lf 3424567)) (node (node (lf 14027202705) (lf 95665967775790) (lf 14027202705) (lf 14027202705)) (node (lf 66524279136309) (lf 1022407286104293408) (lf 66524279136309) (lf 66524279136309)) (node (lf 69825364353055) (lf 7969930273233320935450) (lf 69825364353055) (lf 69825364353055)) (lf 3441023)) (node (node (lf 2214813709) (lf 119852807847990) (lf 2214813709) (lf 2214813709)) (node (lf 5570601027) (lf 8191048000041778364428) (lf 5570601027) (lf 5570601027)) (node (lf 1958115) (lf 7969930285327948841008) (lf 1958115) (lf 1958115)) (lf 9060483126)) (node (node (lf 30239724199971) (lf 119855223881804) (lf 30239724199971) (lf 30239724199971)) (node (lf 131406606508239) (lf 7010456380421731205134) (lf 131406606508239) (lf 131406606508239)) (lf 16443547861) (lf 126452763656294))) (node (node (node (lf 1646745) (lf 810742498443296812) (lf 1646745) (lf 1646745)) (node (lf 62125695688721) (lf 1035953267077333092) (lf 62125695688721) (lf 62125695688721)) (node (lf 1777753) (lf 6493974572352735019030) (lf 1777753) (lf 1777753)) (lf 3457359)) (node (node (lf 5704687637) (lf 954858784957300782) (lf 5704687637) (lf 5704687637)) (node (lf 105015911276699) (lf 1022435875017654328) (lf 105015911276699) (lf 105015911276699)) (node (lf 1892579) (lf 8560136014899087638560) (lf 1892579) (lf 1892579)) (lf 9060679710)) (node (node (lf 172045) (lf 7516979254) (lf 172045) (lf 172045)) (node (lf 98531217821732469624815622) (lf 8191093036038052151308) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941677) (lf 8560289152679581302844) (lf 1941677) (lf 1941677)) (lf 116557292929100)) (node (node (lf 7046766629) (lf 8412679181188222074958) (lf 7046766629) (lf 7046766629)) (node (lf 62127843418185) (lf 7674638246268285353998) (lf 62127843418185) (lf 62127843418185)) (lf 13872496543863466164280) (lf 954858784151683102))) (node (node (node (lf 94567463469188) (lf 94566456328236) (lf 94567463469188) (lf 94567463469188)) (node (lf 837768498751226002) (lf 1022431474018287628) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 122610245001371) (lf 7969849206241004863510) (lf 122610245001371) (lf 122610245001371)) (lf 3391845)) (node (node (lf 2214797335) (lf 837768494254080052) (lf 2214797335) (lf 2214797335)) (node (lf 12685107381) (lf 6124958620587021942796) (lf 12685107381) (lf 12685107381)) (node (lf 135805324288167) (lf 8191147092427720228900) (lf 135805324288167) (lf 135805324288167)) (lf 95666437537838)) (node (node (lf 34636696870927) (lf 954865382027067450) (lf 34636696870927) (lf 34636696870927)) (node (lf 7047159881) (lf 7674692288364302270476) (lf 7047159881) (lf 7047159881)) (lf 62129454063665) (lf 116554675683333)) (node (node (lf 3959808043) (lf 981901273442500692) (lf 3959808043) (lf 3959808043)) (node (lf 14295916739) (lf 6936669407425293664276) (lf 14295916739) (lf 14295916739)) (lf 3514795) (lf 102261024309278))))) (node (node (node (node (node (lf 286739) (lf 117653516156958) (lf 286739) (lf 286739)) (node (lf 11745452195) (lf 981901275455766612) (lf 11745452195) (lf 11745452195)) (node (lf 14698569875) (lf 6493974571253223391252) (lf 14698569875) (lf 14698569875)) (lf 3260681)) (node (node (lf 43433863667727) (lf 954857686519414828) (lf 43433863667727) (lf 43433863667727)) (node (lf 33538930286613) (lf 1022401787338113038) (lf 33538930286613) (lf 33538930286613)) (node (lf 999919527894007962) (lf 8191291199919214952470) (lf 999919527894007962) (lf 999919527894007962)) (lf 3309929)) (node (node (lf 5972893717) (lf 98962489573428) (lf 5972893717) (lf 5972893717)) (node (lf 1564735) (lf 7231763265011608305676) (lf 1564735) (lf 1564735)) (node (lf 8781695141208057757862) (lf 7674674287159932289060) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 981880385204600878)) (node (node (lf 52231030431767) (lf 1026922976333529146) (lf 52231030431767) (lf 52231030431767)) (node (lf 14027399365) (lf 8191210129628363997196) (lf 14027399365) (lf 14027399365)) (lf 958547) (lf 116557158940756))) (node (node (node (lf 303109) (lf 116556688949278) (lf 303109) (lf 303109)) (node (lf 103915728511141) (lf 117655261151318) (lf 103915728511141) (lf 103915728511141)) (node (lf 1098997070629994644) (lf 7010510426915794632724) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3227943)) (node (node (lf 5436088337) (lf 810743594062610478) (lf 5436088337) (lf 5436088337)) (node (lf 9002857885867424645268) (lf 1022407285701640218) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 69825498701911) (lf 7969786158045244817434) (lf 69825498701911) (lf 69825498701911)) (lf 3375481)) (node (node (lf 6107160603) (lf 8412697181293080428596) (lf 6107160603) (lf 6107160603)) (node (lf 1564857) (lf 6493929530858903093260) (lf 1564857) (lf 1564857)) (node (lf 892971) (lf 7674701309857208188966) (lf 892971) (lf 892971)) (lf 1026919680013271092)) (node (node (lf 1351717) (lf 116555749425228) (lf 1351717) (lf 1351717)) (node (lf 5436448837) (lf 5903633721598635327502) (lf 5436448837) (lf 5436448837)) (lf 1859763) (lf 8053850119))) (node (node (node (lf 1253511) (lf 126451891093534) (lf 1253511) (lf 1253511)) (node (lf 91277957943850287122169870) (lf 119855224062042) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122609976631495) (lf 8560145015501272629268) (lf 122609976631495) (lf 122609976631495)) (lf 3473723)) (node (node (lf 1812127763) (lf 927837185985052718) (lf 1812127763) (lf 1812127763)) (node (lf 11511308765289616048152) (lf 1022421579755667488) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6510338137) (lf 6789149504627947126816) (lf 6510338137) (lf 6510338137)) (lf 9060139038)) (node (node (lf 221205) (lf 8456339510) (lf 221205) (lf 221205)) (node (lf 55531042086981) (lf 7010483400919983849484) (lf 55531042086981) (lf 55531042086981)) (node (lf 1663147) (lf 8560145035292481929272) (lf 1663147) (lf 1663147)) (lf 9060728886)) (node (node (lf 127005338427555) (lf 8456503372) (lf 127005338427555) (lf 127005338427555)) (node (lf 131406606491847) (lf 6493974567954688507918) (lf 131406606491847) (lf 131406606491847)) (lf 8121147479) (lf 94561624227870))) (node (node (node (lf 11476770955) (lf 981879282806997036) (lf 11476770955) (lf 11476770955)) (node (lf 11879686313) (lf 8456700016) (lf 11879686313) (lf 11879686313)) (node (lf 103971162662587912732344344) (lf 8191075027137100775446) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3277145)) (node (node (lf 954862087049461892) (lf 981880384734838830) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 846779546229620890) (lf 1022439173955239998) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 107598678076773038304280644) (lf 7674728328156437577760) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 954857687928700972)) (node (node (lf 34636831121435) (lf 8456634422) (lf 34636831121435) (lf 34636831121435)) (node (lf 8486430125394151096454) (lf 6936768482219049484300) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584210991) (lf 8560226103384309628990) (lf 7584210991) (lf 7584210991)) (lf 9060614220)) (node (node (lf 11879653543) (lf 981897976518230094) (lf 11879653543) (lf 11879653543)) (node (lf 14027440328) (lf 8191210130727875624974) (lf 14027440328) (lf 14027440328)) (lf 1007675) (lf 98959670804510)))) (node (node (node (node (lf 1204359) (lf 8053686302) (lf 1204359) (lf 1204359)) (node (lf 12550758539) (lf 116556286394452) (lf 12550758539) (lf 12550758539)) (node (lf 46734814781461) (lf 7305631310497920057364) (lf 46734814781461) (lf 46734814781461)) (lf 3260687)) (node (node (lf 783705509597364358) (lf 981879283209945132) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93091568025198314593337364) (lf 1022401787740766228) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6107603021) (lf 6936696432321592819738) (lf 6107603021) (lf 6107603021)) (lf 3457387)) (node (node (lf 10268893333) (lf 98964502839348) (lf 10268893333) (lf 10268893333)) (node (lf 34638576082975) (lf 5903624713299868942348) (lf 34638576082975) (lf 34638576082975)) (node (lf 62129454243941) (lf 8191201135623248773156) (lf 62129454243941) (lf 62129454243941)) (lf 95666438012974)) (node (node (lf 1318945) (lf 102263037886522) (lf 1318945) (lf 1318945)) (node (lf 15638077641) (lf 8560226075896518934540) (lf 15638077641) (lf 15638077641)) (lf 811091) (lf 117656804655190))) (node (node (node (lf 1351813) (lf 117656200593438) (lf 1351813) (lf 1351813)) (node (lf 6936768500368374268044) (lf 117656200806486) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48934106488855) (lf 7674638249566820237332) (lf 48934106488855) (lf 48934106488855)) (lf 3440941)) (node (node (lf 11879456911) (lf 837765192095285294) (lf 11879456911) (lf 11879456911)) (node (lf 31339772698647) (lf 1022420479841370138) (lf 31339772698647) (lf 31339772698647)) (node (lf 69825498701855) (lf 7674692296060883664922) (lf 69825498701855) (lf 69825498701855)) (lf 3473785)) (node (node (lf 120409073868939) (lf 98963563479092) (lf 120409073868939) (lf 120409073868939)) (node (lf 1548465) (lf 8191029985643268849676) (lf 1548465) (lf 1548465)) (node (lf 811051) (lf 8560118009296671146032) (lf 811051) (lf 811051)) (lf 98965107179572)) (node (node (lf 6641602578041397330052) (lf 1026938369496236108) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1695823) (lf 7674521152677973508110) (lf 1695823) (lf 1695823)) (lf 8121131093) (lf 1035953267681312868))) (node (node (node (lf 1253509) (lf 6862972516317008347180) (lf 1253509) (lf 1253509)) (node (lf 96218744414351) (lf 125352379449440) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804653068439) (lf 5903651740395191353366) (lf 135804653068439) (lf 135804653068439)) (lf 3350935)) (node (node (lf 14161191059) (lf 95663954690094) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550665770) (lf 1022435873407041568) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510288977) (lf 7674638256163890004000) (lf 6510288977) (lf 6510288977)) (lf 117656804573214)) (node (node (lf 2214764557) (lf 981902372551442486) (lf 2214764557) (lf 2214764557)) (node (lf 1026930679425286276) (lf 8191075021639542636556) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7584194637) (lf 7231979464182001549372) (lf 7584194637) (lf 7584194637)) (lf 1026922978548154426)) (node (node (lf 1035923583082487942) (lf 125352782102604) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8781587041621250719886) (lf 7674566188674247294990) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 8523800631) (lf 94564442800158))) (node (node (node (lf 13624270987) (lf 954857684640301100) (lf 13624270987) (lf 13624270987)) (node (lf 3691421747) (lf 1022405085738827788) (lf 3691421747) (lf 3691421747)) (node (lf 119311374647496) (lf 7010555464011580047382) (lf 119311374647496) (lf 119311374647496)) (lf 3391835)) (node (node (lf 84023517438318590189256710) (lf 95665968119854) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4094124077) (lf 1022435876628267088) (lf 4094124077) (lf 4094124077)) (node (lf 9003074085041039229092) (lf 8560226086891635212320) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 1035922479140667399)) (node (node (lf 52229017165847) (lf 981886979388571706) (lf 52229017165847) (lf 52229017165847)) (node (lf 5436416071) (lf 8191147079233580695564) (lf 5436416071) (lf 5436416071)) (node (lf 8523735087) (lf 8560262135479863541828) (lf 8523735087) (lf 8523735087)) (lf 954876379760590926)) (node (node (lf 12416524453) (lf 113257751511118) (lf 12416524453) (lf 12416524453)) (node (lf 1728595) (lf 8191291195521168441358) (lf 1728595) (lf 1728595)) (lf 16376496316) (lf 102258474139678)))) (node (node (node (node (lf 1335435) (lf 113257214492702) (lf 1335435) (lf 1335435)) (node (lf 33538393350181) (lf 116556286525524) (lf 33538393350181) (lf 33538393350181)) (node (lf 119311307415701) (lf 8560009907512451268628) (lf 119311307415701) (lf 119311307415701)) (lf 3293463)) (node (node (lf 1140973581) (lf 94565516967980) (lf 1140973581) (lf 1140973581)) (node (lf 103916265447573) (lf 1044959918052671508) (lf 103916265447573) (lf 103916265447573)) (node (lf 794709) (lf 8191075029336124031002) (lf 794709) (lf 794709)) (lf 3441009)) (node (node (lf 10805780629) (lf 7896161325630509187124) (lf 10805780629) (lf 10805780629)) (node (lf 69823216672815) (lf 6936642381429482881036) (lf 69823216672815) (lf 69823216672815)) (node (lf 108807751456828358694338600) (lf 8560172045895129923620) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 95666438127662)) (node (node (lf 2617548835) (lf 113257214492748) (lf 2617548835) (lf 2617548835)) (node (lf 6107537483) (lf 6124985643284297842702) (lf 6107537483) (lf 6107537483)) (lf 2023669) (lf 117656804851798))) (node (node (node (lf 319495) (lf 119854821228574) (lf 319495) (lf 319495)) (node (lf 8707709974640019669132) (lf 119854284406874) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 103367511432038389123694614) (lf 7010591491709087449108) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3309873)) (node (node (lf 14026940557) (lf 95663954509870) (lf 14026940557) (lf 14026940557)) (node (lf 93696104730988573316399126) (lf 1022435873004388378) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 52232909873183) (lf 7969849208440028119066) (lf 52232909873183) (lf 52232909873183)) (lf 3359103)) (node (node (lf 119859250946186) (lf 102261024309302) (lf 119859250946186) (lf 119859250946186)) (node (lf 1450145) (lf 6936669403027247153164) (lf 1450145) (lf 1450145)) (node (lf 1941731) (lf 8191201142220318539824) (lf 1941731) (lf 1941731)) (lf 116557158711350)) (node (node (lf 8412526040113757855876) (lf 1026940568519524428) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 114912858300559) (lf 6125012664882062114830) (lf 114912858300559) (lf 114912858300559)) (lf 2007269) (lf 125352379449351))) (node (node (node (lf 1384593) (lf 7822230229749414133804) (lf 1384593) (lf 1384593)) (node (lf 8781505959783715618958) (lf 8053981280) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 9076770979996205891734) (lf 7969687076654419230742) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3260743)) (node (node (lf 12013756563) (lf 95665967956014) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124557991190806554) (lf 1044959919126413348) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 827491) (lf 7674692299359418548256) (lf 827491) (lf 827491)) (lf 125353386082334)) (node (node (lf 270349) (lf 119854821228598) (lf 270349) (lf 270349)) (node (lf 1630279) (lf 6936714439023520940044) (lf 1630279) (lf 1630279)) (node (lf 7315497005) (lf 8560145037491505184828) (lf 7315497005) (lf 7315497005)) (lf 102263642062906)) (node (node (lf 3288670247) (lf 8456634444) (lf 3288670247) (lf 3288670247)) (node (lf 53331750412365) (lf 7674593210272011567118) (lf 53331750412365) (lf 53331750412365)) (lf 16577773782) (lf 810743593928343582))) (node (node (node (lf 5167751181) (lf 1026915279751970860) (lf 5167751181) (lf 5167751181)) (node (lf 12148170915) (lf 1022420478901846028) (lf 12148170915) (lf 12148170915)) (node (lf 1794139) (lf 8191201127926667378710) (lf 1794139) (lf 1794139)) (lf 3490145)) (node (node (lf 117657878806662) (lf 98962489393204) (lf 117657878806662) (lf 117657878806662)) (node (lf 12685107373) (lf 1044959923018727518) (lf 12685107373) (lf 12685107373)) (node (lf 57731273252903) (lf 6789194542823244169252) (lf 57731273252903) (lf 57731273252903)) (lf 94566926499884)) (node (node (lf 17044242358287) (lf 102263037722682) (lf 17044242358287) (lf 17044242358287)) (node (lf 7047028805) (lf 8560117989505461846028) (lf 7047028805) (lf 7047028805)) (lf 16040714415) (lf 1026933973798649934)) (node (node (lf 1400875) (lf 8043744303011894837332) (lf 1400875) (lf 1400875)) (node (lf 5839151171) (lf 7674521155976508391444) (lf 5839151171) (lf 5839151171)) (lf 14093884496544365527102) (lf 8053506078)))) (node (node (node (node (lf 1597603) (lf 116554675683358) (lf 1597603) (lf 1597603)) (node (lf 90673421238059478307651620) (lf 8412697199984778100822) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 972894631594852500) (lf 7674584206371291693076) (lf 972894631594852500) (lf 972894631594852500)) (lf 3195173)) (node (node (lf 2214731789) (lf 1026915281496997932) (lf 2214731789) (lf 2214731789)) (node (lf 9002857885867424759972) (lf 1022435872735952918) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332690034775) (lf 6789194537325686030362) (lf 53332690034775) (lf 53332690034775)) (lf 3391859)) (node (node (lf 14563942553) (lf 954862084565925940) (lf 14563942553) (lf 14563942553)) (node (lf 12819316910) (lf 7969660049559096819724) (lf 12819316910) (lf 12819316910)) (node (lf 128108541542568) (lf 8560081975002093977638) (lf 128108541542568) (lf 128108541542568)) (lf 927840488345157684)) (node (node (lf 12013838499) (lf 981901273039798348) (lf 12013838499) (lf 12013838499)) (node (lf 13893197963) (lf 7010429358823966933006) (lf 13893197963) (lf 13893197963)) (lf 2023651) (lf 126452897726560))) (node (node (node (lf 1368199) (lf 8053850142) (lf 1368199) (lf 1368199)) (node (lf 26941189316623) (lf 1026940569324912730) (lf 26941189316623) (lf 26941189316623)) (node (lf 122610110881943) (lf 7674692292762348781588) (lf 122610110881943) (lf 122610110881943)) (lf 3309881)) (node (node (lf 7674638256168252850316) (lf 837765193303277614) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 66524279136297) (lf 1022408385615937568) (lf 66524279136297) (lf 66524279136297)) (node (lf 122610245099727) (lf 8191291202118238208026) (lf 122610245099727) (lf 122610245099727)) (lf 3473791)) (node (node (lf 4093911067) (lf 6443073590) (lf 4093911067) (lf 4093911067)) (node (lf 13356277955) (lf 8559982881516640485388) (lf 13356277955) (lf 13356277955)) (node (lf 1958091) (lf 7010609525898806263864) (lf 1958091) (lf 1958091)) (lf 125353251864630)) (node (node (lf 56628540203047) (lf 125351037239372) (lf 56628540203047) (lf 56628540203047)) (node (lf 122609573945487) (lf 7674539167076483022862) (lf 122609573945487) (lf 122609573945487)) (lf 16443416757) (lf 126452897923174))) (node (node (node (lf 1646761) (lf 810742499382820908) (lf 1646761) (lf 1646761)) (node (lf 11215841098488869093392) (lf 125352782200932) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53332287348821) (lf 6789122477532624715798) (lf 53332287348821) (lf 53332287348821)) (lf 3490127)) (node (node (lf 83418980840614172431630340) (lf 954858786970566702) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015911211163) (lf 1044959920468590648) (lf 105015911211163) (lf 105015911211163)) (node (lf 1859779) (lf 7674701306558673305632) (lf 1859779) (lf 1859779)) (lf 783720902088310828)) (node (node (lf 499733) (lf 8053850166) (lf 499733) (lf 499733)) (node (lf 98531217821735768226848774) (lf 6494001588452941152268) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1957999) (lf 7674728344649111994430) (lf 1957999) (lf 1957999)) (lf 117656804573260)) (node (node (lf 3825606697) (lf 8486466157483194499150) (lf 3825606697) (lf 3825606697)) (node (lf 62128917192781) (lf 7674692289463813898254) (lf 62128917192781) (lf 62128917192781)) (lf 13872496543863466033208) (lf 981880382318559262))) (node (node (node (lf 94567664820356) (lf 7896161321232462676012) (lf 94567664820356) (lf 94567664820356)) (node (lf 1482805) (lf 1022435872064864268) (lf 1482805) (lf 1482805)) (node (lf 122060489244874) (lf 8191210135125922136086) (lf 122060489244874) (lf 122060489244874)) (lf 3424613)) (node (node (lf 3825410071) (lf 837768495193604148) (lf 3825410071) (lf 3825410071)) (node (lf 12685107373) (lf 6493893502061884063756) (lf 12685107373) (lf 12685107373)) (node (lf 128108608413863) (lf 8560081973902582349860) (lf 128108608413863) (lf 128108608413863)) (lf 95666571755566)) (node (node (lf 52228882915343) (lf 954865383637680186) (lf 52228882915343) (lf 52228882915343)) (node (lf 13490512069) (lf 7969840193544191967244) (lf 13490512069) (lf 13490512069)) (lf 13577312605488510992464) (lf 116554675683335)) (node (node (lf 3959775267) (lf 8412697198885266473044) (lf 3959775267) (lf 3959775267)) (node (lf 14698602707) (lf 7010456383720266088468) (lf 14698602707) (lf 14698602707)) (lf 3383707) (lf 102262098051102))))))
set_option maxRecDepth 524288 in
private def p18429 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11842ed44278bce109a348c38d07d90fa618683e88807178c201468f89b235e22b5c5e30ad51a362f38d88818700d406141ff804e07fa33ec5671b8119de2f1867685a7179c16944e789ae139a0d5c02703550d26014834881db00d407640df804a037a044c03301110236019808c811700cc04541c1806e07020e1c03703850d2e014834a8cf3179c6bf435b80720d6a1aec03906b90d6601c835886bf00e41af45f58bc617d227cc4d909f1195e35a867c8c131ae430446298d2218a2307c6910c1d194634886568c4f1a9431346138d4a184a30dc6510c35186633c86188d0f1a6c347467f8d361a6233ac6ad0d5518e635686388ca71ab433f464f8c9e194a335c64f0cd5196632786588c9b19d434346378cea1932312c6750c6d182e35886248b2b1a8c2ca46098d3a1652299c68d0a65010e30580428c07182402146018c06010a2fdc601008500262fd80089b97158426c8dca8cdf12e4189812b05a2164c2f182d30a62163429685f90d761ad433784789bbb178c6ee42cf8bce0b3a16bc5e705ad0b462f382d085ab179c16a45f98bc617e223cc5e508f113a626b84e889d7135c275406f807601ba6e6c03d1be936e60f28db880f302d403c42a780820a9a6ddc2051b99243601e890c9b6307946d84da9805a36a26d6c02d1b59072601f81c8839700fc0e541cd807e07320e8c03f03a10da6020836886cf01041b341cf807e073a0d8c02f036135f601f8d7c80fb00ac03e407b805601ea1a1c4df0685039e01680e681cb00b407240e3805a038a049c03b0125025601d80948a17137428540f3807a03ca07bc03d01ed03d601e80f4811f00ec04740918076024203fc02b00fd03c601e80f081d300b407444ef89b613ba278c4db09e1142626e85088a0f1374283450589ba1412281c4dd0a0506be01781ae836f00bc0db41b3805e06ca0dac02f03690d3e018834e869b00c41a6435380620d4a1a8c03106a10d56018835489e7136c2794689807e1a22201c31b097615aa200c545041e08342d58401080600826bcc56909f1197e2f1856d076a17e46bc865e80df01bc04842499b76092210fc5550352087a2b5c56b0b9617e2701c39507ae0ed2700c3f9084533560a981571641330e6618c15051233526b2cb4702ba30326b0cbe71aca0ec46b04dff801a003c0994dfd8d6e19ea2e8c4d90ad617440df84f88c631a6c3184dfb82862a926c4c1fd1b1137e66fc8d568cbb1a6c32e4df989ca353a340c4b10be118ee14686810d3618ea6fbc67f0d5a18ba319c6b90c652b560d48ad48d671a6c34046058d4a1814021461f8086187c0d5469f8d6a1a7c2ca4611876210bc3b840ef8d661842061c0c301dd37d608a80f08c7b1ab431e47bb8b6a1a8635686a10b2919ce08f80b900c1199605d80608c3f187c30146078086181c33346498cca1a9433046218d4a188209bc7b90f760182090c12100c104d609b80150269109e169864908f1107e20f859b084d192632486510ce537ce2f3830d0ced07fe0fd81ff0355198e35686629be3194432446858d361a126dfc5e7061a36fa6f7c5e704e60c2c1674ded9b9215226eac5cb0ad217c26bbc5430b4a12122f9c5f31261147e28f82e71aee09e413d8dd49bd7181c021451f8a8e0834107851e8cd319a431fc6750c7d37a62b185f08d1f1a3c2994de787f611fa6f2c209063a0b926f1c59d0b5210826f0c45d084119b635c866c8bef178c2fb4ddf80b201740ca4ddd8ada17da33bc5cf0be917f62fe8676921b034407b45f389322432238c5b9084111be22f843288b311bc02e847088a711642d08452873f15bc2f185cf062e17ca1cdc39f073600826dec39d1b79376e2f185cb0ad217ca6ecc4dd0ae60d942ea850a8d13137427081ca8bff17fc34485329baf1ad43374dd587460e840104dd38ab60bfc6e8c5b70bdd373e00e81329b9b0bfc2ae82309b97143c27c46838d061af26e4c4df09c20082349c6b70d25371e2b18dc58bc617ca6e1c4db0b6e156427746838d5a1a0a6e0c1f904b60912345c68b0a6536fe13982ce9b7b0ffc23f45f18bc617c231ac69b0c6936ee31a869b0d7d36e601f81c90aea3692303c6910c0d0a9e19f8366853b00bc0f2819b036508ae14e859d054d01e6015822b00f136de06780cd0b5536d613a82e09b67168c2d48450887310e421e85aa9b63066c0d841a1834208426d7c2050a9136b606580e2858b077c1624dab826204cc16f847d0a9136a6065811901c5111e22584470b55369e01580788c3f1acc30f4da583ca00fc0cd81cc8cab1ac432a4da3840a08dc11882e700ca02d403d4da18bc6173c18c85f89b3f178c1898d931b1e17e2320c6b90c810fa62f182730b9e0b5c6c785f287cf0f9c02c83e89b3b081417b82e49b1b155c6c64d9b8aba0c0c11a4d8789ae16d42aa8d869b3309d415244ed89b613b26cbc2e305ca16746cac53b0bdd364e2f18313024a0bbc0fd82d29b230bc40d480dd1835062e075818a890f0ffc25f839d090d363e35d86438d6a190a6c6c0770445362e1ff839d097e11fa6c4c271059d361e0d484ea93a312644e84d858716148a6c1c5e30ade07e42f98d818a661aec345c6b50d1535fe13982d49afb09e40e646b78d721ada6bdc5b90bdd35e62fe86c09aef12142d482e68a3f121420284070041147628e805f0a3d) (ReplayFast.packedGroup 6 0x36a2334c06700d21522163c4690cd20b1a0f2c1e51dc53cb61fc845a9e5700ac05980609d4f0c147534f2980b6017427f85229ceb007c0d94449804e040401a837d1ce9035622480d501e501be1e2806e9e4f0f2435a4193814a064a792c5bb0b6e06ca78ecf1d02aa04fc5364af78a8a136c2708e9500f6015c05a81b30461133657a84cd15ed3c8e0358dc89d2b151474a4a8d81322a3274ac2371d2a08d2790c57d15993c7e28789d2815702ac031808e9e3b2abc09e8a769e3700bc01582369d2b136c2708e949e33043c06480e48c3f065c30f4f17801a011403d4f158aba1664576c3030bdd0a6614c8aec9d9f3b3c2c046938a9a1a4a54ac0fd02062a7c7748a949e27045c07449a59352269428889a29e23038c2104f0f8196039a786c66708d13ba60878ee895db136c2708aec9e173c24525851514a53c26288851314993c1e00a807a9e0b13945644f03807200d454e4f0180f600540714eff89a613445774efd8c9a180a779c387069d193e0168ef28697010c327834a9df70e1c77cc0b707d93bde35d864305a12a5e569814102a6189455d8a97008e36b2534c15302ae29a277acef514de05040a98a6d1a6e29a277ac157029605745528d37152118960a08ef4832718140c9425f8c4a097a579c29d04a52bb60f781b295432bb4579842f15413bd655d815302ae2a5c5418ef3819601946e44ef18ac6170c6e24eef8c0e119a776c5350a760952775c55b09d93ba606480e28f6f176427287b68c3b0cfc1a841938c3a064a773c1e903993b96064810f01e53b8e0cd81ae83eb079c0fa85089dc306cc14e81f10a09083613c820d05c1383e2858e0f0a05326e27981f109d9231e1ef83db118d306e64d8b570286306a727c12f1c9d34de08d8dac89cf16b42734d0f9702343c10c8d369d7702b47044e499c921af26f0c5cf1b891a9e75d86a68803175420045bf89ba17542df40db81b637822dfc3f90b7d3b7e767857e8227044c07a4edd80aa03c2228c3650baa1142340c5cd0d013b6e28a85da9db31af433a85da9daf37c43618dc49dab371429682ce9da718e433a86a1051e10342ef4ed18bba3b3e33a869685070a0c3044ecd87160d3a765c5630a9e0f7c2bf4ec983f60b3a763c2590b011a4e2b185c30a2a1a4c6e24ec5846208dc134807a83170c640c54e0b8d7e1af4359867509d217740d38e0a9d7b3af435f469584ea1a52761c0b71b4d1a566cc829f0232039232bc6570d293a3e74786bc9d83145427486a90bb93afe1fc847289cf145427346a98cae1aa2738c6b31ce13af633f85809d771adc2f846938d2615fa4e8c9d114a50f561f383ed01620f5275cc0d501a616aa75bc063015601ea0e3c1c71d6b15d41294eb38262387c04743d387a617ea315c279041a0b9a305c6590c550f4e30581c10476023a1e6c3cd07a53ac62918eaf80b611ca05ec0bd07d93ab602a8472911b02dc1f5400781da001c0e048898b2e1684210487f91121194231887e9113222422f888c9d57047c2394ea981a23732753c55d1d4b16ec2f74ea39062124c4054ea181ae16aa0cfc19f03653a7e0f281c89d3b032c0724e9b860635ea2c8c06500f516262c485911d3337146c782ce9d2f02dc03d4e9583da06ca749c39b1cf93a460f781b09d1f19d42ee4e8d8c121a9a745c09b0132333a744c0a7013a2f1a578c37915e11a6e1bf869a9d0f19d435e41ab832e06aa114c22903613a1608d80e89d0716741734e8184f60b9a73fc0b300fd39f62b985489cf701940994e79815601fa73bc177179539d60ee8dea88670fc42194e618aa63982516c92f149a06a444b4a178b8617d24fdca1713f611945164a1788c6117c50b4e4781a203ca4bdc1f91c8d25ce4bd83d712e516fe2df85aa9ce701540724e71834e13a2737c5730baa0d942814e6d87221492735c1a90b6a13a2734c3190ced399e18d856f0bed389617b8e249ccb080412a4e6384021522730c34709d5397e22383ce9cbb242c1eb8914880309d42008db485b70b6c2d54e5b88020b9a72cc5d50b5523c62b788f09c3f0c7470f4a678b9e172453344618ada3682219c0eb08c210ca72bc10f01e11a0e34185d09cab17542824e5384ea0b8a728c30b1321393e10782e49c9b14342824e4b866232b270fc2091c3d392633a85de9c8f021c2b882469c8b058c0b38c7c9c870abc2ef446f81d6174c1f8846e9c83151c11a4e3f84e60b4271ec11501e938ee02b805b032938e628684ee9bdb04bc09682df1bd938de02c834e9c6b16f41bf834e9c67108420f85bd069d38c61fc84209c5f01541f64e2d824a0b42715c2750541180608880f081df03bc3004e2980aa11d2713c95d0932250a712c20505c1388e13a85aa9c43081470fc2f51b69387618e8dc09c3714341ab85029c330fec20e4e178aea140a70ac19f035d384e1fc841c9c230d3c20e4e0f83d607221a4c3490c9e010a706c5ad09cd382e15c829e8d73156435c4e0980d6023a703c11301e1381612a8257040e0732312c6250c0537d608c80e29b8308241704d8980d602526bfcdb701c50986301862504c11a7628885530d3935e62de84ec8d7316dc27646b580d60242358c0bb03291ab621d84728d5709a413380608d4b034407846a38b5e11942ed42638c061894131469d868e139a1e6c53f07991a6e19f83688d33)) (q (ReplayFast.packedGroup 6 0x10ca1d9c5750ffa1afc33f865d0ac617542288979097a25c41ec854f072a15fc70d83b288a30ffc25f8451090d3ea615785e09f4f3c3c073827b05c51a762d7869c9d53363c16b44518baa0d942288ea908b53e960df84f89bef170c6f4421f8a9a096c7358df7043d3cd60328f349f47126c4b84e99862215bc0fe8e989f4301cc0984f9f824a0c4c77b8dc49f3b14542a685630d7e3e6433f885b1156096c2c04f998a2a15342e185af1f313e6e12d8ebc9f331afc35e86290d6619d4140c4e9050217727cbc28109d118a628a84d70b86178c2d786bf0d7a1acc33a86290d413dce2a382548c830b54320867a8bff1aec3218ec88ae315c41ca85fe8d33144434c4f338a8208d278cc3a11ee611fa748c56d097a17c2347c5110d1d20ae258882a849309246e24d538a2a292a6a7c9bf0a2a270a277c1af1d2213ba048c0ad01212b862cc84db1b620a7a489c907125e0f64489406980fa39c40348484881b126c4e3440b9aa62b8420485ab04da1654205840d1a9e30f47998f1908ad3e56017802d05493e4e1b28e0e89b315a426c4e5b8baa396a7c2c55d112e22547788dfd1f093b5625d8a1c8b2b178c2ca4e398ade3712103cd77040e12124f2c64513c9165629485950d4237c44f2c6bd1da914a62978528880f101c25bc4b7097a12e44f244b7947612dc4f84407908220c425a8814840f101420382070a9134f60d385b71c7122862698d3c913b227428888a09eeb3cf41c88f749d1b3a3434c4e638aba3c547314f919a9e354c1c483549f1f15642794f8d806200bc2794f8b84b2069c6dd4e4d8ace39327c4c66900f93b4e06e87308c53176c20584e68383070431486148b8b17241378ed28ac3224452281bf0cf913e62b085130b8a13e27c3c5130b8a1772783c0551e0d082e6db80e6840f082c1038020882316bc31c8675051e10442ef46998b5e1a627c2c34709cd1a662e386989f0701747bac05b0a4918ee2a881a90a2a3b04274858d0c753cee2a685150afd195e2b285150a9a0d1c1ec84e70cae15fa767c2011eea3cec0cd82309c9b153428a8ecf1ecd091631a867f048a16040dc8e4c9f0307dc3434ed38b5e3b4a7bfc38906993df6017802b045d30b600c801d02612da66168ca302862da208cc1191d393b16102827505f60b9a241c481090616a42a382e69d83153476042379d8a019411b4f7b816a01fa7bbc38b0a4936566ca82e697f72fec0a98f769ef3159c2c04aad955a3a441a64dcf8032373a7bbcbfb028e322a6b2cd6502a6055c58c4bfb97f605046034ea186f63a821b1c04106c6008205bc0b71b4d29762898a5c9eeb08d475b82509e773cec11a4db39b66373422d44ef8a4613ba64dc34d09db326c29184ec9d232ab402f838b035e13ba6c2c4ef1b0a13ca556c4f3193606ba53aca75155a39c6032807c9b1314542d6854d1d7a3bc412c86bf1ce208c20f7c27503de032c6cc8e91054107be13a86950362016c0f780e50541044e359867f09d2085c2c0410f9b12025403682e681eb044c07a810f05413dce1d18020874310141d0847e9ee3153428a86b30cfe139c1d3857e9edf08141184f6d9eca18aa7b5c5151ed33a3c7784ebd8ac6153477885151d7914b62ae8886884f14442e8412b897204ac2fb85f50a5a14ac2c584269ecf16d428a8f409e8b15bc25e80871e8a17e27b2c017003604ca7b1c5530a9a269a768ced10b011aa62aa85b50a2a3d043548e6a9ec301dc1788b569ebf14547aec3171e823d6e7438ef09ea7143c2e84e2d84e20bb47164ec984e20bac7644f41857a17242ee42c7821a0b1a749c4dd1d2513662f184d89d6316747124d818b9e360230dc4bb0c352bde29b8af6831712ec0c545d38192395a2c4c3911d6114a629485888867174c21942cf84e60b3a6f0c5631bc13b5e1be8f528ccb00f43324e9587423d0254ac10b15293a2e2578e689b6b0bf46da41ab83aa06aa273c54d09cd3a2629b8e94845307b41144dbf813a3a2a6dcc0a91d11118625e84608d1f172c34740c381f6030a30ec37f0c39066e0cd8db8854f0dfc1534db1805e36c26c0c30d1dae36fa167c1fb061a0b3a26cc4d91b02376a576caed110615445064aed9eb628242a585b715d93d6e2a68a0c83e716ec18085ee824307cc09044f1816e01fa20dc5bd09e1105620a841b0b553d6601a81010c090236002808c9eaf02c41df86b49eab15dc1e74f53821a17642344f51816a369a7a7c5350a8208c2756c0b70cd201ea039c07300e2152274fc0bb07d922261fc88889d2f019474b4e3583363a7a444c8890842107c71a84568ccb0444332425780b23ab2128c2570a8209426e8c5591ba13d362ce85ee9b6b36d42dd8d949b7b127425d8dbd13f138fe35d86431c7d3d2e2898a0a9e93120c24283ff0989186e0c5861b0d8636821a8c4df09b60d427a2cf4503193d1e05686b49e8b18643604f43822e039474e80cf09093d0600c801d080a04c42424da780ca369a79fc0e50b7e038a750cefd0a2d036606c8ea08473045c0ca400b815a002a117c22f0a7608e279ec39108e93cee75b8e649e730e2c1a84f37870a0da2775c1af1dd606ca79ac0b300f53cce19f837f069918fe1fd84848c2f18fc30b40f3819203ca665cccb02ae2d9a798c3fb0901002e005800f00c13cbe6db80e486830d041a74ee3852e) (ReplayFast.packedGroup 6 0x3bc435d86430d7a19d435f86b30ac60a4420480db0b9209cc2f38129091a0fa416885270a5e0bb43b085ad1ed6145434987eb0d3e0b0415f84e906f20fd40ff84670cd6188a3b0cdd1067b124c4df42cf861a1cec77886bf0d660a4420482cf10a2215c42a869309ce0f7c01487610679215e06d8dd090ab21441678499136d2146186873b1de21aec3218f9105220b3c44780db104715746bd473b8e761234410c49313851cee16789b9093228da1a4c5e703f61544343433d861a3bc435f86b30d7a172413985e709ae16b475e8f6b0d26139c35080a905820afc1f0833d06910b3e06d85c9052216e41fd8dd11af614e42ae8de71d5212740fd8df30d7e1af43598675059e14b4314c895093221da296c4e70fd60d1422e841c859f225c24c887885231a7406d8dd1061a036c14885e7059e208c314852d1d4e1cea296c30d1de21aec32186bd0cea3d9c71688208523283416782910a5a3a92411cef10d7e1acc2b18a0913422bb444184d70d26139c2ae83a51f0236223f5c5ad1db51cee481865712391a7624b83b28cef0f6c1ef89948cdf0f7c4804291861a208c148891e859f0bbc0fd82cf1b0237c42b186c3141a208c2578df28c5321bc32b8884881716b420545c5871210922d7c345084916562d6855309d114ae17782ed10b90a4671684af0b890a3e2bb8e64825719bc6c7812a81df14ac23c40df81de037a06dc2e905220c0c18080db0b6216bc34e83fb0ced036e180830305d20c3413985c913ca19d431c859507de0a3c31485b901b61a7618682730d3a07ec1678d811be2158c361892f1252128c6f9469d90b221740948ef71de118a6174830106060a4431485af90ae07ec6c08563123d0a3e17485c9061a09cc2ca83ef13ca19d431c85af0b7219dc06dc2bd051e036c2ef467786020c0c17485c90cee07ec42d849910a919de6c08ea90ac615b41ce89148caf0f7c34945af85d2172418682730b2a0fbc1808303052218a42d78857073a07ec754462986060ba418682730b92279433a863905220af47a0828d0a1a069c6e1830d0c5222147b388868c5317fc0d48a128b5f24442d788568b8b37c43618df28b5f07ec2b68d808523125c148449180ae0154164440d84b625ea1d9c3b306460a444b0829107660c1c4ae8ef10b8a1a72148c29108190aa62bb8e62854b124451b429185520be41d9831d052215742ac82a50936270c4838874854b14ec20485bb04ea0b9c15281a70b7615642a585c907660c1c2d786770d7e1acc31886291f0a398403b8a4d11d207e412d82208c5323dc4df429185520be46e883b3060e18a439d8f870552037415e83b3063a0c1c2d786770d7a18e4148828f034e0bc470d83291b7518a615482f907660c74183826f0e7624bc4968ef11f3a08146c4452989ba18a2154c2a90fd6195c1d983230a523a9449247eb84e60ecc183855d0ab2386c7c88df10d863bc424d89c28caf0aa41d983230e7609cc1d983070cae1aec3218dd107660c1c3f58e2d10a11cee1d983231d4919de2e48a528caf172477886770cae1cea492c4911249353e09488308caf376c6e284510cad23de27189c31a9e153470548ab8baa3e4a428c3b3060e3e1c49940d381a603da3f5c3b3060e20f44c4883a8e7720f425d8a268817145408943b3881623dc1d9840b05f2083439d873d1c9e1fac01089610b8637441d0895d12b612742b185c50be1102e205840c8d2b015413542a584ea0a94065869488170ecc17c840b0aba3ac42f7440b876637bc17c8dd10815104617c8dd088170ecc20482f91f4e10441d9820d036a364420588ab10a21aa4474440b8b920c5c2058f9d125a38e444a441187660be472c83190821241e48386a9137d39661d98e1d04da10246f28f0f1f0e386c71cc0dd05e230f26c8c92f112e36445264def9b6a0eca529c40b1de223aa3f5c27b025a0b8a32bc5630ada27b208ec11d0329104641e883b0f9e1aa43f5440b862e38e21d9c40b12c2195c20583b304e617246e882e906060c0444d893303f60af420886451bde210232bc4910cae294c1d982730b92102c2f385af14a228ac26b851507e23a3232bc40b1476294c2058d8b14a227c432b89c694a7102c52c48f78922254a2ffc5ff1de11a766e8895a8c530ffc72c440b8816126c49f45c58a2a15342e185af0c523e6413688f70b76382a205c3b3081614a617682bd061a09cc2e185e713ca14a42e2440b87660c3420585d1125e3bc435d86431f22216c1818dd08ba30c046e8440b87660c341398f870602102c6ed86bf0d761acc34286431f22386c34e862914963c242e8855d1d9e23a234eca4d13861a745294f9185de0b3a6edcef11bb6294a7c3c92f131224b2205c3b3061a09cc2058ea71c353b3e1328ece881716ec180840a9d530c34139847f090a12740918ea90be9102e1d981fb061a09cc2e185af05de16546c083ef07e2158c51385d50815386e44b89891129102e186840903f60bbc6c0840b0ac6117452689c3068e3e424c4c6291de1197e0fd8d808867006c09843b3926e263c154c2a906321ff2154c98f126e16bc4c58ef10d7e1af43428675076626242898f8709f23d0415488fb0c520c046e8898687670ecc248898287673bc435e8663126e17243fe8433130211441d98979118212f40438971072a0f6432f44338976))) (q (q (ReplayFast.packedGroup 6 0x187a15ac2b5056e0ad451788490952296215ac2d3056a2122169cd8b05a620f4255881685a712bc25e89ec857700f4020845a856f0adc41684af144d0ade25384bb10790ad652c84ad1b1627ca159c5a31b6509ce18d8f448493124419c4247848e0c6418b87e4848f22ec18d87f683fb07f441b84af149107f625184a5109507a64ea84990011023606b81328087010c30286590c1a02341ad41bb8aba0bfc1028e830bdd02160b28be68013295c4e28009113215741818d7b0936283a004ca5b0ac600244c681fb05de0212087c1fd05a5030626e84db0a4102166c0895e81070c346f0400994b609cc17c895f1bca23b40048a55037e15bc087889907e60b5c35f86350cfa295a004c27305f237943158009010a020c498827505ce150406081bd0376141a0dec5bb1c6a07240f4829e837709cc17c82750b76043c31581bb064e0a7a0ddc1f10361030641f827305f2257c041893104ea1e943d485bb1cb628a407584bb1bca23b42b782d70d7a198c2e78357037610da041c27305f23794476856f05ae1afc31a86b30d7a20fc08788990012293c26b895f0b9e178c3d487a504de16d442886a10a1a020c06085d5145206ee1fa851f1471030613982f91bca23b41f9810f1132141452b8573081a27ba041c009149e16d408788990aaa09cc17c8de511da15bc16b86bf0d6606a4275885106ee257c13786bd0c7a18d441f84f50b9e18ac1f987a70f4606e40e482490cfa0adc15981d30106146407f8efc810b0024527827305f218ac1f9810f11320b8c17285a304ea1504770893103520bc4684400989c613d413982f912be173c6f288ed0ade043c44c81f90c560fcc3d487a50f4e1e8c16b883f0d7e1af431a867f0cc60ad449885bb04ea396c1738a290a82083c25d80eb14ae154412d867d081a160c2c08247037206f40dd89ef06f6143428b80850a0e0d843268357004210dc06083f700110ad613982f912be09bc6f288ed0ade0b5c35e863d0d7e19fc31a883f09c613d42e7810f113207e431583f30f4e1e8c52b855104b619f42068247037627bc0418573115628a407582b50576160c7508580849309cc17c895f0b9e3794476856f021e22640fc83f30372092216bc273107e257c2308da113de12ec25c8a29090e28e2139c10f113209cc03b89c484e7043c16b8a39025e04b420082d90962069c18e8e3514b6178c139889911da07e44af8123138a39c453a85571b1a2d842c7862d037e2dcc2b88a55055e27bc5948451121909ce087889908020c7447681f914b6257c2e784b1034e0b5c51c883f07e60bc449889c50aae01dc52b825b044218b435b863304e6118433e84bb13de06fc514845114a912c620082dd05b20b5c51c812d025e043c44c89c51ce201dc18e84b105e224c42dd8531053d12c64af883f0b1e2dcc2c98e57165212c407582af1c76045c5148b611e7e073a2c9cb7316ae08ac58b82891261163e7038325096114c61938400896320fc5a28b2901d605bc0b58a2917022c0c25f809488030be4106853112be0fcc08788990f522714738807716f20bc44988e1f080223b452a81d1096114c64af8a5b107e048c1f98a29121a03ac52b85630c36056417c8c72896306fc5b140ef8d6e19b41fa84b101de1a021f9ca5b12be0c6441f410f821e374c52743f181ce3c3c740410f85ee0fc42ae8d7b141e296c4af85cf1d4e24c413785e3138a16d426b8205046e069c2d9867b021e18221f8c3f114721ea43d2851e87e327142478823141d0fbe2ae85ee8693019401042d789262712139ce1f12f623b2087ca5b060615746bd8a0f0bde167475389310f521e942c583f107e628a451c8d8b13de09cc4c68e1d1c4a147c476810f060e048c787883f010e3d1406e8159173909ce2c58a570ac609cc35f89111b8909ce52b82d70b1e178c359834911320c0c2ae8dd1149e1534139868711da07dc1328231034e16cc4e242d787e628e42c983ef0a620e4c23f8485107e1b0c091831305ad1b0e24e858b1be21b0c2f842a38b7600bc01682a2880316ec13a8f950801075601b81d49a7b0ccc1154c9f895a27a2570c3191161297e2e18f5b0fd5294e4be80db1295206e529881d0962206a529c4b9097627da4f2c3111d79265623283b29327170c6fb8e870fd525ee2b785f0924b12bc73342d3861e0b4a48fc1350b22081411a491d8d7e399a48acdf91a112446186895e908f143c42349078ac617da480c4af106523de21f8458915b170c7478df6912b3e646fb436987060da2443cddf1d3d22160938c968c4f129c2e68de88c3f170c2f846138aba3a6a0eac1d50c3d001e3098627000d04861c48031007602bc090487985fe208a06fc1171b59031608380c501bd21de0a28c9e90b72d0c0ae8c0890b301f4738820f05cd215e00a805501c50ff620f83fd069d04ae189812a90ab169c57045b38b663982428c5551cd50f4e01b83d28ec316b4705463980ae14922f0c51114bd0a3631c8675051a34f42f0473b99aa30540ae8b4e85ab07ec17782d48d3f15647c6466b80b238a2311c3091159159675c80f08a5f15941ed8f3a8a4f379c1f4c5391af50cfe4fe846313ed080e10181c8859f0cfc1a742c19326362c4ce42bf9de21af433a8693099e1faa148c0d904f909ce2f3856f03fa1a1a0ffc5b11e81036e167830d0e76) (ReplayFast.packedGroup 6 0x18c1a7837f07160dac02e8353081210b407281570282056453d8a6d14ee00e46d6829b0451039604080c9086e136c26f8063069e0dfc1c5836b00be01740258353081210b4018862501ca078c0ee815714e20a6453940e5885203cc77f84db09c2039401181e7053206cc539827f0bb20b1a079c0f31e05039608580a71dfe37ac333846901ca3c74196824c81cb03940ab8a7a81cb10a42178e4702ae29aa064c063010201e60ab8a7c80c7020421b862d00c63adc0d54063886e10b40318f170c9d018e1f184370c5a10c4031829900f203a4774840901022a542d98eff031e10dc0188a970282137455b8aa71532009c0ee80351dde10a4217869b156501e60318081052e05041fb4063810205041168081044e10c421b862d0b663bfc55d8ab7156a2aac064815903c607a4557857d05362aa45538079004e005403180e5150e102401986071dad08b6040822708620f8c21b862d0b663bfc26d84e101d23ba420483d307ca06d411683f782b22aba1f2c14101010f8e311843687a702040c7843700622a5c1268141156e2a9c2248a98849b0504064423386f20f8c32484668453079c5418a7f14e2042c26881dd1ddd089e085810915b9079e013802314e106ae0538a8c832f282c2888a0882430ecc48d40c9956e2aec2ec8aaa8103182404040af8b4a16642104081886e020454484db09be3b343168ad3044e2af40ee8027007600c426e84e1159a0dec0578451159e04845608401045202a40cb86211eb22a6c0648dc900c614847738abf0b1e06aa0cbc0a90cc2114456784cf07ca0ea475b8a6e824302bc2288acf159a2b4c26783331586176400440af95a62b341bd8a911d6e29bc0518233015e04140838ac302422b3a057c227157a079c55f819715a6077401380311bf6079c55f80af007601ac1fb8a9b07a60ac41268ac684672b3475b8a6f01462a44569837b044e2af40ee8027007600c42a285371582100429082330de6145c1fb8a9b01f6098a28bc51714dd089e113842c84532b0c56985d90cf9089e3368ac315a618b426d84e108a22b3c2ec867d0452089c5378161158919f620081e88cdb0a64216434989b6137c1a44611875e12ac2034431886e136c26f8ecc885b169426d84df0b320d4c308834e810310dc04084310cb2136c26f834f00b210b232ccaa5029629ba218c08108620cc432c8a6d02c22aba32cc14d029629da311c4db09be01741a74431816610b678a807e88572a84218842b085a2a72218caeb08622a7a040c43709b6137c77980808c3b02ec1a8c11f0329020631184370102377c1a884db09be18741a7464d8166065230ec5a50b3218461c48420810310dc26d84df01020d261c4834e8103188c04084370a7a150c2d284db0b320d241e784210c390d265668acf0c46184421b859f0b4a136c26e82a715960ec4326834901a2115c54d842f13ba277c32c8ad30a22278232cc5a509b6137c2cc84211e711936311863d952205745374623810210dc29e854309b6137c228862d0c7a2b3c56686110c9e29bc1a7816107520e2c1bf8ac515a60f3c5658ee307622b0c2ec89988c232b3456780810a7a150c01e80410c462a6c1e78611159518f626d84df1bbe0d3a319c5d308ad18b626d84df1de503961a8805d01c9188e2cf85a5007a010422b444988923c3230fc11b071a11ca2f0c48d0011163e13f8ee8886f10dc5498f150c122b242f08a790b1e050455845e18bc2182629b8599066217ba2f0c157159113ae0568194886f13ac2f08a79016610da2f0c14f1592056c2f0434989c2137c015834883cf079c12586888bc30cc457144eb82a62b22126c24d1c1110de0a3815d1562164453c42cd8a22143c0f441ed8bc2058c0b28a84837f3c540f68623037e136c26e82cd0602147421b885515be0aac56c42cd89c23c5426d81b503da188c0df84dd0a3a10dc56f82ab15b20734304805109d60cc454b41ed837e169c2cc861f1e2a21a40f6832f059a0a7c316893905d623e2316c4db12c606fc2d38599053e18b230fc5570c460c1c0df853d0a8a137478a886912ce10dc56d825b117a094c6d28ad70c3e13aa316cad511f1188e26d853709ba166421b851d15d20c8c2f7461f89b6258c78a830110d206a447c460989ba13840f381cc85470a8c39845e1953605dc54445938a6e16642f7458f8c9e01146d342cd8a8a169c194832f05c106fe21b85a7065a151419382e10a7a0ccc2c98253066a155c26e8ad915ca2b6c5698ae9037e08f446288bd0e2e0b341588abb154603446e480650b1d13de27b8aca886f10dc26d84dd03d2178453145b38b660df41bd8aee8b672bc457a44f7957e13dc569459389ba138477341bf8e8e1efc0df87188b1f0554541458389622b4a2b8c62311fd155e26e84db0a3914c64d5869d13b1145e28b814f027a2a3a0f6c4db09c207b2290ca6f1582086455e451995322a1c0b58aa48a2f37ec54844eb8a6e15141188adb0b32169c14f8adf15ae2b94142821710bd114620b845089633c1455e443789ba10da228c38906a110de21b85150a1e299221bc4db09ba2974530422789b6138411381ed83da06c2200cad31e422b021fbc0d11e450fce33583eb871a0faa1b0c3610011087e0fc821e86c30ecc508435b8766002216bc3f908e10b4e09a813107f6005c78c42b78ada)) (q (ReplayFast.packedGroup 6 0x4ac36a87990eea0e6414b826b0532377435e86bb0cea375c15b82bf808200f40b58c850762321a15bc7990daa010401f803b007a2f645d9816308f2161c2c583f50f1e114c22e80091c861cf214cc03b007a05c40b68bb2852f1b54020803f00760cdc1958d6104a20c6c3844283807600f42698bef02d6321a095c1dd05061b2c3b982970532374417482f902561d2214cc77b0b861de415f8776852f1b2c18c87348507010401f803b050609ac19b8331065637441288d61048e093435f867f052e0c6418d86fe852f1b6c29786d6850700ec01e84d317de321c0b5848d0da109ae020803b19da2f4c1d88ce8846b133c676422f8f5a12343cd422787960f142a440f3875e184420384a1107103966ef84728117046c07280f2800b183c328808b000a0d620f3c2750b7d06a602c80570a4506762e185cb1489066e2e384630fd504de1328e6504a2066c7a740c990821fd418687fc80a70f7c1ec897880a30824129404f8aba08bc11a819d036500c61938e24805f2f24663823f199100b628a821e805700ac01685eb0602079c167402d844e00ac3dc87c50b5a1f0c28a854d026e1c5c2b3805100a6149401680310e6200bc37b840f04b20ccc2c086970ca613a4026c0c91a860a2c61d402f826e013401780510426096c0d4826b19fd00c6113802b0f721f142d687c30a2a153409b87170ace00b4017830504561bdc15c874504b61724768402b809e00ac20d872d0606157478d82050eaa0bb4018804f00560c0c2ae8f1b040a1d5418882270f6a07a42a6854103ee3df412c841b0e5a15bc1e9868d0b82172c32382450f79013e01586f50062013c015825b03d1013e20d802b0e5a00ac37a802b056e013409b805104d600bc0d4845b05e233e2015c41b044e00c409b804f009a00ac0178051052e0b2414c826b08ce0be414187b10dda1c9c12d82bd1a5633dc10e8b64850700c42d68283058e096c7af86e0858f014402782c9005600bc39586f103520af4680821b16a90a0e026813700a209ac018839f0d7a19d402782c9062e170c75e872b0de20af41414299852e036c0188317083615741818f7d1e36096410284691d7a0a6214bc43705f20a5c2ae8450852f10dc018856f0836170c0288053044e149417c8449009a04dc1358741052e00ac01785ad0a9a145467f8ed116e234e414282c688931d0412c840f0062096c371443780a2014c11385250b86106c018802d005e11a4224825904b6103c21b86e50dc216b428a831107a63da41428287184511a62e180310ea212d43954449844e170c20d803108920c0c23482990e4e12d617683d288d3014402982270a4a170c018856f005a16b42a685151d7a160476883110d2e1c6c32980c909d111260188137009a01441358449086e2794372444980a2014c11385250062112414c8727062217fa224c02f0a2a3af467f831103521c6a20dc0310ade00b40178301060a112411582b90836170c2338741052e1b8c2d6854d0a2a096c768446780620c5c06d87510dca3e6c14c441b88920c14018856f0dea1d0c20d875488b700ac0178b53005a3064198814f198110c6145828916e50f4e1388e98850716b401783d319ee13942ee403180620a0c09b870f0ac60c1436f845b05fa10c222dc13700620c1436f870f0ac60a0c2dd802d005e3664218c6fd0cbe1c02182c02d005e0c1469e8f7c850716ec09b802d005e0ba46cc86fd0e02036c38a4031826e1c3c09b803105061c12207c3031ef90a0e09b84310e0e124c3814031826e1bec09b82270e1615342b185b5005a00ac017805100a60a0c36f8303045e096438a85250062170c28a8ed101930a140644283826e089c38581a9006304dc113870b0a9a16d426b85e3005a00bc018805100a61c5429285c30a2a3b042748c231a2e19ec207828288a3081478d4449805a00bc2dd82f51b3110de11386ec8847158c2c0441b85de197a09bc13708361da434e875a826f126c09b43d3805600bc0188d0516ea08646964137883604dc3c5873701b61d2c70f8721026e036c3a582270f060f4c37386a90f0d106e2dc81e6856f089c3da42a3894637da126c4ab056d04de09b876a83cf013c016803100a610da09bc24d0f86014402982270a4a1f1409b81e704fe1f14027802b006201443a282c9057a35241d68b7683cf014402982270a4a106c12687c50f7216b43e1854f026e0134015873105461abc359867f0b2a0c043d583ed03ce0f7c5c786f70432161220dc7c50b921d12151c7310b7600b401885db0bba117415c84230b520a8a09bc04f009a00bc018805100a6143428a841b026d10de20f8ebf084910c61fd802d0062104e2dc842487ef135c3dd43e583523d821f1c21b19f90dae2ce836a87a70bdc0f3438b82fe05dc633437f97a605ec5d3436b8b5210921a4c5970b4210921a3cc911cee3182167c32f0f8a1e34027805308ea2654769802d005600bc6188c21163e086418186f6858f08743704299844e1d3a14bc2270e7d09363c6869d0f8908b61b3845a84530d1c6c342278b6e1a7a0f3c2010aba3c6a0eec1dd097212f43b941dd8d9612d436841c186fe0b3a0d5c57d06f60982079ce850b763cba072c413083216aa064c289188502060e080ec80c710dc1a484370c5a018c04080c902ae29fa064c0810192029c21b84db09be) (q (ReplayFast.packedGroup 6 0xb420d442f805a36ec523825904ca3934473441b8256291a017c02f10fa00b4449848b113500be0178403939e00b4521848b14a100be0178009053b12644ec402f805e0a741f2ca590916275a14ec51510a21acc3578f67045f25842458946805f00b45238a490a2a214435986af1ece2562016c40304fe0be46e8802f07f6184c6bd85390a961214738802d063a08340da8dd1053a08bc4e383e514a108be6e88499139e2764178849913ae251c15e822e853b226c24c887c805b00b4451889f114a226c43e886910a614541ef8f670ace3b7a016c41b05e2126452c88ef14a200b4004402f85f23744201827f06c210bc102855d0bde167470e8e2500620cac1948dbb1b360a7405584971436253441388df057a0644017442f85f23744201842f142a28644458a1b05e208bc15e894c885f125c1b0441b939e275c4ec88d705e200b2207c31d1d9d100e20783610932100a207c40305f20fec3098d7b0a721214738840f093224ca207c2f91ba206fc70f8275051a36d42e0832706520a5c14185d3034e36c4205c49914a223bc004889b14b2258412d812b00ee2d7c1578b26880706fc17c84030a620fec3098d7b138e21f44eb890f1ba236d42a58e1f051a273c6d8832706560ca440888d70b8227644a382970322159c12d85ad0a2a3b442e98cc5055e3172201c2f9121e36d413a832705050f1602e8e2e876309c41fb43ab8b8a10821cdc5690ac623c2101c571061a0c5c45441ab8402080a044c0ad1e4d02062318992800f125c1ad400383c206aa000c1d7000e18340448001000602021ccc12919450e3e1c783ec8727096c7bc42fb81c6006c0d742d380fa01fc00a8e72858b01940984237897636820d6c55b040a0bec76281ad046d03b60bc80ff055a03b430b82c4805700ac169436d8056396a103c02b040d0d8e015836286bb00ac33243598056189219fc02b1d250cee0158dec866700ac3554305805619ca174c02b0a3d0b3e015839a859300ac6d1402180560082030c02b00c10b1e10d821716b10ade2d285af00c50ace12b869081db03fc076411f8aaa102a072c11f01c90a862d482b283ab009c0ea429f8766294a14cc1110329043e2d6810e852f16ec715428d8b76388a141c5bb053d09be2dd82a084d716ec3b041ef8b7607ba089c54d022509360398daa845f16c431d41c38b623d7207ac5bb01e9064e4ca833e825716b4760410f8b863daa01dc5b11ebd004e0ef8192802300ec0208011079a12740c6812b038613041ce83cf1eaa15cc11780130e221e544e8831b0ad61af435d86750c860934174810f05f21d4a087c125021d09366bd8dd10f121f0434c87b28027004409581c3008200ec1e684c1045e0e741e785730abe3d5424e80130e121e7c3c784030d7e1a142e6824d0f3a0b246e8872505d20f4c17c874c849b3d4c39e4013849a1264009424d80760104008818d079a070c260839d001e003431f81dd026108be020803b073a0f3c2b9855f0daa1b3c36d86d90c4e1afc33f86c907be153c2bf85130db9070e0e180111b1608bc24c8762845f12340e141dd85f235ea0e1c0111b161e642498764833337dc6fe84e6831b14d429c83ce80230044095c7ad09321db2008c1dd00221264364401183320774117801107b61d9a009c4970eb900460cc81dd008e011401e81950322125c631875d00960044009834f031a06640ee822f095604ac020816b0306377436085fd09aa117414b84c5049a1d7a0c6c1dd045e12ac0cc856d0256070c35f86c10cba18641da83931e921ccc0918319032206320e1c4610e6506660ee822f095615b400885e3008200fc009803b00960f5c1ca834f04d6380c5f78bed17ae2a2c5f5865b0cba13141d5833b06da1a2c35f8429033211844928dd506ba182c0e1426b87ae00f41358c83075a3c5c596426b87ae05ac0c18f1704d60eb4673832b1abd09ae5c2832b169508be0ee84990eb100462e880110dba08bc6e8424d885e35c2117c0110ef6077417c87570e5e12ac1898ddd0d76190c716401183ba04ac023800f00221b2c38f85b71ba20ba4135824d08c626543b8822f0edd093617484af0e6a16c42ac85c3049909ae2d88559095e170c22e8735049b39a415e826f051a1af2008c5c303ba093435e867500221b142db85b104d61174141426b8d8a16c40ee824d0d7a19d42e1812b04d60a0e2ef82bd0d8d09ae023800f08c6265436786cd045f0ffc788401183ba12ac6e88011098a0a0c198826a8023093435e86750b86004414c850d0d4608bc39142998026012c1a686b8845f1a8c0ff873880233744023800f002600f41178011053108be12686c10bfa1afc32e84ab0ada011c0078013007a08bc22e829981c62222117c03d0e3a0f5c70184d502d605c41918c7a8023117400880490b620a642868dc30c2606ba0eec12b0daa1dd425e856d03ba13141178781056e1e7426d85bd0012170c74886bd058e117421c826d0ab2374417482c90e4a16c414682bd0e790b2615f8ea70e9a367c37542c78012004c01e88890e7a036c3a68047001e038c15fc2fd1ba10ade25e80130096138c1a7829708ba00244c987a08533170c76c8e90852f0ffc020803d1c32165c22b422f89361d920eec6d5097a077414b826a83bb12f401d82bf17de1d941d48f17161504ae261822f03ba) (ReplayFast.packedGroup 6 0x8ac13740fd97f615f407e422b84ee08aa34cc14719250a2e144828b050e33da290c6170a420f6440a4001855e000234bc05f1d5d1946328816a852b055c0a08b368117022c14a86608c5b188c316863b0afa1a560ae8b4a8d1b055c58e468b985e0514652463b8c76301a33bc67713d619dc1ec89be8d132d140a58c8e8d0f003409846838d06055c0ac8b828d072d440b08cdc8d031644336467d987e04ec65745bd84de16f2339c5391c8119be29a8f328cdb19bc336815f02c22c3a337c15902a6055c58b466d968a057460546678a2a144c4e440fd81fa19960a98141180903f631181471931029e07e80a68ca3064407d46478ca2191a330c11b1afd197e1bf816b0cb72d440a58c988ca3054c0ab8b228c9315f459f464796a2057460b463b82ba2d02316c62302ba2d42144ccf91a560a24615461191620f7c45b45bf8b7e00222deceeb0b7a06ca2c1c6110b0630fc1448d0a8c23160c1438285183d160e6838c3905163502050c6b90722184204cc0990141029e0538bf101fe3022290c6171015100648983db0cdd074e0e981cf03ad0f8626e851d0801026605280988143026405480a11695009e012802700462c421e8c5830a4218a21c1c06b07a10ade672857d19bd05ae0b588450a26210a158c3830d590aae2cc82b682cb05946a28c7b055e349a0b2c16518e20aac6364165855a0ac4690409f813e05920b5c515108d04260b5815302122f3a1eec3e107ba202a313cc5d0afa31a2310c0350c4118960b98ba48c23148c28e81f11f1d00de01a8036868f02943084165868e05945da8183189d188e3118c108c0f181c308410382c605b40b78cb881fb040c07e46078152181a311cc070afa305a1a5c02709ca0ddc1a54037807200dc6354621806e00cc5d4460d806a1832307c60f1946060c628460f82fa05dc637460d80662e9a2d7cc5702da32da082c60d01f7183c00440a7820a040c07d8c5e813f05942d7817102da2e9204cc099013e029c5b540999682028c667409781322f1c04b8b408c2f0f7c1ed88028213318c0c28cec81fb042407e8bf28c2336fc6dc8bdc8c1f144c6a9460d8b7e145433b460b89a2228204cc09f01322bfa121cc2504862e620b5cc1117ee05ac5d044e3918e138c467460781362f3a2ffc4d309a235d22fec2190c51179604d80a115f1177e11e8241172d110e1e280f081db113407b40c7818e03b20f0c3830886045423941db863e0ce20ecc4a5193d075e0ec81db03c2075c69141db83b234740ed8d2e83b307640f181df1a3d176e143828b1a0517661ad89fd0972207a2e2c5c50fe20c5c3ed45c586362b822e0c35b141915864ab81e90ac223922dfc1e907be0f6c4cc45b58baa115a2d9c9071bee091a2d7cc53192205ac5de416582ca05f40b38179174d05961a3816502c62eb2000c23f00010e2e1bf838b02c605a45d9437f8b5e0e2c1bf45af976a313c0c28c968b2b0e1c1f64293852636a22adc20109b6156c2a4458f8aea398a2c5c683073d161e0658e7a8a7b150c29e83ce8b0b01ac03882548ae3389c15e81e8871705941c5456d80b61a522aac5cd0976367a217cbff1922053c59c441b802e15520e6c41b085d068e0d181cc8ad734641448d4a8757017407183aa8abf006c071451786120c444a3442f885e21b209ec143027a3032259c4b31a9e1ff2259c125024e260a234c4690a2e210451584b31475155600a827c8a67363c48341eb807e07ac03040138212004a24fca2d1ec10b1e163849e8a5f056c0aa8c148a3f31146aa815b170d145e28b8ed51061145e25c882a87c7343c1f18217043a2dba1f1c3e316b9138e47583d911b113567d1897c88cf2e04620814f19b50326064831308cd12ae10e84e50c51123e7138317091d128602989731315014e029897107b625a2247c48f0fc5127e685821916f9126e10c8b7e891f389c18c830b005a2642233c46712c111a623484af09521294511446988d220e424f882e88d3129c251882888cf0c2c4c7446188c2229c18d87e688c30c5c18c87d6885f213c18b88608837106c217445b88b6263c4b0830911dd116e22d88c1062e24da22dc311061a22da229c45312720c6c3f7445386220c2418787f888a312b425489e28893184425184af102510de62c816b178510be434830910a5106e188830d10990bf62dd827505fa365213bc2770361102e00a8edc845f0e5c23c40838b5610741a28062805f38fc041402d805e00b41178958805f00bc17c840b121e276470f82750b9237440f98ea70a9610da205c42f005e102c245893288170be46e8842f1c3e09d46da81f31d4e0ca4193854b052e0a0c2e981a71c6a106c53388590815106e20d848b0011106e13a8e1f072e17942e4848b083510be017802d05f229244de892b148e172470f82750a9e239c6e88ea7148610bc4494437939e275c46b887d085f145420786970725106e52888ef1136145426b856703f214cc207c5ad0ca619d427485dd034e0ae4141402f85f237440174403840a366a095c967128e0f7c4b0402f880600bc09582f90aba27646bd802d1492123c50d412b805e04ac4b383e5034e16d42ae82f90a9a145427486530d2e25842078947117a0f7c2b3857e825700bc09581a707cb157417c8f4d1b760ca4712412b8b920af4095802f07ca172415e842f034e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a743ee43f3901e125441243eb997231140a18b8687c325bc06d893c87af29444c380db12b50f363568e848783223c24988748777271c2498a3a876f271c03b889a871729644c580db12b90e2606d87f486ff123424c89b882df275c1eb89f2822b05bc1898114861f0c3c188c311047a090457e43118db22c12187c2b7028608fe11f823d04822eda11fcbbd047e327215bc5df184e08fc5cf429191ae145c4bb428b80c60eb41d38a7c845b08b4502848b135108b62448495137507b67648d8f142d078608d8389082e11d20dfc5c30b623a2c15e8e48821312bc084416f8ffe0c443f14147802e10ca08ac31b11850426251883481fb20341eb881681872644424830f11e502c605886eb07b6266a029c32f00a502fe0bf8bca81630f7c37540a18c1e14ca045c38b06fe10dc0b78624800b030c002861480c314242bc405380a6018c1a285a50a6e166419880611aee3c5418082f9064634dc21280b080c3014c030846b08da0aac191833109ba136c28e859f0b4a137c1808ee91b5a038c116800f01160eec04f83e11d6e1922045c4dd09b614740b5835880c30c8c19880531e2a0c0417c81bf1d0a04d4030808b01421b9c25785d8814307b408a408b89ba136c28e816b0cca2b4a030c66b09ba136c28e83f307c201fc32440538142362c1ff8331064617ac2f6830306020be474a80b108d611b407e808b1a6e39c421286e5069e051c029806b0d6a04c437081a880a7004469b80bf00c207ac28d82510af2014c03981310036034408441479a6e18b2084c109087a0a4421c40fd81420cc419185eb0bda0c0c18082f90162362c0458d370dca39c407e408b87fe18fc240853f087a3e2404585e481633a546c583ff0cd63a1405881471b4e3dfc0f08f3d1eea0a2c02d84f31c2a14a20f0c3f30c59051e33584811e9223dc037809e81633a146c583f30cd602c46d380fd8a421a1a058ce851b160fcc1db40a181620cc405085eb0bda0c0c18082f9064604d408a83f901fa0f0421286990daa027c21f81e1028e0f3425b8449094a0f6c4f440fd81fa105c2e9808b1af2027c15b85d50ca239e435741159d0a03f42f28f3d1d6e045404f43b78a421a621c6c0090766207a058c0b1066217ac2f6830306020be409a83b707820e342f283eb0ae63e221f5c1a900fd0f0620b808b0baa0a2a1dbc1350cd63a1403f85e4871b130c0798146816302c419880a10bd617b4181830105f204d423680fd082e022c0718d790baa00540b5807d05b71abc32d40b181420cc418082f91d0a04d407e40a181421b7c05885d507f20cc42f5808b05b61932058c38d03520fb2050c3230162028419885eb05f204d41c683eb080e10f42208445013e0f041db83d4880f11b42b283bb813e0efc1dd8f2c87d711b41f5809f088a1592058c0a106620e3423a811b022a0c8c18182f9026a027c73c85e481431b7c23683f906620e342f5830306020be409a84071cde193420b86610ba6038c050843d002a05ac76186910d5e02c432f464d884a3bec2f24407911a130c36580f381e6101c224881888a316e435c438b82460e2a1c9c4af08a106862a8839280db01b40d04567822e1932122c5670489031601280c4800702a400146eb93e20f644e346e795ce2ae40b38ad08a672f6c5d5817917710b4618982d0845b130c11642db85b604d20ecc407089207620f6c43f077e07b2168c53305a11b966c583e68dc71b8c467849311c11b8e24c848d11990a7e004829f06c10fae05883ea8dc3175406c46df8cd61a4236ec48d0932125c4cf46db964a086462d46d9847e2d8a36bc5771ee63d52103cf73040d093e63b8161165d068612781a08d1b054c346466780ae06c21a0c66706811b5620b8eb70bc91b463688b8b074e2e32368c3a9075a35aa367c87304b62332366ccf519a615f467646498282055c3248b3a8d971b2c0a0815716791b2e64b814b169d19263248b328d571aac0a68159192d1aae66d81411961146636585190d5605345fc46cb8a321aac60546c9986631342be8c4a828f1b2464b814718291b260a0815318051ae61f78e788c7718ec35c46959ea219b21acc35915a51a360ab8b1a8bcb17943468b3102ba2fe2346c14b028e2c3a343c6870d2a3042316c2770c8e15f4316868782a61a3207ec0fd0d3113b62a685510c510e4611581b686833c7c4e64139819604e2015c68700550a2e1c884ed0a3902963e582ef0ff5025e052809685130a2c14440a383820d041e7409d814602a404e8afe80a7148402984e3061e3592363ce09079d14660af86ab028e323a145c28b18520a1460c41ed83da14622f2c1530282055c58640a5814a1792303cc0502b62cfa1a3c3470c0d142e2858c55177e060c65a450b8d8e142c5d746c782fa05dc63d46c59a8e355c1438c468d873c5c1998f7a8d732d2c0b08cd68d6f04fc09d8c428d5f05040ab8b3e8d5b106404544738096011c23946998d5a1a6460846ad82a60504600450b82f22f8a125c3c90496142a355c15302b205045fe4383851a1982167cf651bfe04cc1678382856f0adc313ccdf18c605e464942b78c4e1aac2be82b702f23262355cccd02f2322a07fcccb02b205845a0400181fe0002351c27510b11a7e34f829582b20a5234fc689029a0584598463b82b2055c5be42778c76055c0a98b128457) (ReplayFast.packedGroup 6 0x2c6204dc4670a5e2d3c0a88b208003026c000404d809a355a0b3c1671a6108d66568c3d02862de2063cc4702b62e22026ccb31a8634e463c8d11009a031a08ccf0b0011020608c808119c5061e07d8c91030e313a117c3851e5207aa10fc3fd08e108062cc85a70b4a020a0bccb1708622d5a047c08f0c4d05de0bb846508be248a0bbc91708c6248207ec61701f901d603a8c9519c205e46324035806a080463e817717c908060bc817d176105c620387e482db156c1008af282cf245468485fd16f1058e6ac8cbd028a312201acbc1196e060c62b4033806a00cc5d841198102046209ccbe7197205dc63f412f883e0e1c71941079ace344c6a88b850956357a080c101020e04345f9412d862a114a042c12d02ce0212096ccb902e22f0a040c081020631640ba8c5281f705ec0c08c6081df118c22f89a8811f023c0b3816318f5023e65a816d18a902060b3816318fd01d672285ae8043164c00fc081003e0084234852700e9008604080090766374400f80fb005a178c2e18021011e27f44fc8aed141a28241fa86ab1bee135c2d682b90a2a048c077408f8d563744004802d10460f040918e710cda023c772824f025a37dc2b186bf0d76047c6eb821e825b289c4ae80eb10790086004802d0b860ecc6e882e9025e04b41d0852700422bb45068a0904f237dc2d68515129622b413582bd123503ee20b829f0a4e1aac738813901f503be07786bd05ba22b4135867b0d423e5c48d421f944a28cc11789be827305840ac8b4e81f7336c0a9808f1882019409c408f99b6055c5c0407580120d841c683b3097627e2015c0cb0055007e0408075003e0ba4260401f8982002401685c30766374424e847d08f6131411a808f0b7607cc13a8e1f1b6a152c19383070bea007c2e084751411007e312801e811f11f411a802d00120ecc6e8849d011e17044418aed1412246c28a82b905e21aa418e821f116d023e23e8235025a04bc23d8dd11af616e470c8e7108e20eac29a81c11bea36b402d8055078a06dc292818d011e0c7470e83390b46092c16680fb0d050b362248896846b00b400483b31ba2208c75382a90b82252c504891b0076237203ac0810012374424e823508f20a7c6bd85b900ea152c1dd85c3044637dc14a833d14650a5635e86750d7e1acc28a826b0b5214b2111c821146d01d620b80091ba235ec2a58075131e28ec09482cc80eb0f0411180750762158c6fb86bf07ae047c14a43b1931614ac14a42238b86088c2b18df70d7e0f5c7b883e88447262c5138a37125e225c5268a2d07ea0bac0fd83b10c5e088a23cc0bd053d11d628a826a846b020411a84c0889324bc24f89c2857316b428a85631bee22b435f82b90cfe3b1c19c42cd9456263c51d8933138e29442e383f5072e0ec43388478845f0fd41174235882e00241d982cd12fa0d842e089f9110608d41c6441790460a7a14ac2950d11101612d80fe87d325c44e380db127d0326064898f0ffa0c6449b43558b82362450442358ac615520a6ce370b2102de1aa835300be39d2040c0b70102105c35584cb098e053205bc081046a105c1f48161016d0fa626584c702c22d3211ac0811d2e08d21c0c15f1825020604084c08687019405a807a85270404149414d829a3252027cdd11d4e013a149c10d18bd087610e8d0d093634d208ccc9702f2319a05bcb4f09a22e42040c0b71ba202f424b8499133a26a44d189a71356129c04040bd87d218fa05bc0bd07020d0c05b866d0232032c1498d7b0c4614ec193801905c204c21c0c0bd0c263a9c08c85090cd90896248807a817b02f41128343870210ca00fcdd11af616e42388e19010614a429a81c10bae382428b805502de007c6d681bd0a0d0cee295886b05e223f2166c47b1ba235ec2dc847108ea3862112c0bd046a11f43098ea7044a0ce41348f0f0d0108967538f0f0aba08d42198dd106521314154831f1b5e15cc28e85210bbe0b3205ec33b067217fc1128449025e04b41068021080a0d0c05e4449985a188c2ec422586760ce42ff83ef0aba184c2cd860f08fe179c2a482250cd90cee2ff860b089202dc2ff862d016e0b742ff847b0bce0cec2f486150c4b0f146e884711c32188c6d68595003e199c141444987de15742cd8daf0652179c224460b8bfe182c312462d9bce1852312c0b7185a1854311cdd10b723bcc70c460b87de15742cd83290892179c731831e859b274416684971425177630585dd199d176630786948a37146c2ec46158cda183e1e28e9c8bff0e741f345e7877a13122efc15f02b2188a2eec4cf19a105be02c8638816302c40b745d99c4e3944424451b9c4e0c3428d45c587be0592299c3df0b89030e08a80c28a5335ec2dc8e1903820632290c5ff19de133c679451b86321ffa10ec51b16da087467d451b8436085c5ad420388c2080c47c43819ce218ec0ac8161099e2d321a1c38707020d0a28bc34f03820164363450989221642279c5c30d4e177226fc5ad0bb9112623f82350a7e112225bcaf700ca3a22240c983092625c21d8c5e7076111d626280cb03823a540988ef300d6063221bc0b114b108d623a8234882f10dc20b4433886613442698d5888933ab43394235889208d46784475898e132c2648cea889313442698d72886f131c2658cd8886733642678cd6882f336c2688d5a880f)) (q (ReplayFast.packedGroup 6 0xe8404980e701d200540678055090a01bc2a3853f073a0954011409387420e1c6bb8e951dd20fec31f85470a7e0e8c1ce85ff098a00440b5841d0046081c129806f0126079402c80570baa36141a74023812a027c224801d04b6008a05cc0a10d3d02be26e839d1cf902861d8861306e9027602b805b1e01023e1a083df0231006600c880080eb02e411c40359862329c0a18b6c80471f943ec82bd0fad00763e487d50f8e036c3e94019825220da009c0b302390006260801300020d44056866b017610ec19884c3031a35ea002c16d03c90006009833506560cdc6ef8e3b0662130c000800502220a64227844d06ba02b436b853d003239bc29285b70ac900667748135039e00643714005802600140568195022e0b5c1bb40058026377c19b832b066a3a7c00084c31c760cc409a801d000a37442928e6f011d00161fc85b9015e01d42918005014a008c0d181cf088e1b5a011c2510032031428580a1052215f40638234800b084c6cd828f0356074c3108019018a00d428580a102020de404e800504be18440118713057a1be2062c4490fb61f842e287d8803b377c74f84c31c76082c789811700ea16e40718523003a033406282fb1b860d3c70940f981860cec0b340c59e2a19bc3398e5e814b146c19d8234809b0df4026408f88b6073c0e98621003205c401a850b014204041bc809d011e15f41be8d5718f2060c5f0408f8e1a098200cc30f082e2da412182870405000626183af1bbe38ec1988429026a159c75b80b30532065402380f91cfe0f1403d82131e2a15741478019002e00540338669067e072c11883c70a4618840eb8f250366326c2048001006a142c050837901520014148857d0d8a32ec0628c46800b07a40618e2704c6105415e8728800304d400280a5000100162248291011e34ec6408d63188e2fa405483dd0009023e224808f05250296345816504821f9a047c13507be0a442be880907321fea03ac3650b69004e09a81150872004a01bc8110ff61fc40528d80802704d408a85e508160c8c19783030bda17ac0b58377026a0e841c38ee909860ebc21484090402052c11383bf079201b404c80370446004c03a808f0216071c06484b304660ea459c4013802605943fa848d0fe5004e09a81c707ba032425986d3002632420b5c43d0495052e09a8ee9013e082c2618201083a052c1dc85b5089205ac2ca83c500ae0bec6c2416b8a3a05ac16d414b8986052c22583c707860d940e084471afe15240d2805b09dd052e09a83a104163ba42da86d707a61b8c188814b047d102e09a81150d3d07b63fd80db0fe1045608a81ed06460c0c75b842500fe102c03e4425826a027c36e838c83db07b409a851883db0dd408ac4c3026a118c30985b907f23adc24e851905ae1094191832f087610fc0298efb013e07a43e887ed10921ffc36b811503d9118e30983b088b715dc702445389de0d3a224c1e91c4e212406d87fe85230324299829088730cb434f430b8ae2389c47e830b0fd908966fa80150449106e0e085a308ad106620c8382882b32a461b81451a7d0f4e0e781d100b6157a105c59b0b4216941fc820a86fb181c0a2814916450dee3368da906710d2e5bc815d18790ade61a815d16e50a9e19683350cd90096012815715f62c045848b070f6e0d2a012c60d178a0d2c5e64023804a008c58a423d8b86173c1534219847a11220e6c3e7056e07343458218854f172c4b2427d8b2e0fba0e3c4d3099e2d340a58c9481270fe477484151b6e115c6bf841b04fa0a9c02a81a5038e024a1bbc6dd053d0dd60738f0701d10a961528497091a280a152c2a514190c262ae8e70858f0aac21c429380120fa41c58513092628d2117c29306ea35d41bb8d68835308bc27f81a885630ac4163429386f20dea085c10b05250ade15b837e85230a4422d812b07be264418488f2829f2c240a78bd086f70dcc1bd8d6e86eb0dd41be8d6c829f053c5d142c78cfa335a0e6c107058e0732124c591049239c2000cd4118ea34cc0008bde856f16fc05884a10b860bb41e980db09c622e2120c2ed1c6a09040b288ae850f0a1c43b4241848238d411f8145056d090622982410bb630741428c3688a7114c14382851729114e5dd8145173511261208bd4843332bc61f814316f905e60bc821918350f6e1ed858288433c54210443783e206ba000c0011a4910c627d8578816302c421b42b1856204fc0a88c008563324c0a28c10849f0ac4127442f80120ecc46e412182420022200c3791ddd0dfe200891284470dfc1114421840a157433786730a91107e1fd84208803100472e441798562d9c0a18ca0880f1264246896e87fb126424b899c87ef12644dd43e5893225d21ebc96b01b624ea1e6ce710c750b0624b849905810f0624b849912050ec603e885700fd0e861d0815702822cca1d0cc8b02962d021c3c3a102ae0e1a1d0c3a11919054e42d815302ae2c521d0c14b16850cf62e6833c870f050459a42698aea0952124c26904910e160e48504867b170c2e78950862b170c25a42818cea16c42a6851505020fda166c51510a10ae606d895309260fa2100c59f0401067e71283e51c4210440cf42b1856204fc0a28c16856330140a88c98849f32cc35b8cdc8237046c158424b9dea0f320e2c1c51d6904f617f83ee827710bc09e8b470276) (q (ReplayFast.packedGroup 6 0xdc01a8047051600e401e8acd14de13240b08ad1001e2b12023c023055614dc2cc864f1aee3c542f7807f04ae014c11140439e2a13c201ec4d300f100e600484db09ba26fc28889c0806b080401b802389ba136c0118497093200d201bc55706b100d626d84dd134900ce00f8041007e00f42cf85a509b6137415d847308561e5c3c787910f26144426684f6804f018c272815714e1005e00b8658804b0c242f7402380120ecc0cb401f8096012406040178282055c5364015855e256a007c3010003000400b80150b4e003c42c80150a8a169c000800f096e0b9a00ac017003e0ec40008015001e009428c401f800206ec00ac0171e6a005200dca590a2a294200ac0171ce215740008205005a0be4208801700ca0fbc43c85970b3a38940188e1d060e0ca41188e3500360054068890d01da1a94099824d1f0612fc03040158aba0004102823110f23c3c10980171d6e029c3108e97068e3c3c2c880b702de19ac11781d70866177400a85df03d2098c4ca8784803700241d98354802f006c00b8001003e045c071827b06560cc4171401f801e007a00dc023002e000400d80258656365a011c0170bc9007e00b869e8037005c19885e4802f006c00b85a70a8a00041708331003b3bd41008f0f14d218f200dc00105b2005c195866d1dea08047874017801e005c19b8001065638ec6ef84110a4a006c0448ebb1e8e0f2c1048dc104a6168c70b8d7c803700041958e3b003608246e0825104d235f200dce3b0002100c20881b7005a0cd406f832b003e08346ef849d0036087c0e4848f048e11842d986bd0cea00741788629112a3d9c432401d88c20a2412382b704320af400388b2803700b42088ddf01be127422e861d1d56007421d8d7b031a006a00fc34b02be058458c401b891e118412389930cee160a00bc00f000219b47748dad1e1e34dc023801706f6104443c85b9003e15b4709820b0836370200bc001001e19b47878dad00aa011c02d805d1a6e0ca418e8e0905ba0b7c00f8d9b082235ec2dc820b0a4a0f1429a80831c261a0c31d85d50146046408285bf06fe10cc178889c801f0be4000400382522002000c0170142000c00b800f00ea1a7c0078017000236b47878d37185a11ec02e85b91ba2384200bc003066e003c28c8003001e0d0c336400f865e000e001800f002608940018017065a146200bc003064e0cb4124800e802b05641c0400f80060cd419682a71b521a7a002c5710fd9000e0018e3b000a003c0598e7f00f6157400b806704623c942f7400f8006000400a801b000a0cac6ef8e9f017a38ec74a8dd1009e0d342928391001e044414c80d5015a12142a3853f073a095426284290049003e71d83911bbe149474a834d1d3e007402680231e9212fc052829f001e00d42be8162804738ec1c88ddf0a4a151c29f83a3073a024412a81cc803b19ac1a8401b80063cd40008003002a007400d80051ba2377c616834f004638ec616847b1c66051c0d78027098a10a414f8499092e00cc4d3402581f20094019c3c107b60b02013cc2d08f638cc25f829f07fa126424b80ef043a21ba012c00906c2048426a8315085d008e6ef8eab06a219ac1b58070803b221c001401b9c760cc4027400f90fe05dc1788179051100161988003802a000401184bf073a0074616847b001e09dc3368303004a1a1c2f685eb0646359400185770ae6030c2be86470a3a162423881471559000e6b286870132054c13b800300d60f240988059003600e41b7806f00d604c406880a70036077c2a480d903ee0844036823b0bae032418585070af60f7c21b8037004e064412f86db055a24d4189812a80071a1c61683cf0006138426e84db14d210b479b8042800709dc6168fa100e6152400d80d101b20844053823b04a200140d48501004e370c323869b06d215f40018119069227ec01940258002007400a800f0cda0c0c23d8023097e3d5c1de83b900b20c8c01284e100df136c534842d0aae010e0da83d0804b19b461682770bd617b404b839d075e3e84039854901b2006c068821104a20014013823b014e19b40a985eb0bda00e40ef82b3025e2ab41a9806f0c8e0dc42fd8655053e175c27a804306be053c22f8499004901be27e851c80b31a34607815d1691003e00e8e710002008c00e82c5001e12fc18180210c26116200ec0150bca0004011801500b2146473c839d0bda2fec6bb863f090a01fc7c480550aee0354191809f02e2007412d844880b30004011839d06060aa40ed4023898a0054011866d0646359402c83e70d0e02c4250831300dd01666b2866d05ae014c28d40238002008c23e84c5002a0b1406b807100ca0164181807c80b30b140688065185a0ffc19c807d04fa01ec02c866b08ae0d9c2c7831e80e316e416382d68047000426283ff002a12742f2802301260f9c038409387fe0c0c034407186720ac418380b106fe12842df8a170d76190c716806f81fa0e32011c61300d1005600a80cb026201c400b80011a6e3c3c1008dad008e016c02e847b185a037c01184bf003e16e430985ed083a02bc2294023802a032c0988071002e000469b8f0f040236b402d805d08f611f46168ee9098a16e4309841d035e0d3c2ac8dc309de15242da8575086100560008015066202f4789401581423ba400080b906460c0c2f685eb070e) (ReplayFast.packedGroup 6 0x16e409e802d08220be401282230116025c04a8045091a20dc3e687e90d5220ca04bc33d0ac617c435e8675012e02644a989550336255a04cc493091a24fa04bc02b0926253a04ac5630632186c0158493143a288432b8a1e8117063c66a8d37002101ce13a84110b720be46da813d06560c9c00882830d2e3db40d8405585f21574041820501263db4194832b064e015420180ab00ae3b141738001036609ec02d81f1013a03c4127808b00e5015e16e8dcf123e161c0a6805702de16f2049c55d05f2067c6ce805704ce247a048cef10d7e1acc2e184d70a9a16b428a8ebd0d26139c2748259034e36ec36783df074a23846c1888e811b3bc435f86b3082223d44aa85b10a9a0b3428a8ebd10ce3e2c27440899182126445f4087826a129403640858a9e15344db40819356021446489a90102387c1eb4081927626a42e189a70ac602044b5880512060af418c810f0822268a042c085134e158c4d485c30a2a268c0438411010225aa043c085134e26a428a85d11345021649d808512d6036c4d44085810a269c17a82751276173c1cf86bf0d7a19fc0d0886f035a268c7b1840f135102164d389031276070c4d44081920609c41768f9f100900ee01d85bb027a00ec502808511b6280c4a48a07062e3bc435f86851f4a280404082f91eda37440f7403b805a021446d8a05123210444ff8a0300762522042c02d103a252418c8e1f123210445028a0313fe0af408740819c3e236c17a82750b763b14173862b010220744a48541037a27dc0758a070b9a15bc40d82370d7a281433180850a0e0d5c0c98434810b1afc33f88810a1a0684501408385fe082418e82651b363adc09b40218b760a52008c01100410206008836c80ff0044795407b80220cca03cc011060901de00882e880bb154402e407580d21302039c835106e1454419406d832204941768c97066232c2020c5d300821152035c1df03c61602034c00f00ce130c035843b08d601a434f861d00d901a62dc85ef08a201a2038cdd91cde05bc0f5406d8b7217bc29a8539079e11b4275406b8b7217bc29c85351ba2019c2618e131c620704035806d079e1a7c037c0ad047101b61e286b10d3d01ae6e881c10b7217bc2288efb031901a677c818c8087010c31940679e62003c05e404b992e32c40a8815518062cf42e98eb7011500f601e84451c79006e0278613009e006c2938301008a013c00d85270662379c1ce83fb00d23cc40258027064634dc2ff86871aca02c418984a08097013c00d82f90a4d006e022801b009e003c6bd854b0a6a0004004838b001229642e1804f0f423744526849d1c3e36d413a88eb064e0cac1418e67052e38d4135850d0232079c283811b0041006e022804f001e35ec2a580bd1ce2374424e8009009637dc44d801b138e0edc0168e95131e0bbc5c1816f1f063b340ca838f16f60e9c1e6404b809e16e400781231ba2000400486bb0c86012c44d8a51005a0a544c7858d05a9012e35d8643009e003c7388dd1000216e400485c3052a18a46c989871c3e36d4474832b06521012022c7f5008a00240278001001e210406d87fd1c3e1f8418b8613107a1f3c12d8ebd1ba220ea022c04f008a0be42938ea2808b00240228840804f16e40138f30808b0e243fe4011808a012c1f6801080cb0de4086860280c70344300406183b203ca02ec1f904b6091201ec03d1b99013e00483b3009d01666f28e1d04ca0c742c2808c80ab0bdc7b74051807a03da027ca11103e283402a804f12fa014417a8f6d1d4e0afc0f782fc80a3246c02a89fd0972014446e831b0ade178c027897d0efa1dfc2fb86bf0d7a1acc20880091412170c08782811d7a1a4c52f82c303be0fd412e840080ab01546de8a0d00aa268402888dd06362bb473386bf0c6219fc02c8009110607e403b825b0342088475e850d034e370c504405980a22374027897d040a01642ae894b015e162c5054059809e25f4102855d001202bc7a540559342014446e856f13b612f40438395141a0f641da865d12390146028881f1422013c4be894b0632246c208800914120af40878a0c80a3013c70f897c809f0b2c14f40379ba20fbc314402b936626d42e189b10ac600dc438804f1bd21afc359867f100e00ac6cf896d05f2014470f88cb034214546bd8559135d01464d9890508220b344d7404f935a12bc4034037860615746bd802b87fa26b2013c02b083d00760408027003900d601a831b006d013625c88848007049c0014049863a15dc028400d801a1062023c00d1afd010e006838280830034330403f801a0a3201ec00d1d7100e600685aa806f0c6445a40358fe60c5c3ef403380d63aca00ec081003a061c0818c52804f05d40c340238046009c0c0817503122ed2013c023010a325c0be8bd28047008c01380bf1921009e0b481731779008e0428ce2803f034c07a401d82d203ea00bc4a908dd00363048063068a136c26e84e1002e012401f8041003e003427b8ad30f5e12c478a81b0801b005c019849d008a003403d803c802f00dc01182ab00c60d142a185a509b600d4021802714de0eb401c848d002e00740b08ac5001e0a6c23f84b1136d009e01b8023055600d40218027099600f60ac815714ee003c540402780c6150c2d284db00720eb42498017003a056453b829b001e009c23f8a32806b)))) (q (q (ReplayFast.packedGroup 6 0x120c2938f0f07e609fc00081e9001206442578023066e38ec79a801f002a06dc1f140238136164474b80b502de1b3200fc27f000207a400483371bbe38ec19a8e9f002a14940db887b0d920f7c2b5400f801e0f94004400f8012007c007812303d20bb4138802305a20a72011c009095e12a42568a311b1627d2007c12303d2200442582ed001e1fda00fc00900ce0fcc13f80010012008c036801e804712bc25484ad1462121c4fa402184fe00040048005026a07f4010806d106d00860028984803f25fc24a8974803b013c24c8497010100661f089ba802f256c24c8940802b081400a832b05c9005679a84208027170c0108df680170324005400f861a00ba001c019000604944c2400b808a002c000800f002a394c00f8013024a260449b80eb18e605240a2813f16562fd42b38c608027002c0078cad00263adc59c815502b632440378bfe8027002c0078001002a007c0278045013e039400b85670026378c13740178016003c65681611671002e0228029002e002c0118e3b1bbe044403f83eb003a00d45ff401d82fe2e7c0a18b04801701140148eb7027638ec6ef81110016180200bc01d002e00e40188eb707d500e65ff8eb7006b2ce40ad8e4a806305ec5fa81431d6e2caa014c5d3003a08e405680178272005c0bf817b1759005e5de818518a50056034804e801b19d432985bb0a5a16a42074005800a003401d848d009d00361ad800d005a0be400a8411002e265424480291c3a09b401887e911ea249c18c8988806326540188495132612bc4044031906606fc4aa40298822003401680350072023441981bf124d005e244802d001a158c0fe80290be21afc33f86850d6600542f984111482005c0188a450a1e0122018c5750062224411489ba80630be402c4017906e00542088a41005a00342b181fd005217c435e86630d7e1a142f9800505f223944ab831b1ea6005c5228a210baa00c4448820507e200040c880dd188a0cac60a40318c6a103402e857313cd00a601685cf0912255a00ac005045a104470f802d001a170c4ca80150d7a19d43f58495091226da00ac5c31b8e0a8c01a400d854a0016002803d0bc200f40168563006211a400684111bee1afc33f801510f213b4020857e802b00f417c8f6d005a00c426084690822003428e85b9011e00a42ae8083040a024c2eb81d1060e0c9c0288d291b1235346448043002900a66ae8df70d7a19d435f867f0b86158c16584ed084602a40148629042e086c68d8b930d4606d2014c67f0d0a1acc2d68e0d09be1fac08f84e900520dcc035810d050a0bcc0ea864b09f21bbc302403d805a158c01884c108d21044006851d05f20b2c02a819d010a17c435f86bd0d6619fc33a803d007e16b428a8e0d09be1fac2748d5d084615fc014806b02260a1417980a90dd218dc032403d87ee0022018c00d005a08f420880050ac600c400481fd0be21afc342867f007a01242878057148901262a680090ac608f4765857f084625144e985bf04b2162c6e588d50372012202bc00909160d0201eca4109162732018c02d000a158c006823d082200c401e85f10d7e1af4342867f0cea00fc0218a4b12b604647d281ff11d2387c4964043805a08f42b185f10d7a19d435f867f00823b2c4a089c90b1607fc4688e1f121101062498340807f26dc5198a3d0a263b2a01ec047007d00c6002803107f20be4016803d093a018402380391c3a37942bb85a304f60b3c2218454807b001401680310b7206641a28e12807300b401a8090800b003401681e913a2389c0208569007214442d680050b1613cc47185711c3e24a2002c00d005a08f401c804113a2104428e82f9007a0c7470f820d012606d40f485ad0a2215a471384f3000a15c418c890b10ba355c68a8553072e085426c403d83d200b42b48e27091e17e435f8685084e23ac24588d28073104402d8a3e80630034016823d0822147417c85b908ba00f401c85a3087a38741cd803103d22744713848f008217e435f86bd0d0a19d4021805700b7272c2458a4c80af14442d6868f1f523222021ca3f084e238a020c047021228da018c02d001a0be401c85a31c3a0e6c22e823d082200c40238055006a371435f86350ac2297c01fc901146500c617c80390b4600c418382e10a7635ea018c5b9007210f417c85a3088211b4235800d0822147401881e11af6365429a85390a76161c1ea82e10da20cac1a08682806316e417c8d95007e010420882f90aba0b24018807b1eda015c20140419ce20cac39d403f85f2024c170820f00fa147a01cc5b908d60fe4208803904f600fc15080690082373c1a7841280830fe4021403f8b720fe401f843b008210440e083f90825011e25184b90089003620882f90b7201cc0f385d5012a003402f805b03ea1b0c03880470382380421d8337012d00362088073012a16e41fc85d5007209ec00681dd0aba10742ea81c10116115c2b680f0801b01cc1fc85d50822025417c846b08da003403c86c300e2130c04bc0610135025617c841100e635ec2dc83f90baa00e413d827903ce0be429a853b0756025402d804706d60704707831d038902562ea85251caa140c0e48363063a16146f2408b83823ddc70b407385f216e420880731af614d40458d950c56365c6f285a30656004434b8e6d0709022e09184c108d2) (ReplayFast.packedGroup 4 0xcc1e7401f9ba2377c072834f1c3100562628526801f0c0400e80bd1af60c246e886131b163a540a383e7094218ec1958335066e38ec6ef8f4700c63bb40d88525069e02240e48107025a05943f740098012006c1dd400d809e006c09a8074801312642988009139e15640f989c7005a243c0008811032200344de86130a4e019c0138de7028e275c02986971a6e0e74198832d035e0e4c661400d90220034487802d08ee021a006c02d12ed002601689770006275c006890f10220494004887d0c2614c2006c9d70a9a000c28a8301001e26f42988613017a21f409181fb05de251c2e48679001a1912007c48d138d002613882cd03f60bac32040038006002424c880e8007003c2f980090006048c00f829d001212bc00a401f803e0ca41958003001e17cc00483010b7607a470f8ea7004a03fc24c88d504b621ea00fc003001e17cc6da8009003e12bc14e401f8246002414e801583d200242b184991d4e25d443d82ef1b3e163416840038006019c00785f306020054753851905a61a7a00ac00300ce003c2f983011c760cd475381f31ba214e47a1822a80070024116800903fa001409a8003001e17cc180807503d20024025832b1bbe3a7c65c8cbf07be27641898974801f0024007848d0041003e13f80010012003c17c802d0822)) (q (ReplayFast.packedGroup 3 0x3c00282f90002149c003400f8012000c180800f1c3e001400d80131c4e123c15a8a170d82186424c80050036000c00485c311a620340c88077024609cc0c589971b1600aa009c00f000a006c0098015000f001c0404015801e001424c801a8027000c00485bb0602001470f82751af6184c2938db51ba2152c42c849d06560ca400980ff006e096c24c88d0801f00241808003003a003c06d80150932250c75388630aa2123400c85271ba212740098016802b003c00d80090572000a008c49312a5003e00784070901003e00e83010b7635ec05e85270a6a14e4184800f002a3a5400f80110cda095c30f811b01c2) (q (ReplayFast.packedGroup 2 0x4d419185268023002479880110031004e004801319c60cc42938019026a049c65c401386320c4c49a401186560132006c00b000a000c0f680088017002c24c80448017002c24c801b0021002e002800f0012000c06d849911f60af400d84b3001a260c09a8047001632ac192832100950016002801b0932) (ReplayFast.packedGroup 0 0xb000e003400280090016000c1f48191095e003c00080130022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18429 : (runProg 6 (evenMask 217) (s18429,get4 s18429 0) p18429).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h14 h46 h64 h78 h79 h91 h96 h102 h126 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u126 (R u121 (R u117 Z3136 117) 121) 126)
  have u62 := (R u126 Z3158 126)
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have good : Claims4 f s18429 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4976 u79 79) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1053 117),Z5763,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u121 Z2123 121),Z7062,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3351⟩,⟨⟨Z281,Z5149,Z281,Z281⟩,⟨Z1290,Z6018,Z1290,Z1290⟩,⟨(R (R Z2344 u110 110) u125 125),Z7263,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3780⟩,⟨⟨(R u4 Z555 4),(R Z5352 u102 102),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u126 (R u96 Z1539 96) 126),Z6720,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨Z2659,Z7512,Z2659,Z2659⟩,Z4198⟩,⟨⟨Z721,(R Z5552 u112 112),Z721,Z721⟩,⟨(R u68 Z1851 68),Z6845,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R Z2881 u64 64),(R Z4564 u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5015 u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1099,(R Z5793 u124 124),Z1099,Z1099⟩,⟨(R Z2185 u110 110),Z7090,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3491⟩,⟨⟨(R u4 Z346 4),(R Z5183 u120 120),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1337,Z6222,Z1337,Z1337⟩,⟨Z2403,Z7333,Z2403,Z2403⟩,Z3837⟩,⟨⟨(R u68 Z592 68),(R Z5379 u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1633 96),Z6745,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R Z2716 u124 124),Z7582,(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z4274⟩,⟨⟨(R u65 Z849 65),(R (R Z5665 u102 102) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1914 117),Z6895,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2937 121),(R (R Z4660 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z5041 u79 79) u112 112) u127 127),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1137,(R Z5825 u124 124),Z1137,Z1137⟩,⟨Z2223,Z7134,Z2223,Z2223⟩,Z3589⟩,⟨⟨Z387,(R Z5228 u112 112),Z387,Z387⟩,⟨Z1404,Z6302,Z1404,Z1404⟩,⟨(R (R (R Z2450 u79 79) u112 112) u127 127),Z7399,(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R (R Z2450 u79 79) u112 112) u127 127)⟩,Z3885⟩,⟨⟨(R u46 (R u14 Z656 14) 46),(R (R Z5448 u91 91) u102 102),(R u46 (R u14 Z656 14) 46),(R u46 (R u14 Z656 14) 46)⟩,⟨(R u65 Z1692 65),Z6781,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2745 117),Z7691,(R u117 Z2745 117),(R u117 Z2745 117)⟩,(R (R Z4354 u91 91) u120 120)⟩,⟨⟨Z938,(R (R Z5688 u102 102) u112 112),Z938,Z938⟩,⟨Z2013,Z6927,Z2013,Z2013⟩,Z2999,(R (R Z4712 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5088 u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1207 u32 32),(R (R Z5861 u124 124) u127 127),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2245,Z7193,Z2245,Z2245⟩,Z3691⟩,⟨⟨Z476,(R Z5285 u112 112),Z476,Z476⟩,⟨(R Z1495 u125 125),Z6534,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7456,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z4126⟩,⟨⟨(R u46 (R u14 Z672 14) 46),(R (R (R Z5493 u91 91) u112 112) u127 127),(R u46 (R u14 Z672 14) 46),(R u46 (R u14 Z672 14) 46)⟩,⟨Z1803,Z6808,Z1803,Z1803⟩,⟨(R u53 Z2807 53),Z7779,(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R Z4483 u102 102)⟩,⟨⟨(R u4 Z989 4),(R Z5722 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2047,Z6999,Z2047,Z2047⟩,Z3076,(R (R Z4930 u79 79) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4994 u79 79) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1064 117),(R Z5768 u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2136,Z7071,Z2136,Z2136⟩,Z3357⟩,⟨⟨Z302,(R Z5154 u124 124),Z302,Z302⟩,⟨Z1302,Z6042,Z1302,Z1302⟩,⟨(R u46 Z2349 46),Z7290,(R u46 Z2349 46),(R u46 Z2349 46)⟩,Z3801⟩,⟨⟨(R u4 Z563 4),(R Z5357 u102 102),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1564,Z6726,Z1564,Z1564⟩,⟨Z2663,Z7522,Z2663,Z2663⟩,(R Z4228 u112 112)⟩,⟨⟨Z725,(R Z5567 u112 112),Z725,Z725⟩,⟨(R u68 Z1859 68),Z6854,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u57 Z2920 57),(R Z4576 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5021 u79 79),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1114,(R (R Z5799 u112 112) u124 124),Z1114,Z1114⟩,⟨Z2189,Z7107,Z2189,Z2189⟩,Z3503⟩,⟨⟨(R u4 Z353 4),Z5194,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1343,Z6246,Z1343,Z1343⟩,⟨Z2408,Z7344,Z2408,Z2408⟩,Z3859⟩,⟨⟨(R u14 Z609 14),(R Z5393 u120 120),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z6754,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u53 Z2726 53),Z7630,(R u53 Z2726 53),(R u53 Z2726 53)⟩,(R Z4297 u120 120)⟩,⟨⟨Z882,(R (R Z5669 u102 102) u124 124),Z882,Z882⟩,⟨(R u46 Z1939 46),Z6904,(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R u121 Z2944 121),(R (R Z4664 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z5053 u79 79) u120 120) u127 127),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1155,(R (R Z5836 u124 124) u127 127),Z1155,Z1155⟩,⟨Z2228,Z7158,Z2228,Z2228⟩,Z3596⟩,⟨⟨(R u65 Z415 65),(R Z5248 u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1444 u91 91) u124 124),Z6318,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u46 Z2456 46),Z7423,(R u46 Z2456 46),(R u46 Z2456 46)⟩,(R (R Z4076 u79 79) u102 102)⟩,⟨⟨(R u14 Z660 14),(R Z5465 u91 91),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1734,Z6786,Z1734,Z1734⟩,⟨(R (R u117 Z2752 117) u125 125),Z7710,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z4380⟩,⟨⟨(R Z964 u91 91),(R Z5693 u102 102),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2021,Z6935,Z2021,Z2021⟩,(R u57 Z3003 57),(R Z4907 u79 79)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5101 u91 91) u127 127),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 Z1222 96),Z5958,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2268,Z7200,Z2268,Z2268⟩,Z3730⟩,⟨⟨(R Z492 u78 78),(R Z5292 u112 112),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1500,Z6594,Z1500,Z1500⟩,⟨Z2582,Z7471,Z2582,Z2582⟩,Z4159⟩,⟨⟨Z709,(R Z5521 u102 102),Z709,Z709⟩,⟨Z1815,Z6820,Z1815,Z1815⟩,⟨(R u53 Z2817 53),Z7803,(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R (R Z4502 u102 102) u124 124)⟩,⟨⟨(R u68 Z1004 68),(R Z5731 u127 127),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R (R Z2080 u102 102) u112 112) u120 120),Z7007,(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120)⟩,(R u128 (R u126 Z3195 126) 128),(R Z4944 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5001 u79 79) u102 102) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1070,(R (R Z5773 u112 112) u127 127),Z1070,Z1070⟩,⟨(R u46 Z2149 46),Z7076,(R u46 Z2149 46),(R u46 Z2149 46)⟩,Z3413⟩,⟨⟨(R Z329 u79 79),(R Z5169 u124 124),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1312,Z6110,Z1312,Z1312⟩,⟨(R u46 (R u14 Z2355 14) 46),Z7298,(R u46 (R u14 Z2355 14) 46),(R u46 (R u14 Z2355 14) 46)⟩,Z3823⟩,⟨⟨(R u68 Z577 68),Z5363,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1568,Z6734,Z1568,Z1568⟩,⟨Z2668,Z7529,Z2668,Z2668⟩,(R Z4240 u120 120)⟩,⟨⟨(R u14 Z762 14),(R (R Z5583 u120 120) u127 127),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨(R u68 Z1864 68),Z6875,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u57 Z2927 57),Z4600⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5029 u79 79) u112 112),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1124,(R (R Z5815 u124 124) u127 127),Z1124,Z1124⟩,⟨Z2207,Z7113,Z2207,Z2207⟩,Z3531⟩,⟨⟨(R u68 Z367 68),(R (R Z5210 u91 91) u102 102),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1358,Z6262,Z1358,Z1358⟩,⟨Z2413,Z7359,Z2413,Z2413⟩,Z3866⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z5400 u112 112) u124 124),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u128 (R u96 Z1648 96) 128),Z6764,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u53 Z2735 53),Z7643,(R u53 Z2735 53),(R u53 Z2735 53)⟩,(R Z4310 u127 127)⟩,⟨⟨Z913,(R (R Z5676 u102 102) u120 120),Z913,Z913⟩,⟨Z1984,Z6912,Z1984,Z1984⟩,(R u57 Z2950 57),(R Z4678 u120 120)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5066 u112 112),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1176,(R (R Z5842 u112 112) u127 127),Z1176,Z1176⟩,⟨Z2236,Z7176,Z2236,Z2236⟩,Z3620⟩,⟨⟨(R u65 Z424 65),(R Z5252 u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1470,Z6338,Z1470,Z1470⟩,⟨(R u46 Z2467 46),Z7429,(R u46 Z2467 46),(R u46 Z2467 46)⟩,(R Z4092 u79 79)⟩,⟨⟨(R u14 Z664 14),(R (R Z5478 u91 91) u124 124),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1762,Z6791,Z1762,Z1762⟩,⟨(R u53 Z2757 53),Z7735,(R u53 Z2757 53),(R u53 Z2757 53)⟩,(R Z4406 u120 120)⟩,⟨⟨(R Z969 u91 91),(R (R Z5698 u102 102) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2027,Z6941,Z2027,Z2027⟩,(R u57 Z3014 57),(R (R Z4917 u79 79) u120 120)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z5129 u102 102),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u57 Z1242 57),Z5974,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2291 u112 112) u124 124),Z7242,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,Z3737⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z5303 u120 120),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u14 Z1517 14),Z6666,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2610,Z7480,Z2610,Z2610⟩,(R Z4174 u120 120)⟩,⟨⟨Z713,(R (R Z5525 u102 102) u112 112),Z713,Z713⟩,⟨(R u4 Z1828 4),Z6827,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2822 53),Z7820,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z4520⟩,⟨⟨(R u68 Z1012 68),(R (R Z5737 u112 112) u127 127),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u57 Z2086 57),Z7038,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z3232 u64 64),(R (R (R Z4954 u79 79) u91 91) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5011 u79 79) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1088,(R (R Z5785 u120 120) u127 127),Z1088,Z1088⟩,⟨Z2178,Z7083,Z2178,Z2178⟩,Z3465⟩,⟨⟨(R u4 Z339 4),(R (R Z5175 u112 112) u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1328,Z6170,Z1328,Z1328⟩,⟨(R u46 (R u14 Z2363 14) 46),Z7305,(R u46 (R u14 Z2363 14) 46),(R u46 (R u14 Z2363 14) 46)⟩,Z3829⟩,⟨⟨(R u68 Z586 68),Z5374,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1572,Z6739,Z1572,Z1572⟩,⟨Z2691,Z7554,Z2691,Z2691⟩,(R Z4252 u127 127)⟩,⟨⟨(R u1 Z823 1),(R (R Z5660 u102 102) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u53 Z1885 53),Z6889,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u121 Z2932 121),(R Z4624 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5035 u79 79) u127 127),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1128,(R (R Z5820 u112 112) u124 124),Z1128,Z1128⟩,⟨Z2216,Z7122,Z2216,Z2216⟩,Z3566⟩,⟨⟨(R u68 Z377 68),(R (R Z5218 u91 91) u120 120),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1394,Z6282,Z1394,Z1394⟩,⟨Z2417,Z7367,Z2417,Z2417⟩,Z3881⟩,⟨⟨(R Z650 u78 78),(R (R Z5430 u91 91) u127 127),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u96 Z1653 96),Z6770,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u117 Z2740 117),Z7650,(R u117 Z2740 117),(R u117 Z2740 117)⟩,(R Z4332 u91 91)⟩,⟨⟨Z917,(R (R Z5683 u102 102) u120 120),Z917,Z917⟩,⟨Z2008,Z6920,Z2008,Z2008⟩,(R u126 (R u121 Z2978 121) 126),(R Z4690 u127 127)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5080,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1182,(R (R (R Z5849 u112 112) u120 120) u127 127),Z1182,Z1182⟩,⟨Z2240,Z7185,Z2240,Z2240⟩,Z3651⟩,⟨⟨(R u65 Z431 65),(R Z5261 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1476,Z6442,Z1476,Z1476⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7448,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,(R Z4104 u79 79)⟩,⟨⟨(R u46 (R u14 Z668 14) 46),(R (R Z5487 u91 91) u127 127),(R u46 (R u14 Z668 14) 46),(R u46 (R u14 Z668 14) 46)⟩,⟨Z1787,Z6800,Z1787,Z1787⟩,⟨(R u126 (R u117 Z2784 117) 126),Z7754,(R u126 (R u117 Z2784 117) 126),(R u126 (R u117 Z2784 117) 126)⟩,(R Z4472 u102 102)⟩,⟨⟨(R u4 Z978 4),(R (R (R Z5706 u102 102) u124 124) u127 127),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2033,Z6968,Z2033,Z2033⟩,Z3072,(R (R Z4922 u79 79) u91 91)⟩⟩,⟨⟨⟨(R Z275 u78 78),(R (R Z5134 u102 102) u120 120),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u121 Z1279 121),Z5998,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2321,Z7255,Z2321,Z2321⟩,Z3763⟩,⟨⟨Z546,(R (R Z5326 u91 91) u127 127),Z546,Z546⟩,⟨(R u126 (R u96 Z1530 96) 126),Z6716,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2635,Z7502,Z2635,Z2635⟩,Z4189⟩,⟨⟨Z717,(R Z5535 u112 112),Z717,Z717⟩,⟨(R u4 Z1836 4),Z6839,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R (R Z2857 u120 120) u127 127),(R Z4540 u120 120)⟩,⟨⟨(R u53 Z1027 53),(R Z5754 u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u121 Z2112 121),Z7053,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3237,(R (R (R Z4965 u79 79) u91 91) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4991 u79 79) u102 102),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1056 117),(R Z5764 u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 Z2125 121),Z7065,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3352⟩,⟨⟨Z289,(R Z5150 u112 112),Z289,Z289⟩,⟨Z1291,Z6022,Z1291,Z1291⟩,⟨(R (R Z2345 u110 110) u125 125),Z7266,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3787⟩,⟨⟨(R u4 Z557 4),(R Z5353 u102 102),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u126 (R u96 Z1541 96) 126),Z6721,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2660,Z7513,Z2660,Z2660⟩,(R Z4206 u102 102)⟩,⟨⟨Z722,(R Z5559 u112 112),Z722,Z722⟩,⟨(R u68 Z1853 68),Z6846,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R Z2883 u64 64),Z4566⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5017 u79 79) u120 120),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1101,(R Z5795 u127 127),Z1101,Z1101⟩,⟨Z2186,Z7093,Z2186,Z2186⟩,Z3496⟩,⟨⟨(R u4 Z347 4),(R (R Z5189 u120 120) u127 127),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1338,Z6226,Z1338,Z1338⟩,⟨Z2404,Z7334,Z2404,Z2404⟩,Z3841⟩,⟨⟨Z599,(R Z5387 u124 124),Z599,Z599⟩,⟨(R u128 (R u96 Z1636 96) 128),Z6746,(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R (R Z2717 u120 120) u124 124),Z7586,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z4276⟩,⟨⟨(R u65 Z851 65),(R Z5666 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1917 117),Z6896,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u121 Z2938 121),(R (R Z4661 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5042 u79 79),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1146,(R Z5827 u127 127),Z1146,Z1146⟩,⟨Z2224,Z7135,Z2224,Z2224⟩,Z3591⟩,⟨⟨(R u1 Z389 1),(R Z5231 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1410,Z6306,Z1410,Z1410⟩,⟨(R (R (R Z2451 u79 79) u112 112) u127 127),Z7408,(R (R (R Z2451 u79 79) u112 112) u127 127),(R (R (R Z2451 u79 79) u112 112) u127 127)⟩,Z3886⟩,⟨⟨(R u14 Z657 14),(R (R (R Z5450 u91 91) u102 102) u120 120),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1706,Z6782,Z1706,Z1706⟩,⟨(R u117 Z2747 117),Z7695,(R u117 Z2747 117),(R u117 Z2747 117)⟩,(R (R Z4358 u91 91) u124 124)⟩,⟨⟨Z943,(R (R (R Z5689 u102 102) u112 112) u120 120),Z943,Z943⟩,⟨Z2014,Z6929,Z2014,Z2014⟩,(R u57 Z3000 57),(R (R Z4718 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5090 u91 91) u102 102),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1208 u32 32),(R (R Z5865 u120 120) u127 127),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2248,Z7196,Z2248,Z2248⟩,Z3719⟩,⟨⟨(R Z487 u78 78),(R Z5288 u120 120),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1496 u125 125),Z6538,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2560,Z7458,Z2560,Z2560⟩,(R Z4130 u91 91)⟩,⟨⟨Z706,(R (R Z5498 u91 91) u127 127),Z706,Z706⟩,⟨Z1805,Z6809,Z1805,Z1805⟩,⟨(R u53 Z2808 53),Z7780,(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R Z4484 u102 102)⟩,⟨⟨(R u4 Z990 4),(R Z5724 u127 127),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2052,Z7003,Z2052,Z2052⟩,(R u57 (R u53 Z3116 53) 57),(R (R Z4933 u79 79) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4995 u79 79) u102 102) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1065 117),(R Z5769 u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2138,Z7072,Z2138,Z2138⟩,Z3359⟩,⟨⟨Z303,(R Z5156 u127 127),Z303,Z303⟩,⟨Z1305,Z6077,Z1305,Z1305⟩,⟨(R u46 Z2350 46),Z7295,(R u46 Z2350 46),(R u46 Z2350 46)⟩,Z3803⟩,⟨⟨(R u4 Z564 4),(R (R Z5359 u102 102) u120 120),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1565,Z6728,Z1565,Z1565⟩,⟨Z2665,Z7525,Z2665,Z2665⟩,Z4230⟩,⟨⟨Z728,(R (R Z5568 u112 112) u120 120),Z728,Z728⟩,⟨(R u68 Z1860 68),Z6860,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u57 Z2921 57),(R Z4578 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5022 u79 79) u112 112),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1116,(R (R Z5801 u112 112) u127 127),Z1116,Z1116⟩,⟨Z2194,Z7108,Z2194,Z2194⟩,Z3506⟩,⟨⟨(R u68 Z361 68),(R Z5201 u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1346,Z6250,Z1346,Z1346⟩,⟨Z2409,Z7350,Z2409,Z2409⟩,Z3860⟩,⟨⟨Z615,(R Z5396 u127 127),Z615,Z615⟩,⟨(R u128 (R u96 Z1642 96) 128),Z6755,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u53 Z2728 53),Z7633,(R u53 Z2728 53),(R u53 Z2728 53)⟩,(R Z4298 u120 120)⟩,⟨⟨Z885,(R (R Z5671 u102 102) u127 127),Z885,Z885⟩,⟨(R u46 Z1941 46),Z6905,(R u46 Z1941 46),(R u46 Z1941 46)⟩,(R (R u121 Z2945 121) u125 125),(R (R Z4670 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z5055 u79 79) u124 124) u127 127),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1161,(R Z5838 u112 112),Z1161,Z1161⟩,⟨Z2232,Z7160,Z2232,Z2232⟩,Z3601⟩,⟨⟨(R u65 Z418 65),(R Z5249 u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1447,Z6322,Z1447,Z1447⟩,⟨(R u46 Z2458 46),Z7424,(R u46 Z2458 46),(R u46 Z2458 46)⟩,(R Z4080 u79 79)⟩,⟨⟨(R u46 (R u14 Z661 14) 46),(R (R Z5466 u91 91) u112 112),(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,⟨Z1738,Z6787,Z1738,Z1738⟩,⟨Z2753,Z7720,Z2753,Z2753⟩,Z4382⟩,⟨⟨Z966,(R (R Z5694 u102 102) u120 120),Z966,Z966⟩,⟨Z2023,Z6937,Z2023,Z2023⟩,(R u57 Z3010 57),(R (R Z4909 u79 79) u102 102)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z5111 u120 120),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1231 u120 120),Z5962,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2270,Z7220,Z2270,Z2270⟩,Z3732⟩,⟨⟨Z512,(R (R Z5294 u112 112) u120 120),Z512,Z512⟩,⟨Z1505,Z6634,Z1505,Z1505⟩,⟨Z2585,Z7474,Z2585,Z2585⟩,(R Z4164 u112 112)⟩,⟨⟨Z710,(R Z5522 u102 102),Z710,Z710⟩,⟨Z1818,Z6823,Z1818,Z1818⟩,⟨(R u53 Z2819 53),Z7805,(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R (R Z4510 u102 102) u127 127)⟩,⟨⟨(R u68 Z1006 68),(R Z5732 u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R Z2081 u112 112) u120 120),Z7010,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,(R u128 (R u126 Z3197 126) 128),(R (R Z4945 u79 79) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5004 u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1076,(R Z5775 u120 120),Z1076,Z1076⟩,⟨Z2166,Z7077,Z2166,Z2166⟩,Z3425⟩,⟨⟨Z330,(R Z5171 u127 127),Z330,Z330⟩,⟨Z1317,Z6138,Z1317,Z1317⟩,⟨(R u46 (R u14 Z2357 14) 46),Z7301,(R u46 (R u14 Z2357 14) 46),(R u46 (R u14 Z2357 14) 46)⟩,Z3826⟩,⟨⟨(R u68 Z580 68),(R Z5366 u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1569,Z6736,Z1569,Z1569⟩,⟨Z2671,Z7533,Z2671,Z2671⟩,(R Z4241 u124 124)⟩,⟨⟨(R Z783 u32 32),(R Z5653 u102 102),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1871,Z6881,Z1871,Z1871⟩,(R u57 Z2928 57),Z4604⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5030 u79 79),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1125,(R Z5817 u112 112),Z1125,Z1125⟩,⟨Z2212,Z7115,Z2212,Z2212⟩,Z3536⟩,⟨⟨(R u68 Z371 68),(R Z5212 u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1363,Z6266,Z1363,Z1363⟩,⟨Z2414,Z7360,Z2414,Z2414⟩,Z3868⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z5402 u112 112) u127 127),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z6767,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u53 Z2736 53),Z7646,(R u53 Z2736 53),(R u53 Z2736 53)⟩,(R (R Z4324 u91 91) u102 102)⟩,⟨⟨Z914,(R (R Z5677 u102 102) u124 124),Z914,Z914⟩,⟨Z1998,Z6914,Z1998,Z1998⟩,(R u57 Z2954 57),(R Z4680 u120 120)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5072 u127 127),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1177,(R (R Z5843 u112 112) u120 120),Z1177,Z1177⟩,⟨Z2237,Z7179,Z2237,Z2237⟩,Z3641⟩,⟨⟨(R u65 Z427 65),(R (R Z5254 u102 102) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1471,Z6342,Z1471,Z1471⟩,⟨(R u46 Z2469 46),Z7431,(R u46 Z2469 46),(R u46 Z2469 46)⟩,(R (R Z4093 u79 79) u112 112)⟩,⟨⟨(R u46 (R u14 Z665 14) 46),(R (R Z5481 u91 91) u112 112),(R u46 (R u14 Z665 14) 46),(R u46 (R u14 Z665 14) 46)⟩,⟨(R Z1763 u102 102),Z6794,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u53 Z2759 53),Z7736,(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R Z4408 u120 120)⟩,⟨⟨Z970,(R (R Z5699 u102 102) u124 124),Z970,Z970⟩,⟨Z2028,Z6943,Z2028,Z2028⟩,(R u57 Z3015 57),(R (R Z4918 u79 79) u124 124)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z5130 u102 102),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u57 Z1248 57),Z5986,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2293 u112 112) u124 124),Z7248,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3741⟩,⟨⟨(R Z543 u91 91),(R (R Z5309 u120 120) u127 127),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R Z1522 u32 32) u62 62),Z6678,(R (R Z1522 u32 32) u62 62),(R (R Z1522 u32 32) u62 62)⟩,⟨Z2611,Z7481,Z2611,Z2611⟩,(R Z4175 u120 120)⟩,⟨⟨Z714,(R (R Z5528 u102 102) u120 120),Z714,Z714⟩,⟨(R u4 Z1831 4),Z6829,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2844 117),Z7834,(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z4524⟩,⟨⟨(R u68 Z1013 68),(R (R Z5749 u120 120) u127 127),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u57 Z2089 57),Z7042,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3233 u64 64),(R (R Z4958 u79 79) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5012 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1090,(R (R Z5787 u124 124) u127 127),Z1090,Z1090⟩,⟨Z2182,Z7085,Z2182,Z2182⟩,Z3467⟩,⟨⟨(R u4 Z340 4),(R (R Z5177 u112 112) u127 127),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1331,Z6174,Z1331,Z1331⟩,⟨(R u46 (R u14 Z2366 14) 46),Z7310,(R u46 (R u14 Z2366 14) 46),(R u46 (R u14 Z2366 14) 46)⟩,Z3830⟩,⟨⟨(R u68 Z587 68),(R Z5375 u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1573,Z6741,Z1573,Z1573⟩,⟨Z2696,Z7564,Z2696,Z2696⟩,Z4258⟩,⟨⟨(R u65 Z840 65),(R (R Z5662 u102 102) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1909 117),Z6890,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u121 Z2933 121),(R Z4648 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5036 u79 79) u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1129,(R (R Z5822 u112 112) u127 127),Z1129,Z1129⟩,⟨Z2220,Z7126,Z2220,Z2220⟩,Z3568⟩,⟨⟨(R u68 Z378 68),(R (R Z5219 u91 91) u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1397,Z6286,Z1397,Z1397⟩,⟨Z2420,Z7368,Z2420,Z2420⟩,Z3882⟩,⟨⟨(R u14 Z653 14),(R (R Z5444 u91 91) u102 102),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u1 Z1663 1),Z6773,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2741 117),Z7658,(R u117 Z2741 117),(R u117 Z2741 117)⟩,(R (R Z4342 u91 91) u112 112)⟩,⟨⟨Z922,(R (R Z5684 u102 102) u124 124),Z922,Z922⟩,⟨Z2010,Z6921,Z2010,Z2010⟩,(R u126 (R u121 Z2979 121) 126),(R Z4692 u127 127)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5081 u112 112),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1186,(R (R (R Z5851 u112 112) u124 124) u127 127),Z1186,Z1186⟩,⟨Z2241,Z7188,Z2241,Z2241⟩,Z3682⟩,⟨⟨Z440,Z5269,Z440,Z440⟩,⟨Z1479,Z6486,Z1479,Z1479⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7450,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,(R (R Z4108 u79 79) u120 120)⟩,⟨⟨(R u14 Z669 14),(R (R Z5488 u91 91) u112 112),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1788,Z6801,Z1788,Z1788⟩,⟨(R u117 Z2786 117),Z7760,(R u117 Z2786 117),(R u117 Z2786 117)⟩,(R Z4474 u102 102)⟩,⟨⟨(R u4 Z980 4),(R Z5710 u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2038,Z6973,Z2038,Z2038⟩,(R Z3073 u64 64),(R (R Z4925 u79 79) u102 102)⟩⟩,⟨⟨⟨(R (R Z276 u78 78) u102 102),(R (R Z5135 u102 102) u124 124),(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨(R u121 Z1280 121),Z6002,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2334,Z7259,Z2334,Z2334⟩,Z3775⟩,⟨⟨(R u4 Z548 4),(R Z5333 u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1531,Z6717,Z1531,Z1531⟩,⟨Z2645,Z7507,Z2645,Z2645⟩,Z4190⟩,⟨⟨Z718,(R Z5538 u120 120),Z718,Z718⟩,⟨(R u4 Z1837 4),Z6840,(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2869,(R Z4544 u124 124)⟩,⟨⟨(R u53 Z1032 53),(R Z5757 u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u121 Z2115 121),Z7056,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3325,(R (R Z4967 u79 79) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4992 u79 79) u102 102),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1058 117),(R Z5765 u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u121 Z2126 121),Z7066,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3353⟩,⟨⟨Z295,Z5151,Z295,Z295⟩,⟨Z1299,Z6034,Z1299,Z1299⟩,⟨(R (R Z2346 u110 110) u125 125),Z7275,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3789⟩,⟨⟨(R u4 Z560 4),(R Z5354 u102 102),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u126 Z1544 126),Z6722,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2661,Z7514,Z2661,Z2661⟩,Z4214⟩,⟨⟨Z723,(R Z5563 u124 124),Z723,Z723⟩,⟨(R u68 Z1854 68),Z6850,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R Z2885 u64 64),(R Z4573 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5018 u79 79) u124 124),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1105,(R Z5796 u112 112),Z1105,Z1105⟩,⟨(R Z2187 u110 110),Z7095,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3498⟩,⟨⟨(R u4 Z351 4),(R (R Z5191 u124 124) u127 127),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1339,Z6234,Z1339,Z1339⟩,⟨Z2405,Z7337,Z2405,Z2405⟩,Z3854⟩,⟨⟨(R u14 Z602 14),(R Z5390 u112 112),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u96 Z1638 96),Z6749,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R Z2718 u120 120) u124 124),Z7591,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,(R Z4288 u112 112)⟩,⟨⟨(R u65 Z854 65),(R Z5667 u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1925,Z6901,Z1925,Z1925⟩,(R u121 Z2942 121),(R (R Z4662 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5044 u79 79) u124 124),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1151,(R Z5829 u124 124),Z1151,Z1151⟩,⟨Z2225,Z7142,Z2225,Z2225⟩,Z3593⟩,⟨⟨(R u1 Z392 1),(R Z5234 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1415 u32 32),Z6310,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R (R Z2452 u79 79) u112 112) u127 127),Z7411,(R (R (R Z2452 u79 79) u112 112) u127 127),(R (R (R Z2452 u79 79) u112 112) u127 127)⟩,(R Z4060 u79 79)⟩,⟨⟨(R u14 Z658 14),(R (R (R Z5451 u91 91) u102 102) u124 124),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1712,Z6783,Z1712,Z1712⟩,⟨(R u117 Z2748 117),Z7699,(R u117 Z2748 117),(R u117 Z2748 117)⟩,(R (R Z4366 u91 91) u127 127)⟩,⟨⟨Z950,(R (R (R Z5690 u102 102) u112 112) u124 124),Z950,Z950⟩,⟨Z2018,Z6932,Z2018,Z2018⟩,(R u57 Z3001 57),(R (R Z4726 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z5092 u91 91),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 Z1210 96),(R (R Z5867 u124 124) u127 127),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2254,Z7197,Z2254,Z2254⟩,Z3727⟩,⟨⟨(R Z488 u78 78),(R Z5289 u124 124),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1497 u125 125),Z6562,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2576,Z7459,Z2576,Z2576⟩,Z4134⟩,⟨⟨Z707,(R (R Z5500 u91 91) u124 124),Z707,Z707⟩,⟨Z1808,Z6818,Z1808,Z1808⟩,⟨(R u53 Z2809 53),Z7784,(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R (R Z4488 u102 102) u112 112)⟩,⟨⟨(R u68 Z999 68),(R Z5725 u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2056,Z7004,Z2056,Z2056⟩,(R u57 (R u53 Z3122 53) 57),(R (R Z4934 u79 79) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4998 u79 79) u102 102) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1067 117),(R (R Z5770 u112 112) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2140,Z7073,Z2140,Z2140⟩,Z3385⟩,⟨⟨Z304,(R Z5162 u124 124),Z304,Z304⟩,⟨Z1310,Z6078,Z1310,Z1310⟩,⟨(R u46 (R u14 Z2352 14) 46),Z7296,(R u46 (R u14 Z2352 14) 46),(R u46 (R u14 Z2352 14) 46)⟩,Z3805⟩,⟨⟨(R u4 Z566 4),(R (R Z5360 u102 102) u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1566,Z6732,Z1566,Z1566⟩,⟨Z2666,Z7526,Z2666,Z2666⟩,(R Z4237 u120 120)⟩,⟨⟨Z729,(R (R Z5569 u112 112) u124 124),Z729,Z729⟩,⟨(R u68 Z1862 68),Z6871,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u57 Z2922 57),(R Z4586 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5025 u79 79) u120 120),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1119,(R (R Z5811 u120 120) u124 124),Z1119,Z1119⟩,⟨Z2196,Z7109,Z2196,Z2196⟩,Z3527⟩,⟨⟨(R u68 Z365 68),(R Z5207 u127 127),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1347,Z6253,Z1347,Z1347⟩,⟨Z2410,Z7353,Z2410,Z2410⟩,Z3861⟩,⟨⟨Z644,(R Z5397 u112 112),Z644,Z644⟩,⟨(R u128 (R u96 Z1645 96) 128),Z6758,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u53 Z2729 53),Z7635,(R u53 Z2729 53),(R u53 Z2729 53)⟩,(R Z4302 u124 124)⟩,⟨⟨Z908,(R (R Z5673 u102 102) u112 112),Z908,Z908⟩,⟨(R u46 Z1942 46),Z6908,(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R u57 Z2948 57),(R (R Z4672 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5058 u91 91),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1163,(R (R Z5839 u112 112) u120 120),Z1163,Z1163⟩,⟨Z2233,Z7170,Z2233,Z2233⟩,Z3603⟩,⟨⟨(R u65 Z421 65),(R Z5250 u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1450,Z6326,Z1450,Z1450⟩,⟨Z2461,Z7425,Z2461,Z2461⟩,(R Z4084 u79 79)⟩,⟨⟨(R u46 (R u14 Z662 14) 46),(R (R Z5472 u91 91) u127 127),(R u46 (R u14 Z662 14) 46),(R u46 (R u14 Z662 14) 46)⟩,⟨(R Z1760 u102 102),Z6788,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u53 Z2754 53),Z7730,(R u53 Z2754 53),(R u53 Z2754 53)⟩,(R Z4396 u112 112)⟩,⟨⟨(R Z967 u91 91),(R (R Z5695 u102 102) u124 124),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2025,Z6938,Z2025,Z2025⟩,(R u57 Z3011 57),(R Z4913 u79 79)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z5114 u127 127),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1235,Z5966,Z1235,Z1235⟩,⟨Z2272,Z7221,Z2272,Z2272⟩,Z3733⟩,⟨⟨Z514,(R (R Z5295 u112 112) u124 124),Z514,Z514⟩,⟨(R u14 Z1506 14),Z6642,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2607,Z7476,Z2607,Z2607⟩,Z4166⟩,⟨⟨Z711,(R Z5523 u102 102),Z711,Z711⟩,⟨(R u4 Z1822 4),Z6824,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2820 53),Z7806,(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R (R Z4512 u102 102) u127 127)⟩,⟨⟨(R u68 Z1008 68),(R (R Z5734 u112 112) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R (R Z2082 u102 102) u112 112) u120 120),Z7016,(R (R (R Z2082 u102 102) u112 112) u120 120),(R (R (R Z2082 u102 102) u112 112) u120 120)⟩,(R u128 (R u126 Z3199 126) 128),(R (R Z4948 u79 79) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5005 u79 79) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1081,(R Z5778 u127 127),Z1081,Z1081⟩,⟨Z2171,Z7079,Z2171,Z2171⟩,Z3427⟩,⟨⟨(R Z333 u79 79),(R Z5172 u112 112),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1320,Z6150,Z1320,Z1320⟩,⟨(R u46 Z2359 46),Z7302,(R u46 Z2359 46),(R u46 Z2359 46)⟩,Z3827⟩,⟨⟨(R u68 Z581 68),(R Z5369 u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1570,Z6737,Z1570,Z1570⟩,⟨Z2677,Z7537,Z2677,Z2677⟩,(R Z4242 u124 124)⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R Z5657 u102 102),(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨(R u53 Z1874 53),Z6887,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u57 Z2929 57),(R Z4608 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5032 u79 79) u120 120),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1126,(R Z5818 u112 112),Z1126,Z1126⟩,⟨Z2214,Z7118,Z2214,Z2214⟩,Z3540⟩,⟨⟨(R u68 Z372 68),(R Z5214 u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1364,Z6270,Z1364,Z1364⟩,⟨Z2415,Z7364,Z2415,Z2415⟩,Z3875⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z5419 u91 91) u102 102),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z6768,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u117 Z2737 117),Z7647,(R u117 Z2737 117),(R u117 Z2737 117)⟩,(R Z4328 u91 91)⟩,⟨⟨Z915,(R (R Z5679 u102 102) u127 127),Z915,Z915⟩,⟨Z2001,Z6917,Z2001,Z2001⟩,(R u57 Z2955 57),(R Z4682 u124 124)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5076 u102 102),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1179,(R (R Z5844 u112 112) u124 124),Z1179,Z1179⟩,⟨Z2238,Z7182,Z2238,Z2238⟩,Z3642⟩,⟨⟨(R u65 Z428 65),(R (R Z5255 u102 102) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1472,Z6362,Z1472,Z1472⟩,⟨(R Z2479 u64 64),Z7441,(R Z2479 u64 64),(R Z2479 u64 64)⟩,(R (R Z4096 u79 79) u112 112)⟩,⟨⟨(R u14 Z666 14),(R Z5482 u91 91),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R Z1764 u102 102),Z6795,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u53 Z2760 53),Z7738,(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R Z4410 u124 124)⟩,⟨⟨(R u4 Z973 4),(R (R (R Z5702 u102 102) u120 120) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2029,Z6961,Z2029,Z2029⟩,(R u121 Z3039 121),(R (R Z4920 u79 79) u127 127)⟩⟩,⟨⟨⟨Z228,(R (R Z5131 u102 102) u112 112),Z228,Z228⟩,⟨(R u121 Z1268 121),Z5989,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2294 u112 112) u124 124),Z7251,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3756⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z5319 u91 91),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u96 Z1527 96),Z6682,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2613,Z7486,Z2613,Z2613⟩,(R Z4178 u124 124)⟩,⟨⟨Z715,(R (R Z5529 u102 102) u124 124),Z715,Z715⟩,⟨(R u4 Z1833 4),Z6831,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2845 117),Z7835,(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R Z4528 u112 112)⟩,⟨⟨(R u68 Z1015 68),(R (R Z5751 u124 124) u127 127),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u57 Z2095 57),Z7044,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3234 u64 64),(R (R (R Z4959 u79 79) u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5013 u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1093,(R Z5789 u112 112),Z1093,Z1093⟩,⟨(R Z2183 u110 110),Z7086,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3471⟩,⟨⟨(R u4 Z341 4),(R Z5179 u120 120),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1335,Z6206,Z1335,Z1335⟩,⟨Z2401,Z7323,Z2401,Z2401⟩,Z3833⟩,⟨⟨(R u68 Z589 68),Z5376,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1581 96),Z6742,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2713 u120 120) u124 124),Z7567,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,(R Z4268 u102 102)⟩,⟨⟨(R u65 Z843 65),(R Z5663 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1911 117),Z6891,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u121 Z2934 121),(R Z4652 u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z5038 u79 79) u112 112) u120 120),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1134,Z5823,Z1134,Z1134⟩,⟨Z2221,Z7128,Z2221,Z2221⟩,Z3575⟩,⟨⟨(R u68 Z379 68),(R (R Z5221 u91 91) u127 127),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1398,Z6294,Z1398,Z1398⟩,⟨Z2421,Z7383,Z2421,Z2421⟩,Z3883⟩,⟨⟨(R u14 Z654 14),(R (R Z5446 u91 91) u102 102),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u1 Z1668 1),Z6776,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u117 Z2742 117),Z7673,(R u117 Z2742 117),(R u117 Z2742 117)⟩,(R (R Z4344 u91 91) u112 112)⟩,⟨⟨Z928,(R (R Z5686 u102 102) u127 127),Z928,Z928⟩,⟨Z2011,Z6923,Z2011,Z2011⟩,(R u121 Z2980 121),(R Z4698 u124 124)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5084 u120 120),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1192,(R Z5856 u127 127),Z1192,Z1192⟩,⟨Z2242,Z7190,Z2242,Z2242⟩,Z3684⟩,⟨⟨(R u14 Z459 14),(R Z5270 u112 112),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1485,Z6514,Z1485,Z1485⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7451,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,(R (R Z4112 u79 79) u124 124)⟩,⟨⟨(R u46 (R u14 Z670 14) 46),(R (R (R Z5490 u91 91) u112 112) u120 120),(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,⟨Z1789,Z6803,Z1789,Z1789⟩,⟨(R u126 (R u117 Z2788 117) 126),Z7766,(R u126 (R u117 Z2788 117) 126),(R u126 (R u117 Z2788 117) 126)⟩,(R Z4476 u102 102)⟩,⟨⟨(R u4 Z986 4),Z5719,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2042,Z6976,Z2042,Z2042⟩,(R Z3074 u64 64),(R Z4927 u79 79)⟩⟩,⟨⟨⟨(R (R Z279 u78 78) u102 102),(R (R Z5137 u102 102) u127 127),(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨(R Z1282 u91 91),Z6006,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2336,Z7260,Z2336,Z2336⟩,Z3776⟩,⟨⟨(R u4 Z551 4),(R Z5336 u120 120),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u126 Z1533 126),Z6718,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2648,Z7509,Z2648,Z2648⟩,(R Z4194 u91 91)⟩,⟨⟨Z719,(R Z5544 u112 112),Z719,Z719⟩,⟨(R u4 Z1838 4),Z6842,(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z2878,(R Z4561 u112 112)⟩,⟨⟨(R u53 Z1038 53),(R Z5761 u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u121 Z2117 121),Z7058,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3337,(R (R Z4972 u79 79) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4993 u79 79) u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1062 117),(R Z5767 u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 Z2128 121),Z7070,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3355⟩,⟨⟨Z301,(R Z5153 u120 120),Z301,Z301⟩,⟨Z1300,Z6038,Z1300,Z1300⟩,⟨(R Z2347 u125 125),Z7280,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3799⟩,⟨⟨(R u4 Z561 4),(R (R Z5356 u102 102) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1553,Z6723,Z1553,Z1553⟩,⟨Z2662,Z7516,Z2662,Z2662⟩,Z4222⟩,⟨⟨Z724,(R Z5566 u112 112),Z724,Z724⟩,⟨(R u68 Z1857 68),Z6853,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u57 Z2917 57),(R Z4574 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5020 u79 79) u127 127),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1113,(R (R Z5798 u112 112) u120 120),Z1113,Z1113⟩,⟨(R Z2188 u110 110),Z7098,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3501⟩,⟨⟨(R u4 Z352 4),(R Z5193 u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1340,Z6238,Z1340,Z1340⟩,⟨Z2407,Z7338,Z2407,Z2407⟩,Z3858⟩,⟨⟨(R u14 Z603 14),Z5391,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z6752,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u53 Z2725 53),Z7599,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z4290⟩,⟨⟨Z864,(R (R Z5668 u102 102) u120 120),Z864,Z864⟩,⟨(R u46 Z1935 46),Z6902,(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u121 Z2943 121),(R (R Z4663 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5048 u79 79) u124 124),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1153,(R (R Z5834 u120 120) u127 127),Z1153,Z1153⟩,⟨Z2226,Z7143,Z2226,Z2226⟩,Z3594⟩,⟨⟨(R u1 Z398 1),(R Z5247 u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1420 u32 32),Z6314,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u46 Z2455 46),Z7412,(R u46 Z2455 46),(R u46 Z2455 46)⟩,(R (R Z4064 u79 79) u91 91)⟩,⟨⟨(R u46 (R u14 Z659 14) 46),(R (R (R Z5453 u91 91) u102 102) u127 127),(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,⟨Z1729,Z6784,Z1729,Z1729⟩,⟨(R u117 Z2751 117),Z7703,(R u117 Z2751 117),(R u117 Z2751 117)⟩,(R (R Z4368 u91 91) u127 127)⟩,⟨⟨Z956,(R (R (R Z5692 u102 102) u112 112) u127 127),Z956,Z956⟩,⟨Z2020,Z6934,Z2020,Z2020⟩,(R u57 Z3002 57),(R (R Z4906 u79 79) u91 91)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z5094 u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 Z1219 96),(R (R (R Z5870 u120 120) u124 124) u127 127),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2264,Z7199,Z2264,Z2264⟩,Z3729⟩,⟨⟨(R Z491 u78 78),(R Z5291 u127 127),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R Z1498 u125 125),Z6590,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2581,Z7462,Z2581,Z2581⟩,Z4150⟩,⟨⟨Z708,(R (R (R Z5505 u91 91) u120 120) u127 127),Z708,Z708⟩,⟨Z1814,Z6819,Z1814,Z1814⟩,⟨(R u53 Z2810 53),Z7785,(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R (R Z4500 u102 102) u120 120)⟩,⟨⟨(R u68 Z1002 68),(R Z5729 u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R (R Z2077 u102 102) u112 112) u120 120),Z7006,(R (R (R Z2077 u102 102) u112 112) u120 120),(R (R (R Z2077 u102 102) u112 112) u120 120)⟩,(R u57 (R u53 Z3123 53) 57),(R (R Z4937 u79 79) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4999 u79 79) u102 102) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1069 117),(R (R Z5771 u112 112) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2145,Z7075,Z2145,Z2145⟩,Z3386⟩,⟨⟨(R Z328 u79 79),(R Z5165 u112 112),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1311,Z6106,Z1311,Z1311⟩,⟨(R u46 Z2353 46),Z7297,(R u46 Z2353 46),(R u46 Z2353 46)⟩,Z3806⟩,⟨⟨(R u68 Z574 68),(R (R Z5362 u102 102) u127 127),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1567,Z6733,Z1567,Z1567⟩,⟨Z2667,Z7528,Z2667,Z2667⟩,(R Z4238 u120 120)⟩,⟨⟨Z758,(R (R Z5571 u112 112) u127 127),Z758,Z758⟩,⟨(R u68 Z1863 68),Z6872,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u57 Z2926 57),(R Z4596 u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5028 u79 79) u127 127),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1123,(R (R Z5813 u120 120) u127 127),Z1123,Z1123⟩,⟨Z2198,Z7112,Z2198,Z2198⟩,Z3530⟩,⟨⟨(R u68 Z366 68),(R Z5208 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1349,Z6254,Z1349,Z1349⟩,⟨Z2411,Z7356,Z2411,Z2411⟩,Z3862⟩,⟨⟨Z645,(R (R Z5399 u112 112) u120 120),Z645,Z645⟩,⟨(R u128 (R u96 Z1647 96) 128),Z6761,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u53 Z2732 53),Z7641,(R u53 Z2732 53),(R u53 Z2732 53)⟩,(R Z4304 u124 124)⟩,⟨⟨Z911,(R Z5674 u102 102),Z911,Z911⟩,⟨Z1977,Z6911,Z1977,Z1977⟩,(R u57 Z2949 57),Z4676⟩⟩,⟨⟨⟨(R u68 Z165 68),Z5059,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1167,(R (R Z5840 u112 112) u124 124),Z1167,Z1167⟩,⟨Z2234,Z7173,Z2234,Z2234⟩,Z3613⟩,⟨⟨(R u65 Z422 65),(R (R Z5251 u102 102) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1469,Z6330,Z1469,Z1469⟩,⟨(R u46 Z2465 46),Z7428,(R u46 Z2465 46),(R u46 Z2465 46)⟩,(R Z4088 u79 79)⟩,⟨⟨(R u14 Z663 14),(R Z5473 u91 91),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R Z1761 u102 102),Z6790,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u53 Z2756 53),Z7733,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z4398⟩,⟨⟨(R Z968 u91 91),(R (R Z5697 u102 102) u127 127),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2026,Z6940,Z2026,Z2026⟩,(R u57 Z3012 57),(R (R Z4914 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z5128 u102 102),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u57 Z1239 57),Z5970,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2289 u112 112) u124 124),Z7229,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,Z3735⟩,⟨⟨Z515,(R (R Z5297 u112 112) u127 127),Z515,Z515⟩,⟨(R u14 Z1508 14),Z6654,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2608,Z7477,Z2608,Z2608⟩,Z4171⟩,⟨⟨Z712,(R Z5524 u102 102),Z712,Z712⟩,⟨(R u4 Z1825 4),Z6826,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2821 53),Z7810,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z4516⟩,⟨⟨(R u68 Z1010 68),(R (R Z5735 u112 112) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2083,Z7024,Z2083,Z2083⟩,(R u126 (R (R Z3209 u110 110) u125 125) 126),(R (R Z4952 u79 79) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5008 u79 79) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1087,(R (R Z5783 u120 120) u124 124),Z1087,Z1087⟩,⟨Z2177,Z7080,Z2177,Z2177⟩,Z3428⟩,⟨⟨(R u4 Z335 4),(R (R Z5174 u112 112) u120 120),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1326,Z6162,Z1326,Z1326⟩,⟨(R u46 (R u14 Z2361 14) 46),Z7304,(R u46 (R u14 Z2361 14) 46),(R u46 (R u14 Z2361 14) 46)⟩,Z3828⟩,⟨⟨(R u68 Z583 68),Z5373,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1571,Z6738,Z1571,Z1571⟩,⟨Z2690,Z7544,Z2690,Z2690⟩,(R Z4250 u127 127)⟩,⟨⟨(R u1 Z814 1),(R (R Z5659 u102 102) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u53 Z1879 53),Z6888,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u121 Z2930 121),(R Z4612 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5033 u79 79) u124 124),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1127,(R (R Z5819 u112 112) u120 120),Z1127,Z1127⟩,⟨Z2215,Z7119,Z2215,Z2215⟩,Z3550⟩,⟨⟨(R u68 Z373 68),(R (R Z5215 u91 91) u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1367,Z6274,Z1367,Z1367⟩,⟨Z2416,Z7365,Z2416,Z2416⟩,Z3880⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z5424 u91 91) u112 112),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z6769,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u117 Z2738 117),Z7649,(R u117 Z2738 117),(R u117 Z2738 117)⟩,(R Z4330 u91 91)⟩,⟨⟨Z916,(R Z5681 u102 102),Z916,Z916⟩,⟨Z2007,Z6919,Z2007,Z2007⟩,(R u126 (R u121 Z2977 121) 126),(R Z4683 u124 124)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5078,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1180,(R (R (R Z5847 u112 112) u120 120) u124 124),Z1180,Z1180⟩,⟨Z2239,Z7183,Z2239,Z2239⟩,Z3647⟩,⟨⟨(R u65 Z430 65),(R (R Z5257 u102 102) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1473,Z6394,Z1473,Z1473⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7447,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,(R Z4100 u79 79)⟩,⟨⟨(R u46 (R u14 Z667 14) 46),(R (R Z5485 u91 91) u124 124),(R u46 (R u14 Z667 14) 46),(R u46 (R u14 Z667 14) 46)⟩,⟨Z1765,Z6796,Z1765,Z1765⟩,⟨(R u53 Z2763 53),Z7739,(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R Z4412 u124 124)⟩,⟨⟨(R u4 Z976 4),(R (R (R Z5704 u102 102) u120 120) u127 127),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2032,Z6965,Z2032,Z2032⟩,(R (R (R Z3050 u91 91) u124 124) u127 127),(R Z4921 u79 79)⟩⟩,⟨⟨⟨(R u14 Z248 14),(R Z5132 u102 102),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R u121 Z1270 121),Z5990,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2295,Z7254,Z2295,Z2295⟩,Z3762⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z5320 u91 91) u112 112),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u96 Z1528 96),Z6702,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2623,Z7501,Z2623,Z2623⟩,(R Z4186 u127 127)⟩,⟨⟨Z716,(R (R Z5531 u102 102) u127 127),Z716,Z716⟩,⟨(R u4 Z1834 4),Z6837,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2848 117),Z4532⟩,⟨⟨Z1023,Z5753,Z1023,Z1023⟩,⟨(R u57 Z2097 57),Z7047,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R Z3235 u64 64),(R (R (R Z4963 u79 79) u91 91) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5014 u79 79) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1098,Z5790,Z1098,Z1098⟩,⟨(R Z2184 u110 110),Z7089,(R Z2184 u110 110),(R Z2184 u110 110)⟩,Z3489⟩,⟨⟨(R u4 Z345 4),(R Z5182 u127 127),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1336,Z6214,Z1336,Z1336⟩,⟨Z2402,Z7332,Z2402,Z2402⟩,Z3835⟩,⟨⟨(R u68 Z590 68),(R Z5378 u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R (R Z1605 u79 79) u91 91) u127 127),Z6743,(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R (R Z1605 u79 79) u91 91) u127 127)⟩,⟨(R (R Z2714 u120 120) u124 124),Z7576,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,Z4272⟩,⟨⟨(R u65 Z845 65),(R Z5664 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1913 117),Z6892,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u121 Z2936 121),(R Z4656 u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z5039 u79 79) u112 112) u124 124),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1135,(R Z5824 u120 120),Z1135,Z1135⟩,⟨Z2222,Z7131,Z2222,Z2222⟩,Z3586⟩,⟨⟨Z384,(R Z5223 u102 102),Z384,Z384⟩,⟨Z1403,Z6298,Z1403,Z1403⟩,⟨Z2438,Z7385,Z2438,Z2438⟩,Z3884⟩,⟨⟨(R u14 Z655 14),(R (R (R Z5447 u91 91) u102 102) u112 112),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R u65 Z1689 65),Z6777,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2744 117),Z7688,(R u117 Z2744 117),(R u117 Z2744 117)⟩,(R Z4346 u91 91)⟩,⟨⟨Z935,(R (R Z5687 u102 102) u112 112),Z935,Z935⟩,⟨Z2012,Z6926,Z2012,Z2012⟩,(R u121 Z2982 121),(R Z4708 u127 127)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5087 u127 127),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1203 u32 32),(R (R Z5859 u120 120) u127 127),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2243,Z7191,Z2243,Z2243⟩,Z3686⟩,⟨⟨Z464,(R Z5276 u127 127),Z464,Z464⟩,⟨Z1487,Z6526,Z1487,Z1487⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7455,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z4122⟩,⟨⟨(R u46 (R u14 Z671 14) 46),(R (R (R Z5491 u91 91) u112 112) u124 124),(R u46 (R u14 Z671 14) 46),(R u46 (R u14 Z671 14) 46)⟩,⟨Z1790,Z6806,Z1790,Z1790⟩,⟨Z2806,Z7770,Z2806,Z2806⟩,(R Z4480 u102 102)⟩,⟨⟨(R u4 Z987 4),Z5720,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2044,Z6995,Z2044,Z2044⟩,(R Z3075 u64 64),(R Z4929 u79 79)⟩⟩,⟨⟨⟨(R (R Z280 u78 78) u102 102),Z5148,(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨Z1288,Z6010,Z1288,Z1288⟩,⟨(R (R Z2342 u110 110) u125 125),Z7262,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3778⟩,⟨⟨(R u4 Z554 4),(R Z5339 u127 127),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u126 Z1535 126),Z6719,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2649,Z7510,Z2649,Z2649⟩,(R Z4196 u91 91)⟩,⟨⟨Z720,(R Z5548 u124 124),Z720,Z720⟩,⟨(R u68 Z1848 68),Z6843,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R Z2880 u64 64),(R Z4563 u112 112)⟩,⟨⟨(R u53 Z1041 53),Z5762,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u121 Z2121 121),Z7059,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3341,(R (R Z4975 u79 79) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18429 ok18429)
