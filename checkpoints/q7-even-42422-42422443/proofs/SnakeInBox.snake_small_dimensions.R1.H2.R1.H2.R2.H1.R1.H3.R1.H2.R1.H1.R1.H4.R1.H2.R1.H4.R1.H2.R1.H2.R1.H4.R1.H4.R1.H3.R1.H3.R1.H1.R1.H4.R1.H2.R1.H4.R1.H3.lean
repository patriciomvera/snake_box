import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s16141 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008905279020630068) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 135251876954262) (lf 693632411967373326) (lf 135251876954262) (lf 135251876954262)) (lf 827491) (lf 3391859)) (node (node (lf 79174434898054) (lf 9150621000632472748108) (lf 79174434898054) (lf 79174434898054)) (node (lf 1663051) (lf 8191246163922941165590) (lf 1663051) (lf 1663051)) (lf 2056363) (lf 125353251864634)) (node (node (lf 2214813717) (lf 8412724223781565628506) (lf 2214813717) (lf 2214813717)) (lf 132505178579145) (lf 1859763) (lf 1135033558995271782)) (node (node (lf 3288670245) (lf 124807723647008) (lf 3288670245) (lf 3288670245)) (lf 122610245066907) (lf 1974497) (lf 1135001672419328044))) (node (node (node (lf 1155205) (lf 1135019264605519930) (lf 1155205) (lf 1155205)) (node (lf 68723570810925) (lf 999877188910546958) (lf 68723570810925) (lf 68723570810925)) (lf 9003074085041039229124) (lf 3359103)) (node (node (lf 3422724115) (lf 9298239990318203011150) (lf 3422724115) (lf 3422724115)) (node (lf 5167996997) (lf 936838887815544864) (lf 5167996997) (lf 5167996997)) (lf 16980484325) (lf 1008919575289135182)) (node (node (lf 4093812749) (lf 1080987064327864416) (lf 4093812749) (lf 4093812749)) (lf 14698569923) (lf 16980549813) (lf 138547525828732)) (node (node (lf 11611234443) (lf 1022439175700070488) (lf 11611234443) (lf 11611234443)) (lf 1024091) (lf 3178789) (lf 9298276000423524368428))) (node (node (node (lf 1646727) (lf 1080987063388209210) (lf 1646727) (lf 1646727)) (node (lf 47834058006599) (lf 81367887249428) (lf 47834058006599) (lf 47834058006599)) (lf 66527500755045) (lf 138547525812254)) (node (node (lf 98966046916740) (lf 119855223881812) (lf 98966046916740) (lf 98966046916740)) (node (lf 100949364644900102929465358) (lf 1044949469739221024) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16175194343) (lf 138546787287045)) (node (node (lf 10551960965571011592206) (lf 124803965386764) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 103367511432038939215052822) (lf 2039929) (lf 1008919572671741982)) (node (node (lf 91277957880799342247591950) (lf 8191048000041778364428) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 69825364451415) (lf 3547567) (lf 131948912214062))) (node (node (node (lf 10403045515) (lf 1117004865827668044) (lf 10403045515) (lf 10403045515)) (node (lf 5436416069) (lf 7231817313704694988822) (lf 5436416069) (lf 5436416069)) (lf 892971) (lf 125353251864622)) (node (node (lf 5972959257) (lf 1117024657037197396) (lf 5972959257) (lf 5972959257)) (node (lf 53331750412365) (lf 999917870841004092) (lf 53331750412365) (lf 53331750412365)) (lf 974947) (lf 119855828156506)) (node (node (lf 125905692598437) (lf 1022425977131155478) (lf 125905692598437) (lf 125905692598437)) (lf 66526426865689) (lf 2056411) (lf 123153758814238)) (node (node (lf 1466515) (lf 666610812324053006) (lf 1466515) (lf 1466515)) (lf 122610177982670) (lf 3375457) (lf 138546921832494)))) (node (node (node (node (lf 1597575) (lf 9298140896832749518900) (lf 1597575) (lf 1597575)) (node (lf 11585104750433446281258) (lf 78068547059726) (lf 11585104750433446281258) (lf 11585104750433446281258)) (lf 1859779) (lf 3375481)) (node (node (lf 2214731791) (lf 1080976069211586636) (lf 2214731791) (lf 2214731791)) (node (lf 6107553867) (lf 84665616826394) (lf 6107553867) (lf 6107553867)) (lf 7584194661) (lf 112159112200268)) (node (node (lf 1812111373) (lf 1008926171754922074) (lf 1812111373) (lf 1812111373)) (lf 8855446076609906966728) (lf 8389599349) (lf 1135039056419192944)) (node (node (lf 7046832169) (lf 127558583386144) (lf 7046832169) (lf 7046832169)) (lf 1126021967331803290) (lf 3514795) (lf 1008900880974118956))) (node (node (node (lf 122887) (lf 119852807913530) (lf 122887) (lf 122887)) (node (lf 5570601027) (lf 8191327224318187470862) (lf 5570601027) (lf 5570601027)) (lf 9003074083391570215076) (lf 3473791)) (node (node (lf 12013707411) (lf 1008923970718318676) (lf 12013707411) (lf 12013707411)) (node (lf 5167947789) (lf 114354578456608) (lf 5167947789) (lf 5167947789)) (lf 16980484269) (lf 1135020364721520718)) (node (node (lf 18144022454295) (lf 9298194966416557129828) (lf 18144022454295) (lf 18144022454295)) (lf 5973385285) (lf 8523817079) (lf 119852807602206)) (node (node (lf 33538393350157) (lf 639588116121894924) (lf 33538393350157) (lf 33538393350157)) (lf 8389402701) (lf 3457327) (lf 1135006070465789998))) (node (node (node (lf 1646725) (lf 1135032458745249850) (lf 1646725) (lf 1646725)) (node (lf 98531217821732469624815622) (lf 1044916484389994516) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 62129454227497) (lf 94566926155820)) (node (node (lf 10256524826167014998022) (lf 1117015860944044116) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 114912858267791) (lf 90163711967268) (lf 114912858267791) (lf 114912858267791)) (lf 62129454063665) (lf 8456404997)) (node (node (lf 2886000675) (lf 124804099604494) (lf 2886000675) (lf 2886000675)) (lf 135804653068487) (lf 13872496543863466033208) (lf 123151745450014)) (node (node (lf 62125695688749) (lf 936825693675978764) (lf 62125695688749) (lf 62125695688749)) (lf 69825364451359) (lf 3342663) (lf 1035947767908483118))) (node (node (node (lf 13624369291) (lf 8265123241897275113548) (lf 13624369291) (lf 13624369291)) (node (lf 7047094345) (lf 82467130441750) (lf 7047094345) (lf 7047094345)) (lf 811051) (lf 138547391594542)) (node (node (lf 14563877013) (lf 136347898544212) (lf 14563877013) (lf 14563877013)) (node (lf 62128917192781) (lf 8191291226307494019142) (lf 62128917192781) (lf 62128917192781)) (lf 679987) (lf 1135030260326170720)) (node (node (lf 8412526037914533249156) (lf 124804904779802) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 103972048137830297584074776) (lf 14093884496544902529118) (lf 1135043453861691422)) (node (node (lf 33538930286629) (lf 675618011578810382) (lf 33538930286629) (lf 33538930286629)) (lf 6510338081) (lf 3424613) (lf 1080962874132086836)))) (node (node (node (node (lf 1335443) (lf 9298167918430513791028) (lf 1335443) (lf 1335443)) (node (lf 11585104749883086422042) (lf 936826793187606542) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 107598678076773038304280644) (lf 3473785)) (node (node (lf 3288473613) (lf 1008919572671791182) (lf 3288473613) (lf 3288473613)) (node (lf 14698520779) (lf 936833390257373210) (lf 14698520779) (lf 14698520779)) (lf 8389501029) (lf 1008918475777507404)) (node (node (lf 221197) (lf 9298276025712291807322) (lf 221197) (lf 221197)) (lf 8855446076609772716176) (lf 8389566549) (lf 131950456062064)) (node (node (lf 15637749925) (lf 124808529051696) (lf 15637749925) (lf 15637749925)) (lf 6510305357) (lf 3227913) (lf 8412724198492798189612))) (node (node (node (lf 1171591) (lf 131948912214074) (lf 1171591) (lf 1171591)) (node (lf 55531042086981) (lf 675621311992741908) (lf 55531042086981) (lf 55531042086981)) (lf 108203214782563847118798886) (lf 113258757996574)) (node (node (lf 14161207443) (lf 1117010363385823316) (lf 14161207443) (lf 14161207443)) (node (lf 1062963875027697860) (lf 114354578489376) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 7584211023) (lf 119855827861588)) (node (node (lf 52229017165847) (lf 1135032458879664228) (lf 52229017165847) (lf 52229017165847)) (lf 102762974708232082422267924) (lf 8523800663) (lf 5637619742)) (node (node (lf 95119165653132) (lf 666609714691473420) (lf 95119165653132) (lf 95119165653132)) (lf 696397) (lf 3473717) (lf 1080976068271767598))) (node (node (node (lf 1384601) (lf 138546921832506) (lf 1384601) (lf 1384601)) (node (lf 8486430125394151096454) (lf 8560027921910960783380) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 9150666052579048063176) (lf 94566926499884)) (node (node (lf 1253401) (lf 1080989262411497556) (lf 1253401) (lf 1253401)) (node (lf 131406606491791) (lf 1044925280483213348) (lf 131406606491791) (lf 131406606491791)) (lf 16175194345) (lf 1026938371845161046)) (node (node (lf 1351717) (lf 1022401787740766228) (lf 1351717) (lf 1351717)) (lf 9076798001593970114710) (lf 16712114393) (lf 138546787287070)) (node (node (lf 11216124826914660876304) (lf 76969840869388) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 69825364353055) (lf 3342673) (lf 1117015860944044078))) (node (node (node (lf 774698310208405636) (lf 9150593979034708475980) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 14564270279) (lf 972859988789952534) (lf 14564270279) (lf 14564270279)) (lf 1941731) (lf 1026919680013271092)) (node (node (lf 6107160603) (lf 9298167937122211463254) (lf 6107160603) (lf 6107160603)) (node (lf 101553901350691461298454544) (lf 8560289163674697580624) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 2007251) (lf 1080989263955099748)) (node (node (lf 15503532199) (lf 137999044542490) (lf 15503532199) (lf 15503532199)) (lf 1008925627905540248) (lf 14093884496544902529118) (lf 810742496564248620)) (node (node (lf 93091568025196665124454420) (lf 7231799294908138962958) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 6510223393) (lf 3391851) (lf 918833285667848244)))) (node (node (node (node (lf 106501) (lf 9298194940028278063156) (lf 106501) (lf 106501)) (node (lf 4094124077) (lf 7674593210272011567118) (lf 4094124077) (lf 4094124077)) (lf 130307766132901) (lf 3391869)) (node (node (lf 9731956877) (lf 9298140911126400680014) (lf 9731956877) (lf 9731956877)) (node (lf 13893197963) (lf 84666422263834) (lf 13893197963) (lf 13893197963)) (lf 8389500973) (lf 1135019265209892940)) (node (node (lf 270357) (lf 1026943868799320160) (lf 270357) (lf 270357)) (lf 6107619411) (lf 16980582645) (lf 1135043454599921784)) (node (node (lf 3154468899) (lf 1022439174492110918) (lf 3154468899) (lf 3154468899)) (lf 8389353557) (lf 3162391) (lf 8855464070661142249516))) (node (node (node (lf 79791760605869320014184452) (lf 1008923970718318650) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8412634141899923931268) (lf 8191048004439824875540) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 9076843046387410583718) (lf 136348502523934)) (node (node (lf 5704687637) (lf 1035947767908483156) (lf 5704687637) (lf 5704687637)) (node (lf 1062962225558880396) (lf 936856480001851424) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 7449927727) (lf 126452897726548)) (node (node (lf 52228882915343) (lf 1135039055949430896) (lf 52228882915343) (lf 52228882915343)) (lf 48934106488855) (lf 2040055) (lf 963882476215304222)) (node (node (lf 1062944631225090188) (lf 8191029985643268849676) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 69825498701915) (lf 3391803) (lf 117653516222510))) (node (node (node (lf 9597722763) (lf 1008918473160163404) (lf 9597722763) (lf 9597722763)) (node (lf 4899528773) (lf 693636808134836246) (lf 4899528773) (lf 4899528773)) (lf 9150666052579047833768) (lf 8926167086)) (node (node (lf 5972893719) (lf 1080990361923141716) (lf 5972893719) (lf 5972893719)) (node (lf 8781650092566125297806) (lf 1044926379994841126) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16175145169) (lf 1135024762902249558)) (node (node (lf 99517413499043) (lf 1022425976996937748) (lf 99517413499043) (lf 99517413499043)) (lf 66526426882133) (lf 1040507) (lf 1008926169741606942)) (node (node (lf 1482931) (lf 7969885229540465754124) (lf 1482931) (lf 1482931)) (lf 122610245099727) (lf 3391835) (lf 1135032458745249838))) (node (node (node (lf 1171471) (lf 8855464088253328293964) (lf 1171471) (lf 1171471)) (node (lf 15638012101) (lf 999881586957025302) (lf 15638012101) (lf 15638012101)) (lf 1958091) (lf 98964973010996)) (node (node (lf 119857170497674) (lf 9298194958719975735382) (lf 119857170497674) (lf 119857170497674)) (lf 114912858316945) (lf 2023603) (lf 125353252077668)) (node (node (lf 2751782949) (lf 15234105376) (lf 2751782949) (lf 2751782949)) (lf 1117015867454455960) (lf 2072801) (lf 810742499382820908)) (node (node (lf 134152566751380) (lf 8559964868217642598414) (lf 134152566751380) (lf 134152566751380)) (lf 15101321433) (lf 3408241) (lf 8265069185507607035956))))) (node (node (node (node (node (lf 1138823) (lf 1080962874132299828) (lf 1138823) (lf 1138823)) (node (lf 1405154423310975000) (lf 7231817309306648477710) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 843875) (lf 3424627)) (node (node (lf 927820697673220230) (lf 9298194953222417596492) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 5302231115) (lf 8191291199919214952470) (lf 5302231115) (lf 5302231115)) (lf 1663147) (lf 131950321729594)) (node (node (lf 2214813709) (lf 8855446081551400173658) (lf 2214813709) (lf 2214813709)) (lf 132506252353741) (lf 1728691) (lf 126452897923174)) (node (node (lf 3825541157) (lf 124807857881120) (lf 3825541157) (lf 3825541157)) (lf 122610245001371) (lf 138555110064352) (lf 94566456180780))) (node (node (node (lf 1220741) (lf 113255335444538) (lf 1220741) (lf 1220741)) (node (lf 8389107765) (lf 7674728318260832927758) (lf 8389107765) (lf 8389107765)) (lf 9003074085041039229092) (lf 3383707)) (node (node (lf 1812127763) (lf 9298276019115222040654) (lf 1812127763) (lf 1812127763)) (node (lf 5436448837) (lf 4026925088) (lf 5436448837) (lf 5436448837)) (lf 15906676941) (lf 1026933973798649934)) (node (node (lf 172045) (lf 9298276029010826690656) (lf 172045) (lf 172045)) (lf 14698569875) (lf 16443547829) (lf 94563637493790)) (node (node (lf 94569476931722) (lf 1044959922616074328) (lf 94569476931722) (lf 94569476931722)) (lf 6510256205) (lf 3195173) (lf 1135001672554086444))) (node (node (node (lf 1187973) (lf 1117015860944044090) (lf 1187973) (lf 1187973)) (node (lf 47834057990211) (lf 936830091722489876) (lf 47834057990211) (lf 47834057990211)) (lf 57731273498665) (lf 94566925844524)) (node (node (lf 98966248267908) (lf 1026943867054456916) (lf 98966248267908) (lf 98966248267908)) (node (lf 100949364644900102929432590) (lf 999917870841004064) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16175194319) (lf 138547391594580)) (node (node (lf 6509830175) (lf 1022431474018287628) (lf 6509830175) (lf 6509830175)) (lf 103367511432038389123694614) (lf 66527500640313) (lf 1135020364117164062)) (node (node (lf 11142328842871013457934) (lf 76969035431948) (lf 11142328842871013457934) (lf 11142328842871013457934)) (lf 52232909938719) (lf 3195205) (lf 138546787287086))) (node (node (node (lf 11476787339) (lf 1135019264605585484) (lf 11476787339) (lf 11476787339)) (node (lf 5973286981) (lf 7674539171474529533974) (lf 5973286981) (lf 5973286981)) (lf 909411) (lf 131950321729582)) (node (node (lf 5973155865) (lf 1135039055815114836) (lf 5973155865) (lf 5973155865)) (node (lf 62127843434573) (lf 7969930296323065118788) (lf 62127843434573) (lf 62127843434573)) (lf 974931) (lf 1026943869403299936)) (node (node (lf 125906229502117) (lf 1022435872735952918) (lf 125906229502117) (lf 125906229502117)) (lf 66526963769417) (lf 2072701) (lf 1135032458745249822)) (node (node (lf 1482805) (lf 666610814203101198) (lf 1482805) (lf 1482805)) (lf 1843297) (lf 3514795) (lf 927840484519788596)))) (node (node (node (node (lf 1204363) (lf 8412724202890844700724) (lf 1204363) (lf 1204363)) (node (lf 11585104750433446281242) (lf 78069083930638) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 1859747) (lf 3408249)) (node (node (lf 3288473615) (lf 9298276018015710412876) (lf 3288473615) (lf 3288473615)) (node (lf 6107521091) (lf 84666153697306) (lf 6107521091) (lf 6107521091)) (lf 8389533805) (lf 112159246417996)) (node (node (lf 4093861909) (lf 9298185953719744233562) (lf 4093861909) (lf 4093861909)) (lf 8265082710607389065360) (lf 8121131109) (lf 1135039055815114759)) (node (node (lf 7046897705) (lf 124805710217254) (lf 7046897705) (lf 7046897705)) (lf 1126020317460381850) (lf 3383707) (lf 1026915279752036396))) (node (node (node (lf 188423) (lf 123151745450042) (lf 188423) (lf 188423)) (node (lf 13356277955) (lf 8560289127390813863950) (lf 13356277955) (lf 13356277955)) (lf 1892455) (lf 3506559)) (node (node (lf 14161191059) (lf 1026938369496236116) (lf 14161191059) (lf 14161191059)) (node (lf 114912724082829) (lf 118753161838624) (lf 114912724082829) (lf 114912724082829)) (lf 15906480301) (lf 1135020364855738446)) (node (node (lf 18144022454287) (lf 9298240002412830916708) (lf 18144022454287) (lf 18144022454287)) (lf 7852466261) (lf 8121147495) (lf 138546786975774)) (node (node (lf 90673421238059478307651620) (lf 8190993956846249820172) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 794701) (lf 3260721) (lf 5637619758))) (node (node (node (lf 1253521) (lf 1135033558256894010) (lf 1253521) (lf 1253521)) (node (lf 118211393151171) (lf 738671705970737172) (lf 118211393151171) (lf 118211393151171)) (lf 132506789404901) (lf 1026915281966759980)) (node (node (lf 10256777027746147745798) (lf 1135030259721961556) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 131406606508239) (lf 90163980402724) (lf 131406606508239) (lf 131406606508239)) (lf 13577312605488510992464) (lf 8926511188)) (node (node (lf 11208532131) (lf 936826794463068174) (lf 11208532131) (lf 11208532131)) (lf 9076798002144061571270) (lf 113643491687329514818043960) (lf 125351037141022)) (node (node (lf 62125695688745) (lf 972854491231813644) (lf 62125695688745) (lf 62125695688745)) (lf 69825364418639) (lf 3408207) (lf 1135026961187029038))) (node (node (node (lf 7453250302387237781643) (lf 8412697194487219961932) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7047159881) (lf 82467398877206) (lf 7047159881) (lf 7047159881)) (lf 614443) (lf 8926511150)) (node (node (lf 118757524684948) (lf 138546921832532) (lf 118757524684948) (lf 118757524684948)) (node (lf 62128917192777) (lf 8191327255104513048646) (lf 62128917192777) (lf 62128917192777)) (lf 111830139851395718072385586) (lf 1135030260460388448)) (node (node (lf 1368103) (lf 137999044313114) (lf 1368103) (lf 1368103)) (lf 123709622509769) (lf 1720444884832141422) (lf 138546921832478)) (node (node (lf 33538930286613) (lf 675618012652552206) (lf 33538930286613) (lf 33538930286613)) (lf 53332690018385) (lf 3457381) (lf 1135006070465839156)))) (node (node (node (node (lf 1597587) (lf 1008905281033994292) (lf 1597587) (lf 1597587)) (node (lf 33539064504365) (lf 972855590743441422) (lf 33539064504365) (lf 33539064504365)) (lf 107598678076773038304280612) (lf 3187075)) (node (node (lf 3288604689) (lf 1135020364117213262) (lf 3288604689) (lf 3288604689)) (node (lf 13758980235) (lf 972862187813208090) (lf 13758980235) (lf 13758980235)) (lf 7315693645) (lf 1026932874287022156)) (node (node (lf 499739) (lf 1135026961321525338) (lf 499739) (lf 499739)) (lf 1728595) (lf 8389566517) (lf 1135043453861691397)) (node (node (lf 1400875) (lf 127558583386160) (lf 1400875) (lf 1400875)) (lf 8389402715) (lf 3260681) (lf 8855446056262632734764))) (node (node (node (lf 1237127) (lf 136347495596090) (lf 1237127) (lf 1237127)) (node (lf 97926090784102505085681668) (lf 8191029990041315360788) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 135805726957799) (lf 9060384798)) (node (node (lf 12013756563) (lf 1135024762163740756) (lf 12013756563) (lf 12013756563)) (node (lf 936861435992506508) (lf 118753161871392) (lf 936861435992506508) (lf 936861435992506508)) (lf 7584210991) (lf 123154362794068)) (node (node (lf 52229017165839) (lf 9298240003512342544486) (lf 52229017165839) (lf 52229017165839)) (lf 1761367) (lf 7986798679) (lf 138546787074078)) (node (node (lf 129753983303844) (lf 7969660049559096819724) (lf 129753983303844) (lf 129753983303844)) (lf 1024085) (lf 3277113) (lf 1135019264605519918))) (node (node (node (lf 1646745) (lf 9298086866831360507980) (lf 1646745) (lf 1646745)) (node (lf 8486466154191170060422) (lf 81367887380500) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 9150666052579048063144) (lf 98964972404782)) (node (node (lf 1677910037) (lf 1117018059967332436) (lf 1677910037) (lf 1677910037)) (node (lf 8781650092566125297862) (lf 8560172045895129923620) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16175194321) (lf 1080981567373705302)) (node (node (lf 55528894308389) (lf 124804502126612) (lf 55528894308389) (lf 55528894308389)) (lf 1777753) (lf 16712016089) (lf 8456405022)) (node (node (lf 3959857203) (lf 936825693676208140) (lf 3959857203) (lf 3959857203)) (lf 123710025195735) (lf 3424597) (lf 1135030259721961518))) (node (node (node (lf 918813498284261508) (lf 9298167931624653324364) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 15638012103) (lf 999881586956828694) (lf 15638012103) (lf 15638012103)) (lf 1941707) (lf 1080962875541815348)) (node (node (lf 6107389979) (lf 1008923972731666518) (lf 6107389979) (lf 6107389979)) (lf 114912858317001) (lf 2007219) (lf 1117018060839911524)) (node (node (lf 15503515811) (lf 1044959918455324698) (lf 15503515811) (lf 15503515811)) (lf 1117015867454570648) (lf 2072825) (lf 8264952087519248678956)) (node (node (lf 99517816152213) (lf 7674521152677973508110) (lf 99517816152213) (lf 99517816152213)) (lf 53332287299617) (lf 3457387) (lf 8265060178308352278580)))) (node (node (node (node (lf 172037) (lf 9298239976024551850036) (lf 172037) (lf 172037)) (node (lf 68723570860077) (lf 936826793187737614) (lf 68723570860077) (lf 68723570860077)) (lf 134705812644037) (lf 3416479)) (node (node (lf 14026940559) (lf 9298167932724164952142) (lf 14026940559) (lf 14026940559)) (node (lf 14698504387) (lf 999883785980313626) (lf 14698504387) (lf 14698504387)) (lf 16175177957) (lf 1135019265344110668)) (node (node (lf 4093911053) (lf 8855473106447699329120) (lf 4093911053) (lf 4093911053)) (lf 14698602707) (lf 16712114405) (lf 136348368355448)) (node (node (lf 3959808043) (lf 1044959921408114758) (lf 3959808043) (lf 3959808043)) (lf 745557) (lf 3277079) (lf 9298185928430976794668))) (node (node (node (lf 1187975) (lf 1135026961187029050) (lf 1187975) (lf 1187975)) (node (lf 1026930679425286276) (lf 738671705165398036) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 9076870067985174806694) (lf 138546786844677)) (node (node (lf 810731505810817156) (lf 1080983764853276756) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1062963875027648652) (lf 999907975236206624) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 8523735119) (lf 131950321729620)) (node (node (lf 52228882882575) (lf 1135043453995942008) (lf 52228882882575) (lf 52228882882575)) (lf 52232641372183) (lf 16577781975) (lf 1135019264605519902)) (node (node (lf 129753983254668) (lf 693631310576697356) (lf 129753983254668) (lf 129753983254668)) (lf 69825498701911) (lf 3473723) (lf 119852807913518))) (node (node (node (lf 10403029131) (lf 1026932871938080844) (lf 10403029131) (lf 10403029131)) (node (lf 5436416071) (lf 693636809208578070) (lf 5436416071) (lf 5436416071)) (lf 9150666052578913616040) (lf 119855693643822)) (node (node (lf 2214797333) (lf 1117019159478976596) (lf 2214797333) (lf 2214797333)) (node (lf 8781650092566125265038) (lf 127550328602672) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1085498367919587536) (lf 117656804900950)) (node (node (lf 125905692565667) (lf 1022435872601735188) (lf 125905692565667) (lf 125905692565667)) (lf 66526963769431) (lf 1007707) (lf 1135026961187029022)) (node (node (lf 12148170915) (lf 8191327223218675843084) (lf 12148170915) (lf 12148170915)) (lf 123160269373654) (lf 3490139) (lf 1080990361923141678))) (node (node (node (lf 25840603766799) (lf 9150611993433217990732) (lf 25840603766799) (lf 25840603766799)) (node (lf 14564335817) (lf 936831191234347030) (lf 14564335817) (lf 14564335817)) (lf 1958059) (lf 112159112134714)) (node (node (lf 14631002258) (lf 9298239994716249522262) (lf 14631002258) (lf 14631002258)) (lf 123709085573321) (lf 2056419) (lf 1080990363466727526)) (node (node (lf 3288670247) (lf 15234170912) (lf 3288670247) (lf 3288670247)) (lf 6376087627) (lf 16712081633) (lf 94563637608492)) (node (node (lf 1098977826827436180) (lf 693632410088325134) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 15101321425) (lf 3457393) (lf 8855364995867386429492))))) (node (node (node (node (node (lf 1204359) (lf 8265105214304626065460) (lf 1204359) (lf 1204359)) (node (lf 11511308765289616048152) (lf 7674539167076483022862) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 1876195) (lf 3539315)) (node (node (lf 113259295359110) (lf 9150666036628746534988) (lf 113259295359110) (lf 113259295359110)) (node (lf 5167996995) (lf 8191327228716233981974) (lf 5167996995) (lf 5167996995)) (lf 9224444023323630321834) (lf 138547391594554)) (node (node (lf 4093911067) (lf 9150593986731289870426) (lf 4093911067) (lf 4093911067)) (lf 123709085556881) (lf 9224480056518695862450) (lf 1117024658043895920)) (node (node (lf 7046766629) (lf 124808529051680) (lf 7046766629) (lf 7046766629)) (lf 1126021967331868874) (lf 3162371) (lf 918828887621337132))) (node (node (node (lf 1351813) (lf 1135020364117164090) (lf 1351813) (lf 1351813)) (node (lf 8389107757) (lf 7674737325460087685134) (lf 8389107757) (lf 8389107757)) (lf 8707908163813707907236) (lf 3408255)) (node (node (lf 10134659219) (lf 1135020364251758670) (lf 10134659219) (lf 10134659219)) (node (lf 5436448781) (lf 114354578391072) (lf 5436448781) (lf 5436448781)) (lf 15906676909) (lf 1080977169327194190)) (node (node (lf 499733) (lf 1117015861346893920) (lf 499733) (lf 499733)) (lf 48933972369477) (lf 1135043461982748852) (lf 1135001672419213342)) (node (node (lf 1417261) (lf 5534662810227242549260) (lf 1417261) (lf 1417261)) (lf 8389402709) (lf 3326247) (lf 98959939239982))) (node (node (node (lf 1253509) (lf 1135030259721961530) (lf 1253509) (lf 1253509)) (node (lf 56630687948871) (lf 972858889278324756) (lf 56630687948871) (lf 56630687948871)) (lf 66528037642343) (lf 810742499852582956)) (node (node (lf 1237015) (lf 1035951066443415636) (lf 1237015) (lf 1237015)) (node (lf 100949364644899552838074382) (lf 1044953867785797664) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16040911055) (lf 138546787287047)) (node (node (lf 53328528793617) (lf 1044959917515800588) (lf 53328528793617) (lf 53328528793617)) (lf 122610110881991) (lf 13872496543863466164312) (lf 117653516222494)) (node (node (lf 11142328842871013425166) (lf 76969572302860) (lf 11142328842871013425166) (lf 11142328842871013425166)) (lf 69825364451407) (lf 3342661) (lf 8456405038))) (node (node (node (lf 13624270987) (lf 112158642438220) (lf 13624270987) (lf 13624270987)) (node (lf 7047028805) (lf 8191048005539336503318) (lf 7047028805) (lf 7047028805)) (lf 909387) (lf 131950455947310)) (node (node (lf 10268893333) (lf 131949851967572) (lf 10268893333) (lf 10268893333)) (node (lf 62128917192783) (lf 8560226106682844512324) (lf 62128917192783) (lf 62128917192783)) (lf 974899) (lf 1035951068658057312)) (node (node (lf 6641602578041397330052) (lf 1022439171270885398) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 66526963769369) (lf 14020088513050675347516) (lf 1135033558256893982)) (node (node (lf 31339638579237) (lf 8191020979543525720078) (lf 31339638579237) (lf 31339638579237)) (lf 6510338137) (lf 3375461) (lf 98961684119604)))) (node (node (node (node (lf 1335435) (lf 8855446060660679245876) (lf 1335435) (lf 1335435)) (node (lf 11585104750433446215706) (lf 78069352366094) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 1876069) (lf 3424633)) (node (node (lf 5435957263) (lf 1135019264740130892) (lf 5435957263) (lf 5435957263)) (node (lf 6107521035) (lf 84666422132762) (lf 6107521035) (lf 6107521035)) (lf 7584194637) (lf 963882479503720524)) (node (node (lf 221205) (lf 9298194960918998990938) (lf 221205) (lf 221205)) (lf 8855446076609906966672) (lf 8121131093) (lf 1135039056553410672)) (node (node (lf 11342766245) (lf 1022435873809694758) (lf 11342766245) (lf 11342766245)) (lf 9224371956382669815962) (lf 3178761) (lf 1135001672419541036))) (node (node (node (lf 319495) (lf 125351037141050) (lf 319495) (lf 319495)) (node (lf 13624729795) (lf 675621310113693716) (lf 13624729795) (lf 13624729795)) (lf 57731273252903) (lf 3539327)) (node (node (lf 10403111059) (lf 1035945568885194836) (lf 10403111059) (lf 10403111059)) (node (lf 114912724033677) (lf 122052099375136) (lf 114912724033677) (lf 114912724033677)) (lf 9298240007367613317292) (lf 117656804573268)) (node (node (lf 52229017165851) (lf 1080989263351119972) (lf 52229017165851) (lf 52229017165851)) (lf 5973385237) (lf 8121147479) (lf 98961684070430)) (node (node (lf 95119232770189) (lf 5682263784414951669772) (lf 95119232770189) (lf 95119232770189)) (lf 1024097) (lf 3309873) (lf 138546787074094))) (node (node (node (lf 1384593) (lf 1135039055815114810) (lf 1384593) (lf 1384593)) (node (lf 127008023109831) (lf 738671706776043540) (lf 127008023109831) (lf 127008023109831)) (lf 136904835916005) (lf 1116987274514333740)) (node (node (lf 14429642899) (lf 123153758814292) (lf 14429642899) (lf 14429642899)) (node (lf 122609439695047) (lf 1044925280483147812) (lf 122609439695047) (lf 122609439695047)) (lf 13577312605488510992432) (lf 8456404999)) (node (node (lf 11476967587) (lf 1044959917650018318) (lf 11476967587) (lf 11476967587)) (lf 9076798002144061571222) (lf 16712130793) (lf 131948912214046)) (node (node (lf 62125695688721) (lf 999876089398689804) (lf 62125695688721) (lf 62125695688721)) (lf 52232641437727) (lf 3457359) (lf 1026943867054456878))) (node (node (node (lf 112711552835723) (lf 9298140910026889052236) (lf 112711552835723) (lf 112711552835723)) (node (lf 13490512069) (lf 882787994900365334) (lf 13490512069) (lf 13490512069)) (lf 109412288176133264657432618) (lf 98964972453940)) (node (node (lf 1269787) (lf 9298140915524447191126) (lf 1269787) (lf 1269787)) (node (lf 62128917192721) (lf 8191327260602071187536) (lf 62128917192721) (lf 62128917192721)) (lf 2023669) (lf 123154363039840)) (node (node (lf 56628003282983) (lf 124804904910874) (lf 56628003282983) (lf 56628003282983)) (lf 136904298930391) (lf 1720444884832141406) (lf 1135001672419229740)) (node (node (lf 31339638464533) (lf 675618013189423118) (lf 31339638464533) (lf 31339638464533)) (lf 6510288977) (lf 3424615) (lf 98964502691892)))) (node (node (node (node (lf 1597603) (lf 9150611980239078457396) (lf 1597603) (lf 1597603)) (node (lf 4094124085) (lf 999877188910317582) (lf 4094124085) (lf 4094124085)) (lf 107598678058756990325784612) (lf 3219847)) (node (node (lf 5436088337) (lf 8265105228598277226574) (lf 5436088337) (lf 5436088337)) (node (lf 13893198019) (lf 999883785980084250) (lf 13893198019) (lf 13893198019)) (lf 7315693613) (lf 1035940073541779532)) (node (node (lf 2214764557) (lf 8855464099248444571744) (lf 2214764557) (lf 2214764557)) (lf 5839167571) (lf 7852564565) (lf 1135043454465704056)) (node (node (lf 3154485291) (lf 124807723647036) (lf 3154485291) (lf 3154485291)) (lf 794715) (lf 3293449) (lf 9298167914032467279916))) (node (node (node (lf 1368199) (lf 138546787287098) (lf 1368199) (lf 1368199)) (node (lf 125907840344261) (lf 693635708623208468) (lf 125907840344261) (lf 125907840344261)) (lf 9076870068535266394310) (lf 119855827861534)) (node (node (lf 14161240211) (lf 1008926169741606996) (lf 14161240211) (lf 14161240211)) (node (lf 8707800064226900869260) (lf 122052099407904) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8523735143) (lf 125353251864660)) (node (node (lf 17044242358287) (lf 9298276032309361573990) (lf 17044242358287) (lf 17044242358287)) (lf 52232775721031) (lf 16712130791) (lf 927853678659469342)) (node (node (lf 1062944631225090188) (lf 675616912067182604) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1024077) (lf 3309881) (lf 113255335444526))) (node (node (node (lf 1646761) (lf 963882476215369804) (lf 1646761) (lf 1646761)) (node (lf 8486466157489772093574) (lf 999880487445430292) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 8855486620552901755048) (lf 8925954094)) (node (node (lf 2214797335) (lf 1135032458745249876) (lf 2214797335) (lf 2214797335)) (node (lf 8191291231262545068174) (lf 91263223595046) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16175177961) (lf 1135024762163740677)) (node (node (lf 55528894341157) (lf 124804502257684) (lf 55528894341157) (lf 55528894341157)) (lf 53332287348821) (lf 1121531563521933528) (lf 1008923970718318622)) (node (node (lf 3959840803) (lf 999876089398919180) (lf 3959840803) (lf 3959840803)) (lf 123710025195727) (lf 3424599) (lf 123153758814254))) (node (node (node (lf 918828891447050372) (lf 1008918475173527628) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 14027399365) (lf 1044917583901622294) (lf 14027399365) (lf 14027399365)) (lf 1941675) (lf 1116991672560844852)) (node (node (lf 50031738740763) (lf 8855464093750886432854) (lf 50031738740763) (lf 50031738740763)) (lf 123709085573325) (lf 2023651) (lf 1135032459349426276)) (node (node (lf 1035920284480454790) (lf 124805575901216) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 1117012018962432152) (lf 16980517089) (lf 8855247897879028072492)) (node (node (lf 99517749035156) (lf 7969669057857863204878) (lf 99517749035156) (lf 99517749035156)) (lf 12986944728738332016672) (lf 3285391) (lf 8855355988668131672116)))) (node (node (node (node (lf 303109) (lf 1135006070600597556) (lf 303109) (lf 303109)) (node (lf 8389107771) (lf 999877188910514190) (lf 8389107771) (lf 8389107771)) (lf 134705812644005) (lf 3473789)) (node (node (lf 14026940557) (lf 1008919574685155406) (lf 14026940557) (lf 14026940557)) (node (lf 14698504331) (lf 90163711868960) (lf 14698504331) (lf 14698504331)) (lf 16175177933) (lf 112159246762060)) (node (node (lf 270349) (lf 9298194964217533874272) (lf 270349) (lf 270349)) (lf 14430134467) (lf 16712114357) (lf 136348502573176)) (node (node (lf 3154468875) (lf 1022435876628267088) (lf 3154468875) (lf 3154468875)) (lf 8389353549) (lf 3408159) (lf 8855473077860397006892))) (node (node (node (lf 1253511) (lf 1026943867054456890) (lf 1253511) (lf 1253511)) (node (lf 1026932878448541828) (lf 81367081943060) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1908841) (lf 138547391594526)) (node (node (lf 83572884127876) (lf 1117012562409111636) (lf 83572884127876) (lf 83572884127876)) (node (lf 1695823) (lf 972891874627551264) (lf 1695823) (lf 1695823)) (lf 8523735087) (lf 131950455947348)) (node (node (lf 10551960966121102983182) (lf 1022398488668962828) (lf 10551960966121102983182) (lf 10551960966121102983182)) (lf 103367511432038939215151174) (lf 2023655) (lf 113255335444510)) (node (node (lf 26941189349391) (lf 693631312187310092) (lf 26941189349391) (lf 26941189349391)) (lf 69825498701903) (lf 3522875) (lf 123151745450030))) (node (node (node (lf 11476770955) (lf 1035940071327039564) (lf 11476770955) (lf 11476770955)) (node (lf 5973286983) (lf 693636809745448982) (lf 5973286983) (lf 5973286983)) (lf 909421) (lf 119855827861550)) (node (node (lf 3825410069) (lf 1135033558256894036) (lf 3825410069) (lf 3825410069)) (node (lf 8781650092016033906830) (lf 972885277557686320) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 974965) (lf 1008926172358901850)) (node (node (lf 125906229436579) (lf 1044959918052671508) (lf 125906229436579) (lf 125906229436579)) (lf 66526963769429) (lf 1007675) (lf 1026943867054456862)) (node (node (lf 12148170899) (lf 5534689832924518449166) (lf 12148170899) (lf 12148170899)) (lf 123160269373646) (lf 3539291) (lf 1135039055815114798))) (node (node (node (lf 43433863553039) (lf 9298185946023162839116) (lf 43433863553039) (lf 43433863553039)) (node (lf 15638077641) (lf 999881586957058070) (lf 15638077641) (lf 15638077641)) (lf 1859787) (lf 8926167098)) (node (node (lf 14631002250) (lf 9298276023513268551766) (lf 14631002250) (lf 14631002250)) (lf 132506252353743) (lf 2056403) (lf 1117019160485757030)) (node (node (lf 3825541159) (lf 15234203680) (lf 3825541159) (lf 3825541159)) (lf 104576584825607806998102042) (lf 2040049) (lf 1008900880973905964)) (node (node (lf 134152566636692) (lf 693632411162066958) (lf 134152566636692) (lf 134152566636692)) (lf 15101272273) (lf 3482023) (lf 9298086853637220974644))))) (node (node (node (node (node (lf 1335431) (lf 8265123228703135580212) (lf 1335431) (lf 1335431)) (node (lf 33539064487979) (lf 8191048001141289992206) (lf 33539064487979) (lf 33539064487979)) (lf 1892579) (lf 3252619)) (node (node (lf 1140973581) (lf 9298239989218691383372) (lf 1140973581) (lf 1140973581)) (node (lf 5167996939) (lf 8560289131788860375062) (lf 5167996939) (lf 5167996939)) (lf 1941613) (lf 927853682484691020)) (node (node (lf 270363) (lf 9298167939321234718810) (lf 270363) (lf 270363)) (lf 132505178579089) (lf 2007157) (lf 1135039055815114757)) (node (node (lf 3825606697) (lf 124809065988128) (lf 3825606697) (lf 3825606697)) (lf 1126021967331868826) (lf 3416479) (lf 981879282807242796))) (node (node (node (lf 1613957) (lf 117653516222522) (lf 1613957) (lf 1613957)) (node (lf 4765294659) (lf 8191291195521168441358) (lf 4765294659) (lf 4765294659)) (lf 9003056068993060733092) (lf 3441023)) (node (node (lf 10403094675) (lf 981902372551442516) (lf 10403094675) (lf 10403094675)) (node (lf 7315497029) (lf 4026990624) (lf 7315497029) (lf 7315497029)) (lf 16980484301) (lf 1117005966346223694)) (node (node (lf 499725) (lf 1135030259856408672) (lf 499725) (lf 499725)) (lf 46734814781461) (lf 2023543) (lf 5637521438)) (node (node (lf 33538393350181) (lf 639588115048153100) (lf 33538393350181) (lf 33538393350181)) (lf 794709) (lf 3522861) (lf 1008905279020367918))) (node (node (node (lf 1384581) (lf 123153758814266) (lf 1384581) (lf 1384581)) (node (lf 98530627489893313900199942) (lf 999880487445200916) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 66528037642341) (lf 94566925942828)) (node (node (lf 47830836387863) (lf 1080987063388209236) (lf 47830836387863) (lf 47830836387863)) (node (lf 122609573945543) (lf 1044957166320730144) (lf 122609573945543) (lf 122609573945543)) (lf 1974385) (lf 138547525812308)) (node (node (lf 2617548835) (lf 124804099473422) (lf 2617548835) (lf 2617548835)) (lf 122609976631495) (lf 13872496543863466164280) (lf 119852807913502)) (node (node (lf 11142328842320922066958) (lf 76969840738316) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 52232909873183) (lf 3211591) (lf 981902372551442478))) (node (node (node (lf 11476885643) (lf 9298122895628379537484) (lf 11476885643) (lf 11476885643)) (node (lf 5973352521) (lf 82466593570838) (lf 5973352521) (lf 5973352521)) (lf 909355) (lf 136348368306222)) (node (node (lf 14563877015) (lf 1135043453861691476) (lf 14563877015) (lf 14563877015)) (node (lf 62127843434513) (lf 8560262135479863541828) (lf 62127843434513) (lf 62127843434513)) (lf 811059) (lf 1080987064931844192)) (node (node (lf 8412490009117514285188) (lf 1044959918186889238) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 103971162662587912732344344) (lf 139105000128748) (lf 1135039055815114782)) (node (node (lf 31339638579221) (lf 5682272792713718054926) (lf 31339638579221) (lf 31339638579221)) (lf 6510338129) (lf 3391845) (lf 981883680853540916)))) (node (node (node (node (lf 1597579) (lf 9150593965840568942644) (lf 1597579) (lf 1597579)) (node (lf 94905178115550791936065562) (lf 882783596853854222) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 57731139018789) (lf 3449251)) (node (node (lf 2214731789) (lf 981897974504915022) (lf 2214731789) (lf 2214731789)) (node (lf 13893214411) (lf 882790193923620890) (lf 13893214411) (lf 13893214411)) (lf 7584194605) (lf 981896878013235276)) (node (node (lf 4093861901) (lf 9298239996915272777818) (lf 4093861901) (lf 4093861901)) (lf 8855446076609906933904) (lf 8389566565) (lf 131950321844336)) (node (node (lf 15637749927) (lf 1044959919260631078) (lf 15637749927) (lf 15637749927)) (lf 6510305365) (lf 3211529) (lf 94566456393772))) (node (node (node (lf 581639) (lf 126450682986554) (lf 581639) (lf 581639)) (node (lf 1613893) (lf 675621311724306452) (lf 1613893) (lf 1613893)) (lf 108203214782563847118798918) (lf 112159246352414)) (node (node (lf 12013723795) (lf 1080981565829988436) (lf 12013723795) (lf 12013723795)) (node (lf 130306155323533) (lf 108856349261856) (lf 130306155323533) (lf 130306155323533)) (lf 8523751535) (lf 119852807913479)) (node (node (lf 18144022421519) (lf 9298276031209849946212) (lf 18144022421519) (lf 18144022421519)) (lf 5704818709) (lf 8523800679) (lf 1135006070465789982)) (node (node (lf 130303739076749) (lf 666609712812425228) (lf 130303739076749) (lf 130303739076749)) (lf 8389304397) (lf 3375413) (lf 112155823800366))) (node (node (node (lf 1646737) (lf 1135043453861691450) (lf 1646737) (lf 1646737)) (node (lf 7896134315035445444742) (lf 7231862348601457147924) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 136904835899561) (lf 1135001673023848492)) (node (node (lf 963853893275631750) (lf 1035953265466703956) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 122609439662223) (lf 90163980468260) (lf 122609439662223) (lf 122609439662223)) (lf 13577312605488510795824) (lf 1008923973335646294)) (node (node (lf 12013838499) (lf 1022399588717477908) (lf 12013838499) (lf 12013838499)) (lf 9076770979996205891734) (lf 16712114409) (lf 136347495596062)) (node (node (lf 11215841098488869093392) (lf 1044912086343483404) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 69825364418591) (lf 3244369) (lf 1080987063388209198))) (node (node (node (lf 112711552868493) (lf 8855446073854818779212) (lf 112711552868493) (lf 112711552868493)) (node (lf 14027399367) (lf 936831191234117654) (lf 14027399367) (lf 14027399367)) (lf 1958125) (lf 98964972666932)) (node (node (lf 3959676955) (lf 8412724221582542372950) (lf 3959676955) (lf 3959676955)) (node (lf 101553310987325458780586000) (lf 8560262142076933308496) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2007267) (lf 1035953267681312868)) (node (node (lf 10847144907794593103878) (lf 124804905009178) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1117015867454570696) (lf 1720444884832075870) (lf 810742494819418156)) (node (node (lf 33538661720085) (lf 675618013457858574) (lf 33538661720085) (lf 33538661720085)) (lf 6510288929) (lf 3457383) (lf 7600977391653600460852)))) (node (node (node (node (lf 7158066364012550996100) (lf 9298185932829023305780) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 68723570860085) (lf 1044913185855111182) (lf 68723570860085) (lf 68723570860085)) (lf 107598678076771388835266596) (lf 3375485)) (node (node (lf 5436219409) (lf 9298122896727891165262) (lf 5436219409) (lf 5436219409)) (node (lf 14698537163) (lf 1044919782924877850) (lf 14698537163) (lf 14698537163)) (lf 8389501005) (lf 1117004866834595916)) (node (node (lf 4093911061) (lf 9298185957018279116896) (lf 4093911061) (lf 4093911061)) (lf 6107603027) (lf 7852564533) (lf 1135043453861691399)) (node (node (lf 3959791659) (lf 1022435875957178438) (lf 3959791659) (lf 3959791659)) (lf 6107603021) (lf 3326217) (lf 1008900882987483180))) (node (node (node (lf 1630343) (lf 8456405050) (lf 1630343) (lf 1630343)) (node (lf 918844288368394372) (lf 693635710502256660) (lf 918844288368394372) (lf 918844288368394372)) (lf 9076870068535266394278) (lf 123154362794014)) (node (node (lf 1220629) (lf 1026940568519524436) (lf 1220629) (lf 1220629)) (node (lf 1062963875027697804) (lf 127550328635424) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 7449927759) (lf 125353386082388)) (node (node (lf 52228882915351) (lf 9298276037806919712880) (lf 52228882915351) (lf 52228882915351)) (lf 52232775720983) (lf 16712130775) (lf 112155823800350)) (node (node (lf 129753983303820) (lf 7674521151578461880332) (lf 129753983303820) (lf 129753983303820)) (lf 1826911) (lf 3359035) (lf 981897974504865838))) (node (node (node (lf 7379454317793767374980) (lf 981896874993287244) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8486466157489704943750) (lf 1044916484390223892) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 9150634525732254580904) (lf 112159112134702)) (node (node (lf 3825410071) (lf 125352782102612) (lf 3825410071) (lf 3825410071)) (node (lf 8781587041621250719886) (lf 1044926379994775590) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 16175177937) (lf 1135024762768031830)) (node (node (lf 88253503491431971867082756) (lf 124804502355988) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 48934106603593) (lf 1024123) (lf 1135024762163740702)) (node (node (lf 3959840787) (lf 1044912086343712780) (lf 3959840787) (lf 3959840787)) (lf 123710025162959) (lf 3277145) (lf 1080989262411497518))) (node (node (node (lf 918828891648401540) (lf 8486529206778466173004) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 14564270277) (lf 972859988790149142) (lf 14564270277) (lf 14564270277)) (lf 1958115) (lf 1135006071070359604)) (node (node (lf 10403070090) (lf 9298185951520720978006) (lf 10403070090) (lf 10403070090)) (lf 132505178595533) (lf 2023635) (lf 1135032459483644004)) (node (node (lf 1384489) (lf 124805710135328) (lf 1384489) (lf 1384489)) (lf 9150593986187843141784) (lf 2072817) (lf 9297969755648862617644)) (node (node (lf 134152566751396) (lf 8191029986742780477454) (lf 134152566751396) (lf 134152566751396)) (lf 123710025179345) (lf 3375473) (lf 9298077846437966217268)))) (node (node (node (node (lf 565253) (lf 112155823800378) (lf 565253) (lf 565253)) (node (lf 4094074925) (lf 936826793187835918) (lf 4094074925) (lf 4094074925)) (lf 128108474179749) (lf 3539325)) (node (node (lf 1204243) (lf 9298185947122674466894) (lf 1204243) (lf 1204243)) (node (lf 1679437) (lf 90163980304416) (lf 1679437) (lf 1679437)) (lf 16175177901) (lf 981897977524863054)) (node (node (lf 499745) (lf 9298240000213807661152) (lf 499745) (lf 499745)) (lf 14430134419) (lf 16980549861) (lf 138547391611004)) (node (node (lf 11611234467) (lf 1044959922079203408) (lf 11611234467) (lf 11611234467)) (lf 745549) (lf 3490079) (lf 9298239971626505338924))) (node (node (node (lf 1384583) (lf 1035951066443415610) (lf 1384583) (lf 1384583)) (node (lf 1630279) (lf 81367618813972) (lf 1630279) (lf 1630279)) (lf 62129454243941) (lf 138546786844679)) (node (node (lf 810731505810817156) (lf 1135026961187029076) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 44535523106831) (lf 999913472794427424) (lf 44535523106831) (lf 44535523106831)) (lf 7449731119) (lf 136348502523988)) (node (node (lf 10551960966121102950414) (lf 124803965255692) (lf 10551960966121102950414) (lf 10551960966121102950414)) (lf 103367511432038939215151126) (lf 2023639) (lf 963883575726948382)) (node (node (lf 11142328842871013457958) (lf 693631312455745548) (lf 11142328842871013457958) (lf 11142328842871013457958)) (lf 69825498701855) (lf 3350935) (lf 125351037141038))) (node (node (node (lf 13624254603) (lf 1080976068271833164) (lf 13624254603) (lf 13624254603)) (node (lf 7047028807) (lf 693636810013884438) (lf 7047028807) (lf 7047028807)) (lf 893003) (lf 123154362794030)) (node (node (lf 3825475609) (lf 126452293746772) (lf 3825475609) (lf 3825475609)) (node (lf 1712209) (lf 972891874627551292) (lf 1712209) (lf 1712209)) (lf 958515) (lf 1135026961925505114)) (node (node (lf 99517413531813) (lf 124804636344342) (lf 99517413531813) (lf 99517413531813)) (lf 66526426865737) (lf 2072827) (lf 1135030259721961502)) (node (node (lf 1466531) (lf 5682263785514463297550) (lf 1466531) (lf 1466531)) (lf 123160269340878) (lf 3318163) (lf 1135043453861691438))) (node (node (node (lf 43433863667727) (lf 8855473095452583051340) (lf 43433863667727) (lf 43433863667727)) (node (lf 15638143177) (lf 7674728322658879438870) (lf 15638143177) (lf 15638143177)) (lf 1859755) (lf 119855693643834)) (node (node (lf 119857170497674) (lf 1135024762298269782) (lf 119857170497674) (lf 119857170497674)) (lf 123709085573265) (lf 1859795) (lf 1135033558861054054)) (node (node (lf 7046766631) (lf 16844816416) (lf 7046766631) (lf 7046766631)) (lf 122610245066955) (lf 2040033) (lf 1080958476085575724)) (node (node (lf 1466519) (lf 693632411698937870) (lf 1466519) (lf 1466519)) (lf 123709958062288) (lf 3359091) (lf 981883680853753908))))))
set_option maxRecDepth 524288 in
private def p16141 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2ca622086238926188a591c16303ed16660c5817d0861163628e81f88197032c2cc858c963702b407b4b1985ea0a3c1694b0b83a608422d6c34506ed0d76286835d0a8907462ca85ad03a12bde1e9831b0709188e11884108c430d6c2a2461b8336084216ac47905a9185611582528c2711042a2460f80021632306c3590a89173e2ac85ce84b700bc12d46058ac22d322ffc55d0c4106f625f81bc8bfb156459445fb8aba2c62299c0211635091629982448beb12f45954255806e0952178c55905e110c620184308973156425c4115822e04522f3c55d15ed164620185908bc7127c0dd420d8aba0832208c401082110be201842e82af00740ab4233803e08ca065c02b0195032601580c882df00b40b74249805e0922123c02f048d15b62ac856c8b83186c2f345978c46165a2d5c5f50b55169e2e085a68b3f178c2cf446d8bfa11b22f4c5fd0bf5177e307860c8ba7183c2e945c58c1e17a22dfc5bf0b8917462df85d08b9316fc2e445ad8bbe16b22e1c6150b850006309800089d7181427545978bfe13aa01cc597007116562ca80388b1b163401c45d9897a1564079819b161516f62de85c10c5a15a22adc3c901ea082c2748559041a11ac27284670ad2189430d85d906f90dce2ac83728413157410442118aba0842105c55d0415083e2ae820e86fb156c1be44138802104a20ac4010829105e2008416963f12745964b15880a2cf257dc4bb166d06360c68b22912f008c58f4175806a05d2129c03704a5094601b8250849f00dc1274167804a059a1c4c56107110e1e2b08386871b15841c643858ac20e121c5c561071501d6010807480e7008403940c18046030205ec0230179021601880848877101c21d45db80462c52067c033019d02060188080810700c40414077804201da05fc023017d030e01180c2884710142114427880a109a21cc407087110de2038436886b101c21a4165804a05920b4c02502d108e60138238846f009c11b423d804e08f211dc027047516162ab8afa884b10142124429880a10a22b3c55f0acd001e01280068ae315845a3431f806a176a178c3cf097100062c2800084b7096c178431d863a0c7c00b4431896a10c224ac49507960f443ab44958e860f3c44b41ab892a05540d544b9897214bc2b84a8f8802100c49442c185060b841604a6d8a5e14c447c486d96be218c1cd886c800f00fc0038168941f283c5368135151d2d7e1d8839f117d1b2e1d986ca96bb114c2f24b5b83362d6625e856b8aae15aa33dc67b075e19f25abc50f092215962ab8564965b0084013830305752bde0cd8af68ad71594596856a8b9b17f42e645eb878215a2084c115138e04245464115820204544df45b18bd617f42d84b558bfa17aa2c8c4b5085d0bc617885910071163e01c858f02ad1e0e0fe82008b33184c2cc46018c36180427547798ef2085c3c1439d87260e72434c8b5075e21a21cec39d073221625a9cb5316aa21cc1cb88ca96ab0e3c1c8886296a7241c43683a3117d181e28b86038c1e180c27545cf8a5e12d416c82d7076e08fc2b885ed085d168e10d82170c89163e2d1858e8b2700e42c985d68b23164430385ce96a3026c02b40fd82d6080207dc0fd001603ea5a7c0d701c60cfa310c20d0c420df25a6cb470716121419183210342067c00b46218b7a17042ee45d58c1e17522f7c5c10b7916de2fe85ee8ad718842db85590ad613941044b4b961e185a5a4c52f096a15a25a3c47d09fe0e2a122c245085d2d1617b82d696870a3c15846198b2600e22dac5df0b6917ce257856888db17cc2364299852e0a622c3c5870c3115be2ac856e86e712ec2b7436f86de014c1b942998986121214ac299052a005a5a0c5590a5e12d42b54b3f880e1314126853b08752cf60c7818d0845176e203840b02e916262c485da9677186c2ec430d861a17622f6c5ed0c4d2ce6204840b002d2cde29883cb0ad12cd622985f6966715642b54b31965a18822f6c60f0bd917c62f8846c965315c459481be96172c2c2b841bd88c211ac26781bd05812cbe18a833c8ad315642b44b2d8c46185a2d4c5fd0b512cae2ac819b038e15c4594c5a90bfa18a22c9c5f50b2507f6012818d029605a20fac1f509e607f2593c0ab0152141205dc02303b2078405d4b258a4607e2591c14b02cd08b601b822d051e093a590c035033e05d212bc18d0365095612b82cd04aa094c163822b05610b36136826f0561095e1668256963f029c05d4349830e080a1a3c349068e141258ec26f058e0c3a58dc07100e612ac0d94071804201c22d1c6150b452c6610881410b7316e430d859c962f01fc09e4b15814a0302581c56107aa2c0a589c559160a2bfc2b84b11862a0d5419e4b0f8c4616da186c5870c490c26184804f06192c361d388d896172bfc1064421880a1082584c56105220e2a583c55f094e0a442b384f107152c162ac80ef0432065c10645e188a6178257cc56115f12c0e14b83849603158418d83d9052e0e3257dc513093208842b24af58ab22c022c5c55915f6162c30b8af50b72161c3128b018ada15bc26e845d0ac92bd610584df15e92bfe3128afd8c3616e257dc5590b6e188410584e50ad92be618d829707b20e1257bc1d304112bd610684610ac92bce13c84588be3186c2f844538c46188212bc22d04ad1146228805508a5) (q (ReplayFast.packedGroup 6 0x14ec21c44238a36108a20fc41f02d1312e24f84da989311bc23d81b280cf01a4033848483b7076c00b4c4789860a3c24e8484988b09bc1284c4389422faa620c38907160c6c1ef4bd397a60ac261fc323070930f629f834e987730ec09e4b7d89122df22f0c409080a014c11d43f58be617841fa4c3b8b3e18aa61cc00f00260c8407b838a986f016c03845d7872a175a615c8b5120f0ecc483406b80da06840354aeb876a0ecc42c4a2994522bb415f8aea97a712ac03882b28c2b130421a45d787420e6c46543698c32175c1b4422d85aa1854615822d098a0b6205ac0b517a530d62a083789867128c2114a99835a1212529c2ab00e506ee52980a71532041c55141b1836211d40dd4a5394a604645514c31801601c2617c279047530b6139825297f305945fc8168985708ac136823697970ab418540af815e033a04cc059013201ca5e3c05b0a652d4e0538c2690d32c9c05e48578096013c1bc45c7805e089c2df405d80ba017c24245c384f22f1a123c09900e108ce12c8227048e08cc2e185c6873b0e745a98869074a0ea442b439d873a2d4a436c86d07660e841da88568b6b09e45e545958b2a16d41014c29802a004411d80bf80a602fa613c0e901793096187830b135b127415c4115803e098c30c4105822a26b408289b0984711fc202840b130a01cc02681690365306619c8966930b11fc0db48cf89922612442c445119d21fe203887f183208c44428881887e220243fc447088221fc11888d89843038406d895a92af11fc2808405081613bc0db81b31802255a102c6190a86081260fc0e906f1307613b823a932712a4277856692af07e40b44951842a20c22c7c0e5014a02f2102c5b30409051e0a3858e8203040408b810512a104064ab810112dd263e001803b00e5262e4c5899302f6263a4c5c18902fe262a1a2c2710689253e4ac8339129d306e23685bb041d0aee24482ba9833101420388e111b7234c21f88da90bb218442e844110b5305e05380c08b5f2c3c2d74c15801601ca609c40f13013046017802b12c1303e2028407115a11044554c0d89ea13fc2038409069e0d3416382509807302c601898698170fc41f7899c98131014205819102d1301e202840904750d162038409068a094a602c2750471300e1f689849803008c6004bff84ea08ea4d0c275013a0ab418849998c4a2bf4105493d8232047449e497397fe15524b2c18f09cd251608389448e830f2c3a0489587a222524aec99913420ce44b2494592e6046408e895d128a3006053805b16712ffe202840717fb014c02884548b4b12bc2948b328b27148c2d243678b260d9a5fdc5950b6a0d225fac1fd17ea2fe6252842097ef08ac11d4bf5829605925f9c16903fa064421b4bdb8a162f6a5c5c53517161412307c29107111826307860897e32d7c2b44245880609125f7c24d0a760d2a2f5c5310bd52fb6223854497d7147c2b34be98c16104a5f3c3d316d12f9630585448b2f2ccc233820883cf079c2cb4be3889a15525f0c4af091a0ba426542bb895e14a422382bb16652d0e17a8b4297bf18a45aa841302a207da586c4f903ed17e658686288b8317042fc4bb99772189a5eec4470826182c2a34bdb888e1042305c5c10c152e5e5aa8b9697b306ec0db81590342005a5bec43f08212c362f484cc923713dc2aa460f88a615a22e4c513042e15922d2c4a516f90aee59a84ca81632c3448d40af816202bc282408180b2026404042b3857611cc15942db8b92169216ac2d505b5071604e830e837f11bc23c82b6833b0154026830e833309a426481bf038a06640ce808d0c1d2f5e239848303652f5625482af8a42159a155c2ab055e12125e9c0b30a092f460ec8504979f14140a7c14f02d12f3620e81689797107c22d4bc9814e02f25e3c41f04752f1602d80729787078400b4bc180b2026404144e78a0213d410044e189c2139c5dfcb33177b2bfc1044ba1852a2e825ddc31b06992ee62ef8546976f165c3044bb589ca0822552c08b01122a925d9c095011a2822527c01b003e00745274bb184ce267a4c6c997131a10b44d145918a5e2d042f68590975f066c0e1461584da18525d6c5df0c4d2eae28f8ba984760ac25d3c02700420ad25d2c0e901852e8e262817308752e86262848481f3016c07c4b9f897a15a25c3c493170d2e76294856c97370d6c1aa88e0972302b406745dd832a2dea2c4c5dd0b1217bc3158b909733012c05e45fd897a17f25cbc15108252e56262853b049a10d25c9c1550a2e104a5c8c56f0ada119c2728210964b07645924b8f897a15ba5c6c1d90b192e2e2a78434971307640fb4b878462105a3fdc7f505c21fea5c2c29509092c8e2918b2296632cc42b64b838a761412169c4c505a52e0602c80168fb712f43ed4b7f86b20cfa5bec16308452dee03f84bf03852de602a805106f12dde5bb881b042a21325bbc223043a1fa25bac04b06212dce077820a950b2a140978a28968f0c545a34b7182c62dbe252842880c7018c0424b6d80ba01c25b5c15903652da6148838485a709341694b6795fe15b25b2c43d047e10d25b1c43d16c30d4c2a24b5f966215925a5c5651696082a5a6c43b086a063c22d45bf846616fc01c4b4786b20cf2300c55903a615a43008624967b01840404b378a1611042a34b2d83a6082a595c0610109) (ReplayFast.packedGroup 6 0x118e286875d0b5e20f43e688ef062a14b448c8807101608540e98462900f2f542d047cd8eba16bc41e85a1132618540fd880b042a1f323e7c53d18f11d763ae85af10791d763ae85af0f22202c10c87cd83a6246429489990f991d7630a85a103b214840fc81f70b1e16bc3c8818d09ce08040fd852711de1d7448e89188c2b0c4c2d789010c2a201c484879383ca169230ac5a1062616bc48084470912143430a45b188a616920f8c155172616c40f8461583b214840fb8151082617942298a788b5f310c2d043139206248430a831316ce2102275c4c305ee1d545b882b0862716841898b6717aa20340e982150a5226643e743138b4214345b3879304322efc40680b909d60ec42d7831310de03b45844bbf8a420ec4627886e8b5f074c0cb8155041e16bc0f84b65898214f45b246158c2a1682490c92116cf15dc2d04b15962a08024ccc4bd03362efa48ecb05079e2d9a481c9030b41245e03380f6922b03bc4cc8b328ee7111c24484af0c5207942f487730f4e241e0e484cc83cb111c24485290a1a18a4313832516aa177c20981e50a8d240e6218577122918562bb890289d7084c2754325888e100429485590a1a18a43138b550bbe0c9430144eb83a6065c2948559080213ac2f782088b430ecc49385290b422044422875f0c2a1e7657f8b728c2b249c3ce8b328b430ecc49385290a1a078c0ec88450fa61d7c25e819b01de241c59986270c4a18ac2ea85df15fa167c58282110f2a13a42358917005a247c2d088f106b20f3c306833d087a110411f891d0a7a18522d0c75f01de1f4c493853f15f2168244dc4410c19168644d85a1190d322623d81b6990f01fc2fa80fd0281091e220824696c72e545b18bee98fb127c0db4b598436065c24c8b58984b061c5fd4b658a5a0d6418a85d50bbe0cf45b2860c978706c425281688ff31fe43f94b5d83be2f0a3fcc80d05c61fe202fc0751876017c1c545a1924e1d7c1e8889a83f7158418d853f03a9075e012802303f507562908bd0814b039405241578b4a2d74633400183ae075400085a102ad2e9e26182f709b5118e2ac8462912b12f4599479d897a1f4a3aac2f718fa1e723a0c755079e1d023aac8950ea9165e257848b16bd11a6223898506521512231c46309d6180c2f786270b2d118e234846294f31694484458981ea162414449078bae241a07ec0c501f9112e22584da808701240138021008630945d3479d893a0bdc53c42b585ee0a3c15a4121824226ea3ccc79908821e725dbc52d176e1832642c027004a10a2556c3151559320e14882b699031514194841098ff13f427f8c4698fb016416b4c7b80ba01d263cc4c508692eee0ed850486db0db429b8bba98ef14e428e8554923713c448d44f989e613e42aa43258a8a0c944c24c75806a00dc21d414b829605d2639c4a308490a2607a8288982b012c60a4b27964e0302638c29707aa0e22637c0b501ed31b628e8b8898d70c6c282460d8a1a1832634c53d087115262868548958f12c45634c6784622612306c52d0c192b1e17184ca94eb12c4223848904620b8c4c285c18b82132a50bcac7142e04ec53a4c6588e6120c0dc42d9851e0b62631c025004206c25bfc00f002603da556c52d16fd09e650e859304f208da53ec48d091221f253cc28f056d284e538813b142528865068a6b02762ad24f7ca2114fa04cc4f74a21826204bc51041dd83ba2ab4534813b141507760ee8a79026627b24daca2d148e04ec4f04317939a269c09d89b485130c5c1e3828906f90b6617a82d898c324dc62fc92b088224ca62ec44712692f762448bdc98b7111c2094c5980ba01ca2e8c46f08f20ac2177c4b3099900e601c85d105dd152629683590a91315e04e8c36822b04541c24c5580d2016c15b4b15962a05d2629c5290a6222c261dc05b00e92e5e223850b091216943148b9703652c362768b0c96d7067c5b541a796aa17a420981a70999033e21e84cc814b02940674c398922143c2094c2386420a6c1c24b39880e1ae459c411589fe1212016c5f90b4a072c0e68629022a16a40168029038d306e57e8210822b16943148b55130a189c2ef85f9088e14a45fb854501c604542d9834897ef111c5dccbb90b4917fe2ae8c1a8bf312bc24485a5088e17e2232c3c901ea15bc2b6846708ca138c2ff424f84e6093a5f3c4bd07a201fc61d856897b70c6c5f34ba1896612f4472461f8926122442f45a7975a16920d5c221032a07242c281ab0b4e187a5afcb5f16652dce0e9821516e5221622388848b9f101c5d044038806173a2e3c2590b8d2e2e2038b8a92af11c44ab4bab894e2eaa270c4711845118e23184e0979b0eb45754bb3853630e259bc52b166d107e0c8841e852706445e6406b852601aa2dac1910b6926162448bda896f11c44c24245896e09125d1c53d17452a960468aa48b33025c5d944318a5e1662123c52f0861016602c824696e309b45fb427784ee301a50ec52316e10636012818c83bb04bc0988a1c83b707740ed4beb8aee232a25fc4bf11962fac461848918a52fae25f88cb090e2faa629c577118d12fe4668491118612643c4848b118e20ac2be88c90a5211ac40081d3042e11742308bbe88d7076459142c580fe12fc1e885690c5216a42e681c708d60b12619c237186608ea628c09d00ed313e2538566989b))) (q (q (ReplayFast.packedGroup 6 0xeb41d3814705a618ac2cf862515fa189c2ef85d50c5217a42e6845d0a46147429088350662051446e813f098213144718813112612243e6413f83360284294852109da04fc21e8437086a05ac11f85f5058a224c5ca88b306b60d0419e8135042104fe0cd84bd0a421b0436280a10a52078c28385470a8a038c1b1813f02d617f42fa818700f62fea09fc52101420d6c45984f309da10ec100823f049a0314449807f05860fcc09f4145828e0b4c31486270bbe18ac2cf83a70a420cc436086c50b6e0284294845d03c6141c27984ed0882091c59b85910a8a05ac0b680e304ba080406282030b6618640a2807b027d0cc629087c285a72e740504147875a14841d387508143051c1d680a0850f0efc5c740a1828e1474050828587662322050c5810141090e12685bb05a62e8c0668294833315bc2b684671769051e28e85211276148428e884f0a4214743ef84f309da1da40a388fd0a620f3c2b6862b0b3e03bc0cc8c8711450666290851d09e2066448888e716060e9c49141998a42147442341478a4214740a381990ed21f7c47380ef073624445ed8af91246228c1df814317ce2c5c2728c1b0b39066628e85210ed21f7c47387170e2611740f1850711160e5c48881991146090c57c88fc848712f42ac84010a620c541e7856d162618a43138b550926180c28a8623050e0a140c2800083330a0c1e884930c522e3a0a3c5210a3a213c290851d03361f7a050c51d014220cc24b851d01422384257845d0a42239c24885070e9e08740778b5f09ca2d2a050c3b301420edc41f851d0a4213c44888b690f7d028628e88850a4220fc28e80a107662442050c3b3092e227c46984af08ba122428e852103c6141c27887130e2e235c49a88d911fa14c457d83150c52189c5aa85a90b9a17541d8888b05222da4584876901420d0c19e80c706ae0ca420b87df058a01fc2d0814705ce0b0a050c0ed0a3a14843b48afb0c5216a4050822f0fbe16843d084ab07f60ac2050c243047e2bec315859f0c4e17542e986290bd217342d48b550a0e117420085310ab20c54301851d0a421c5c38984af091213b4208843d089210e446a816b06620cfc3ef80a101a601fc0cc81bd038d236628e852117b61efa46bc43f169218a45aa85b70c4609144458bdb11f92356298843902d61f7c162807f06720502469c4f11606147429083b31145227e28e8521076624da442c5210b05211e1cd88e686d71314291851d09e213b41eb8bef049a0dac5a6483f8a3a14841cd883e8b130f142c4483f8742239a416c4af0add1efe1d8888a892f1474290893b076623a222ec51d08ba148c42388d288bb211c291882d08ba211c29187bf107e141c46b821d16b50846274821088bb211c291883f08c21174245849710b6235c41685291666189457e88851186087441f852309e208341c980ed161222da442c58111a121d628384f116c521be14b838c84e709cc0c8845a90970e9405c4847876620fe291851d0a4224bc46a883f10830e9c05c483f8a42148c3b185210a46235441f839b121520fe2788b030a42148c44f87d90a461474290892f126214a442484bb07a215a4315859f01de13cc2768c8688d318a43138b550bbe11a241ec097184920e646888e108822362417c88511b5204e47188e7088e2352406c445087e24ba234c52908d1157e03080f686e70f441b941798abe20fc2bc81788abf0e9c417417990960ecc417414782f2051a24dc28f05ee0ac20eac55f03a9112e24d844a80872c7c021450d8ac2143228ac515170d0db61e9836c8c47145431144b3891629f20ccc4b30331202e2858bde900f013422d430b84f60c2a0d1c011034520161d983b110cd084e10987a28fe70e6c47647ef8736244a3eac4c109b5182e25382ae8943128464242b58ece0ad43b1435d888207c4305835c8f9b12c417284ca8f531d9422287668b7714ec2dd422b845608e23d3c4af09951e5e172888688971304225479389862e123bac5a50c4e177c15d83ed0eb9124e20084930ee7157425e819b08d91d762858bec85d30ba43f746158a16124c20945ff843208543ba44658ab62bfc23245f3879e23b2171c2e31125177622282448b7709341a845af842a1ea22d0c1c90bb913ae14784ea8a1b101c2d044698a1a11a215ac50d046207ea0d3c447034d010e24e802700420ad402145a7804e008415c45a186362e0a231c291189e13c41c24325864a1692189c01101ed07ee2238be5130907c62868b2881730e6c05c41e58a5217ca05cc31308c602e40f281f11072111c2d3860c83e307ec18981e5095e156405c84630c2a16840f88793100907c62238489080218340f8861103a62d542f48c67130a132c3f9822f05be129c206c291056107ee18981e508c6111c24485a10a1a07642908bdf0b49079642381e50aba02e41898463088e100440981d311e607c62868315176d079605c831308c6111c24485a10a1a076429081f702a2104c5aa86110c1a23ca05cc5a10c2a118c20681fb01720c4c28685a503ca1dcc25484af172e064c01687a68173211c1898463088e122420684010c2a168428681fb102602e410a81d303e21e5c25487610faa03bc5b9819b096616ec2ff8b550bd20a046338985099621d411782df056107ee29f81d90a4207ec0fc81f71326163c0c6c18d0401) (ReplayFast.packedGroup 6 0x148405083b511d5051e148840d05720c1461b40a1805a0ecc29087ef0142051c28e8884814305b422e8521028e00b41d98939091201ec050850709e22f6c58188ff114a0d64296860d096207ec308822f0bd2133426582df081a12ac3f081c90f4505b622e8521028e00b41d98939014213c444683a314ea02e458188a4828f02842c0884080f7028422e8447005a01ec0d3413f8b02233203dc581028e01ec09f802d02da0ea44664147814211740168441028e05b446f414781421174223802d028e069e472816d876604fa0abc52d168d051e21e849d0faa04fc0168303028e0eb446641479096028209fc0a1005a148447588410a42028422e8447005a160449c407b805a219429083b3111900b60a3802d02da0f4409f807b0142117429081a70372055c14b81ce82af055c45041cf89e204fc01683b7070906e6050807b005a05b41df82c2834f00b41db813f09e205b45b483d1079e14844298af910cd05b60a381a702da01ec01680a108ba148439d81b9077a29d410880b8837304fc2908af90e85069e01683b709e22da409f416d827e00b41db84f1034e05b429081a70eae0ebc03d41a7827e01ec01683b70142148c29084f107760f2c05c8b69034e2c0c39a41a7877602e41ac8529075e160415a416d96d21ce209fc0a100f600b409f83b901720f041e483c5076e14a422e85210a0e13c4276816d0e8618f4320875703721d9422081a682db01ec1cc813f82da1ca4050807b005a0efc05c83d1079e11740e7849102da0edc29485070f8e196c32e87b7027e06e627881b906d5073e0b685210f9506e617e824282db05b401683b7014214a429081470eb60f3c1e8889511da226431385df10e905b603d83b3005a0edc050852908ba148428384f109da1d6c48683cf112a11040b688ec827f1f24220813f1681051e1d9807b805a01ec1df83b90e8e00b403d83bb077a0efc39e8af90e8901ee01683b7014214a422e840109e207c4248807b028e06e425e8b330c521dcc140838483731c9c1e783d10f722be43da414780f6073c016407b805a01ec3dd83c90e4d01ee0508529097a01ec599802d079207c422e8491080218a41bd87730e6101ee0168147066602840f8845d092214a42008507116a1d1c1e881b9112a18a43138b550bbe01ec45c8829088216443b98411054208ca0f8c521005a07c445f83c90ea107c6290802d0ea20f3c1e888b315f2224a0b6c16d0b21073e39883cf07a2209c57c882283730f241e8888e834f16445a0816d847e189c1a585df16c1051e0a3874707821d120a3c3c9079e229a07ec2e310c500b607e802d0142051c22e852102da0b14426416d88d2079209fc6290c4e2d542ef8c8081fb0ecc0a3407b87ae21d2016c52100f603f4395802d014214a40b6845c81fb00b4050852908ba05b416980a100f603bc016813f028e02e4314862516aa2bf4106855b160a064c23080fd08ba028422385210b021f7207ec45d0a0e188c20981510a4213c43e5876d0f6612ac0dc8b0900da07d4063c0a701ed01ee01680a10a5212f40cd85690c4a2bf410680ef08ba02840168529097a15a4312858716ae066c57e820d01da18a45aa813f028e02e429084f10bb21d6c584873b18ce0842016c0a1027e051c05c858108ba02840a3802d06c205140508147005a0d841018521027e02e410e82d301fa189c0e785d511f6031c556402d8406148422e80a1028e04fc05c821d0a52148c28e81e30a0e13cc27681a700f600b416986290c4e2d542ea80fd039e1f7447d8aad062a0cf4062823f040205ac2fa807900fe22842628b4d086a0bec21e82d70c460a3c44340fd85a6189c2ef80a10a52148c290850718be151203dc1a70406148422e80a1028e04fc05c821d0a52148c28e850709e613b42fc870705a618a43138b550b5216dc2ea85df01fa11444998c5f048e07c425a842f0a9605ac443817d040203143ee8aad03362ebc47d8b7b00f6228412d83d705ea2bc207ec21d0a4211740508147027e02e410185f905a6189c2ea852909e613b40e787dd11f6066c2fe80fd1559069e101852108ba02840a3813f01720874294852309e213b41a98359034e17e447d82d30c52073c5aa85b71266317c31184b5085e221c11f8bdb0696243c1eb85891141069e10e80a1028e0d64290850703c6117409f80b9005a23ec10185290ada18a431385b70bbe073c4998b370862069a0e7c625167618a422e852106d61f744508289121e2f6c44382830925069e315859f0c522d541ac88fb0e161c1c1af85430692188c2d988870c322f6c049808b121e03d409e402d8a52079424484af064a2fdc15d8629040e061c1a48097034e00b42d985ab039d080e290845d0142051c10e852903c6141c31d863f058a080c3b342c5814204fc0a382c38b0202e2108c5810ecd080e0a285f917ee0aec1af83611079051e22e80a10a52051c101821d02d9080e10180a1028e11743bd82c3042220c2161c49103ca12bc223862916aa17a44c28c39099608bc151815105be207c5eb84ab0561084609f85811055080e050814708ba12442948507044a2fc425e87ab0142051c22e8529043605b65988b56828f148405086c10d8a14a422e81e30a0e051c47181450bf22fdc15d80e304ce20f20a3c521027e160446541458a5207945d6875c827f)) (q (ReplayFast.packedGroup 6 0x1ba4022802700921334267843d087e103c17286ff0d522e5436b837106aa2b72010c04303ce1c240da8043004210060e482c598c6193a010c043004200940d889d10c9e086434241e78afa010c2bb81b503ce075c200867683cf010c2bb81e70852010c162442983ae19da162c1e30589100638a85290d0a0c9e0e9899883cf010c2bb8021004a178c32741b583ae010c33481b50aee198a0dac6590ca6008401281b50362190a0dac0430cd20df433081550ae6010c334837d0cc212242638517080215640118025004e011c024866708b614a42238bdd0826294456985e5064e079a0d5c025004e31ca021c4970852010c24581ab036a075c22a84830c8d11560da84970086122c22a82470cfa128414883990cfd128624b84ab0b4d11560eb83b30cdd091e10b820a836b125c0d58643095600840128247036906ae021848b095e06ac32a81978436065c0fa41ab892e10a4021848b095e00940138b590392075c33684550356187434085e90946033c21244298a0e144428784290d69125e24b8043091619ec10e820a892f0ed432b44698a6211a2241c5a316b5010e1da83b30906125c3448649004200946328042892f0ecc35d420b8336082a241c1d709060ecc24b865916b219f224bc5090a2619d2241c3b30afa1aea234c3bb0ad106665878453077e0662233c64f06fa192a214c025004e128c21444558b0a159410d866c88871bd42238708819700ac06544358802181a218c139026a29ca09bca15026e27a20f7ca9d03de2a9a217caa11582103c55c43c58d961c7a081c9b11482040c51b43b98d020df4342413f8a7e00040ec813e86fb147c25041d7800207640eb426d84da0f241e8869e84db18c41e28634845709b41154375974a000443442df85be175c615433786ea0cdc1a1837d014e254c092897c86fb0d0c1be8947011625e219bc34312d20d0c19b437d8042102c20483b886d713d427f836b069d0dd61be8374875311f423882b886fb02441a1897886eb0d0c49f436b84de3032164c2c906d3101c2048c448687024c233837500620c9608c810712aa30044b64277880a101c13b42ad880a101c1be427789b210c212fc25f0c3102561d48277075210d404a423d880a101c0fb834308a902561d48405081211c404a847d0479025619283a9055a0da404a809313210da61d48469180e013c020840516e210bc1568325004e25140808493184213fc1b58c0b09ea1014203816d186e0d3c6088993092e120c1d988f711f21b54221844106d1125e2498119129d124e08c895a8907101420388ad1156303c45888a9087e15ec457446988d22f242414491880a101c22384450ddd11b6083846c89070c94083832508db047c4b744698bc20ea2233c093011e250222ec33906cd11264628441118510ee4d18c19133510e61d987f2885f10bc1d44325875210142048c2f131225ec21a84f509de09dc4c385550a8611dc238832509b6073a21bc99f057e266a19dc969066f044c4be42ad880a102413a82ac866b257419d8335066e258219dc9970676258a0b6c033015a05b221ac275180d10c62a98450885f10142048c2e881b254c091893e87e70e5c1d7875a879713d427f8033006e0d3a1dcc03117010ea64c0811f13290df626c8450841b101c204820c82db102c204802102d90dee028816686eb0224049894886db110421f81ce86af0d5c40e821d0fd90d5e111821510a1084e1ab8851042620721b1c36313050dae1b5826b04d226721b5cbb113450d8e4bb842d13110d861b088cd0766249a1b0c3ad074e23aa1afc57107390d5e1ab877886bb11fc23881b286af088410d87ec86a3063c0ba427f84fe07da1a4c04f009a07da18fc58f063d0d0e27a84ef09b21552156c2ad04710d066098974867f0144061431f89ce063c18f433d880a101c198c04f009a1152192c989119e25e211ec2b704790c6642b830584f60c3a17ec1b901722332171c27b16a10b7e1d685d7074e22fa169c0b903710b1610f86768587010401e83708577130c01b8031051e2d1215ac52b0c250a8601e804118690a7601e804106e90a3626184da851714ac1ae4289818a0db40e74285806600dc1a84281814a2e3212dc4ab1685094e0398077093e0172123c48308ea169a119c4a90acd073e0e783a711c108465cd8b2e839f073c0dc420f8436065c105c4bd03e9073e0e78579126d073e1d988e083730a14491820f189e06e4482820f0522249442184f100022c241c2880f01da0edc0e98215041617bc31681ce841f21c41d888c8841b09bc12942078a620f3c2b442038002158423e829d177507ee0cd820c83ef101c202845683eb15ac0fa84df177907d659984dd0ad507c6518812f13c5073e2b784bd0fa106e61cd88c882db016c00b413f8ac231aa07ac4e909c616f430d40a1800207da03dc441048900b618c80f506f90006050802d000204fc050802d0a420eb44754001814200b429088eb0002087441b4001814200b4472845d0a4223ac24885570d9a1b2403d840103c62d5c30e861716aa17a45878c3902da230441b87c501e6066c0dc8ba108da083c266828b051a072c000416d805a02840b6886508ba1484475849100f6141c5ab861d16aa104411785e911ca1f140dc8ba10f1e132c25582df081906e65d08906834f14b4310416d805a) (ReplayFast.packedGroup 6 0xbee17f82fb00ad0dc63a083bf077a0eec39f435b94ca04bc503405580aa01441b843558a620f3c2b6429b86aa15e414d43558f360ecc3c5429b8f220e9c3c542038536080a1a9c50b0b8a104c0a880a08673014c5ba42ef98ea1bf216ec4b5095e1f6a14ac09d035a0174529403b842e00ea010c31b07b2008213ec35b0289090e1d382d283ab1294211417380020754238856680932dc402440e781c61652066c27d062100865ca8b3f031e05cc126853d098a31d4121834b0b760334073829500420b720e4c1c905dd0c7603a807700162e62171c05b01ed091612285ed15f505be10e816e8043008417142038042080a121c02104850bc6010879285b700845ae42d580422ce20edc02103b50b160108944858300845ec42bf8042173a153c02106390a960108604852b008414a40178042005a02bc02100ad0a862b080fa8527036422e41b7836e068407b40c981ae0322143c3b30fdd08262618208850713f4012423d84fa08f207ac4bd01e909260008b8883f300040fc423b8002149211cc0010525089e000880a84130a3c3aa41d7893a13aa0a4c531123904562b0811481ff007c2e340cf90fe025201dc58715fa074c2e4846104110026018803700760b541db8155019e05241ed829705ae130c26280090dce199436980b10972189c2ef83ad01fe1c320b7c0ef03f503fe0df8c430d7a1c1444d86f0801300ec0678149006e00c416a83db02de0a5c16b84c502aa075c004865f0dca03fc37583b30d6503fe36782f10c522d5407f8c430dc503fe21f8b7d045e0ac434886230d65002601d8149006e00c416a83db052e05540048041075a03fc1588227074e1b1a07fc3ab01fd079e0f38700844f313c28f823a83cf0e9435c41d7807600dc018815503ae079c37585110d65079e283856683af00dc018803b02aa075c1d683ab0a0e159c34d41d78a0e313c1d383ad0d8d05be31b83a70c6505260b7814900762be40eb83ab0d1d075e0b7814907220e3c34541bf8a32159a0b7c14900761a4457c86dd072e1aca0a4c03b15f2052436e839b0d65052601d8af9029205bc1c9838f0d8d05be35883a50dbd052601d828f006200dc0aa800900822eac2b340cf80761bb40a48af9019d05263768149075a1c820a4c1bf02de11e40188037007605540a4869d0562131438184c30e221bb401e803f00820fb41f885730e3a2bcc1bb8445158906fe0b78479006200dc01d815502921a7415884c3098a15cc36d87030e221bb401e803f00821c745798377088a0d6c577416f8dda00c401b803b05ae0a3c14b869d07221b820aac46f08e60b5a01dc03b02de0554390416f80760eb4376415580761bb40aa83ab0d39055662181d682930eac376403b82aa052401d862f074618ca0a4c14902aa00ec07fc3a70d1500ee07f8291037e00ec0018009008208ec5e9414982aa079c1de84bb037e156401b8035001200c4020829f05c20a0c11c82a10582289c5128a191296288c2e585cd07be0a9c11382590be218a41998149050e2d2412482db02dd0a86170829f00660a8453f82a9131e26da150c2e1053e04bc4c789c905522ae2136c4ed09e20d3a0f3c1bf02aa0eb435581d707561a1a0ebc0ff0012010414884a7175106fe0df83ad02a906fe0df81d70c8215cc31c41d782aa06fc0eb83bd01fe310c38c857d0e1a0b940f3826d02860fd2136c037006a14c429786d90e02113462641e7806e00cc1a981e707be1b64541833915d1079e01b8033063606d20ebc6ab0ae61a9a0dfc1bf18861aaa0dfc155077a03fc01b8033188606fc18d82a1187906fe2a0803d006e00c402083df0db20ddc1ad8a2882ab055435941b58a6e0d3a0aac2d302aa06d41d88690836b1464627415587661baa07fc3dd02aa09b40df86370d4206d407f8037006604bc54082bf150503fe31b8005000600c401989f7025203fc50341bf837e09b40eb81e7036a00c401983f1144e04bc54141e78c6a0e4c32041d78d3e0e4c35541bf84da15dc2b981bf18861a9c29486a50eea1a8a0dfc1b5006200cc1f88a27150604bc1ca8634836b00dc0188abf142a0afc55d41ab87da2afa0aac6ed019f0e54370404985ea2c6416a8081037d011e027804d08b1011628485111179010e3a383b30eb50096074837480472ffc15c402180420f141be80210df215cc38d85770e1e111c33580470092116c0eb86790046318c3284023804a07240aa8acc8043318c0118021008a06d40f380430042008c0e48573039d010e01081d70046010c2b986748087008c0108043008b15cc32640438042008c022802502aa010a022c37d0ae61bca021c21f1595008e02381e7009200841be854108b614a40eb81b50086008c01280cf008a072463184670c8e19142858447064e2ee40f481eb14a1033e29481e7036a1a0c0138672808b00841be852903ae06d402185f9077219c4013c215064d00860eb80430cee009c0108023004a292c56581eb1591009e02181e70e1210040da40218086079c38481b50802008402181e70e12009c38a80450b6217da022c0cf0086079c38481b5097a13340228442819f010c0f38709091e0b12022c4cd099e10f40d582a50d31009e02181e70e1206d425e857f0dd20d542fb80450dea146c0128027190a109c24380ce86ab010c0da8453050e18f2022c4890d86)))) (q (q (q (ReplayFast.packedGroup 6 0x126c278850309ee246c05781f9019a07f40ef8bf285170a6c19c856117220a2a14dc09d17890a2e0e181b0844305342c14211809e201a0e3c3a504421dc401d877a838714e40d483ed09f106a60008bd0832b121c22881ab076e14740e780b1060e2e7414582dd0c52189c2d4821100f20b3c14d81950386071c0d48403084e273a201c1cf088210b447a8b9b13b10a6e14d879906a508460e78b9d0c4e17542378155080608fc22088f5042223421f6c54f03222f3a145c7b10f820a2c3eb43078162073c444892d0516239212ac939074a23920efc53903be080206ec0e301b9035e06b8a7083af0b742b7415b823e049c1f689ca829b05340d5852502b60f7c24e81d704aa08220adc525060e2c2419083230a060a4424e814d0562320c152806d1892005c0ad81591852024a28bc78d043220d2183c14d0a4a127464181ab01020a4424e82b116fe0f7c261851105ae30bc12ac44b04a90c061d383ab10c5067e11d80b4829b149417b814d052231020a6c5250a560c04183849d05221584611838509a6136428b84f10646019c00b819f029a30dc61989ac8a570bdc1ef45258aee0eac1d38523875a218a0d1c1a30909088610d82210fc9147e0508b0d0a06080c1c544e1844a1dba25bc5290c12151a1f3c5af0f5903d642487d901ea205a198c4e100b612da140cc171876125a115c22b07bd033619880cc831b0a040ec8c6d0a720632115c22b176603dc602806102a90e1e1c58387052e0f7a0d5c3e70355146628f85188a3b14741f783f115bd13e627c853918ee1e0a290c0a7122d06ae29081ab15850f9e1f283e907ce2af2290c3ef07e22bb20acc1590141147e1f283e91565147655983ed1561146655a83ef15c1082e0dc80b905fa12fc415820b1195145e26985168553025415482a31285082e10587bc8a2f135c242451594ba27fc0978a8a8a270254132825913350c9e426881b064e1f72288c49d174d123e57f8b9e86270034189435b874e238a07ac0f50c0107be245820a827706e405c8858826f04ec09b835b026207ba0c2c7a90ed105ee0c2818b02f607f456440f9815a03e2227c31b16110e4e0dc80b90e910e3e4f78a20827703b409d41c9891e07220c1c18703050a0e27b828282c3113c0b0417982f210fc4244205840a1d7c3ac83990e9108161c7874707261d42082c20502090c96192873b07621d42084c10907660e8444744e98b82104a267cab5024a291a222c443076a111427440598132096c02c44bb95122a5c2648a90897312e4089811f152912e655a81071535024e25c8093099e044c51a44b98126133c52044238976108c26484b889c7047c0838970897712ec271450f85c6125a0eac2c5131105860b081d489d7087410c87248137026c59e44e9910221ea021c04307360e843a844e780b603ec61f80f689bb211410a88108213224c1cd8898811f042450b4087811e021a192c3b507661cda086ca1f025e29ea049c125099e04345464091864a25e2047c0930121022e047808a88531374273812b0851139e502812913e5139626584e39392049c5584431941e10c4095812913e10c4613d831086ef0ddc271812b025227aa271ca09026a299a26eca6f142204d454844cf8232047c0838a36871f0e941c7875a8847108c08f81271385108e551811d13a10426211810913f1132e08f84ca899b044c09389ba8977047c08e89d2896311c423e82b088bb12c455b445583b207e220ec41b083a2f5c25d412183b607e2084c1311455041622a845d1592061456d4103820a040c08481211469132e08e8107137d12ee036806f17a512e625c811d023e275a25cc9cf024e2ada25acbd300e51286250811f0232295a258caa309922ac2250cab7024a292224dc46f1911125e24d8497024a049c4d7449b823e046408e89b0892f271c0918a40888b111c22288768113025c044448389560ada233c4890a162fa43ae4461835e2a620f5c1eb147628fc0f48a4083db07b45214443901a317449441ed955207b4550414f97f2053c22142e982b6005a044c089145a035c51f42e5898e1fe417282e888ab117422a427184e216b2218ca03025e29820f7c13313cd023e049808e81b707bc521408b8116023a04bc0db0861022e04b808a88bb06240c08187040a2b4222ac2050305110e2058504840b05dc5fa817a8307060c0c58acc83df28f42648a48805700ac10241eb83de07ac0f68a9e840b00a44f440dd83160812044c0dd01b6034c53440878112282404389c28863037c06a8a2e811f2a942cc8a1a8113023c04489a88117022c5084429825e298a213c3f107de2bba048c08b0122269a149c02b0525108e099812f150d1086099812f1465097e09789b8805f00bc12f420584d60812207c49d09351006252851b084105fe00f85be82fb15841ed417b82fa05fc0c4817b15b105fe0be8ad502fe2b6a0bec17d0316061c56b43f585a6231a082c103023604121bec53b069d043e5068a8d026a29aa084c10b021e26ba081c109020504ee09b837d025204b44fb413782760df409b413b93f6296409d8a94878b027412943bd8002101c29e8bd0877315cc0dc420f8932083a1cbc0a701f10e4623e847705ad09d604e827517950df6095843086ef27f4544812f14b50dd65b98aff040d0bfe29883cf1625063e01a818f00ad) (ReplayFast.packedGroup 6 0x3d4568818115b504562b0847308f20a4462c40f5831205ea06cc4ef09ea155206ac47308f2136a055c5390351028623a847b09b5015e21089e48047008c27784710ace0b7c011847f08fa11c423b81150ae20f7c04a822f00ae02842588c57075102862b8850109fe1014205805f092e0a045e4837b0141015e2b88095045e13bc238856709ea11fc28080570752103c60085830b1a155460481b280af15c428084ef09ea11c42b3833100ae160c2c689731791015e198847f08e206cc0af84770afa31f414d8bc509b6013c0fb402380ae008c055857302d102ae02b80f5004501ae4e6825f1355008e02b802300d60b7c1c4829101c5008e16f806b01da015c01180d501b204840ae8297070a140c27b80ab1235048606a8057004601ac0a48121156a04744ea402380d6015c06a81210046058c0d840239846038c14884ab0046120a06ac05700d603540ae8297070a0c8c0b040d580ae01ac0768067182e0354570832d14a9036606c816983720bf41c980b9079e22a20aec37111e61d841e6889c82b3111c113406b80ae01ac1db80f582b215dc2b981b9017220ac17e83f511521e2407a839282b315cc0dc80b90aee310c1198bd50a0e20ac17e83f5097e230c6298801095e079422381d30c5212dc5aa841303d226643de41498292089410e877c82931e5410c884481b306e405c80d880d701ac16f40eb938e0444546406b81d6158402b806b01c62c24278850309ee0d840a4855501262c9c055c0ab049105261c982d3105622a40a4878880d703ac02b806b07bd053605e809280d70a5c1c58bb301c6140c19184ab054a0b44035801702b2030404940eb80ae03ac0a680ed076e0a841ed838101b20b4c29c81a902b503ae16f80eb029a015c1c180e309560ae424b80a70ac206c424d8163122e12ac115415b982e125a0a6c0eb0243016c1718b7f014e048207ac4af05fd03ae02b806706c203b41db80d5076623c4422875f10221f4c25e837480cf019c1d984dc81c72bac43983b11195037e10b81ee81b3232c415878904360356465882b0b162332033c8cb1056085c400405780ae035428c84b907d20f940898a9280af035402b851901b2049c03340d987d20f9409389ca80af035402b83970a32047c28c84cf07ca049452240d580ae0f6a066c0d9019902be230809d015e3142066c0e314d102c606f80d514ed02be5b682aa80cf27341f789da80af053402b8067188615cc58383a707562154430885b10be21941dd827c815716342c7800102ba0632033c067029a0d841d683a7036e12bc41a878d0ea20bfc459406780ae05342b08067160e08cc2548bd509e20e2c23c8221012602ac054c0c300963162033c14d00ae024c05785830ac2019c1488b0909560ac427884f70642246c59385c30a3d019e02b814d012602bc0558583035602a428f81f3070e0f7c1918067123502ae28e815b09c902a62b080c10186004c008800b015602a4029805100960e2c0c9823700e631942008168815f1584110838b071213c427b886900a6012c19c830f09560b2c15240678ac2147c2c68159164606b40d780bd057e2ff202bc0af00ae019c0a681ab07be0e041c1856116fe075c05880cd189e159c61d828102aa108c1de8c2c819b000460b8281092e2eac0278c36816306ac1ef851d0ae6310c058860b055e05cc0ec83bd1876149c0ca40b18bfe1dfc10f87e880cf015c0d58383015e05345ea8233095215cc62181ab07be305c27984ed0a3a2dfc03381d70a1e02b410081fd18920b5c5b882b101b602c41d389508163200c1d187f480cf11441088c2f098a2cf415882d7178a09cc0d84057829a0884057805708c6139c0584057829a0884057856101ea015c62b8067094e02c619c80cc80af0f7c07a80af0ae6310c0a68561046612a45ea84ed09e6245c60b80ad01d608040fe81b1013a0a6c1798057031e05c425080b1074e20ba058c0b106da0e9c46840af829a068c2c180af0385075e04081c780c2031c24b41c383560e041db851d0ac214e40d4821316ee20b4312851d038e0e9c28b41a3829a068c0e1858300022c940ec8c7718da14e4052815d889a10640ae8b14838715842c185390a36070a0d1c0af029a15842c18539031a075c2c1818d0442246c0d1838484430a4414b83088347305c2b0838301ea019c23a84ad0556125a033c91700ce068a0efc2151049075e2a781c3816a058660b850e81eb0b2c1ef40af829a15842c180af094a146c29c80b501e902be0a680af02c206ac1c184ab05621584241808118aa0f7c1c0858316e20b5c0e18c4881b7049408f80da83872c6c0e141b7875a0d6a0c9c54f0a9a14120b0cbcd060103365e48496815f053405784a50b06146c0b080cd0326029c60b81b7134228720c9c291094a158402b8c23070a0c8c0db89a100b60ba45b7405787be0b2c17982f9122e015c05680ea819b146c2528561053606dc29c80b4815f02bc25580cd02f3029c07ac2e3036d033605784ab052203341c0832309ce06da066c14d0ac202bc2c184ab052203b41c283b707be0b2c1638917090a019c0098011016602b40c98121171614e410080b506a203341b0850705ba075c3128afd09420eb4547817914da2c2c07a843f1031033605882550a5e2ddc1d68326815f05342b0833904422f2414d81b10516)) (q (ReplayFast.packedGroup 6 0x2442488329131a0bba039c513066e025400f89a312ce01cc4cd403180de025411784b1006202ec4c782a88177001c20284070d2e1a54220869280ef00dc019800700ba0f2c00e843b006a101c34b8695015a0d644c64031806200dc1c88095045e12c4003805d133e253415184370d0d01be2bc807707fa025411784b100de0fe403b40ad800e1014203885c80ef16041f18007012a13d423e84ff080a101c22880ad01760fec1c280bf041a0da41648333069a0bd407280bd05f626244d181770686098c19480e100ed02fe05d83fb015a13d427f834b08fa0e140038407080a11442c78335087222cc0ca81d4817b001c202840702e6024406783af073221aa05dc095045e12c40568007080e1014228886d0ae2005415481d5088a033c43c40ad800e101c202845100aa02440ea409f8796001c02e80370066101420386d30de21bec1b6843a812f001c1a44091800e1014203882f000e1014203883880ef025400f89a3129a00a41b3407386520a4a02ac055012901be23e84ff070a21b202ac329065e256a00ec095080a1a3435682310da1001e003806f16a611b419d40078afe11f427f8471037e0b7c1c2807700e601bc13d857f00aa007423881bf05be2be40e284c7012e315c0d2816d066e016c04e8095003e08bc23f8501080a13bc1a28c11011a09642a981f9020a14cc0e880070121025e039801d02da025c4a980d312bd01560398077003a315c037857f058601544ab408d930604644ac407780de15fc04a822f08e201dc5a984b1037e0d7a03bc095045e1404039801d03f212c419880ca80df036418f80d900e601bc0b6807712ca08f203bc07300de0254117805b08fa12d427a84ef0aaa15f419e406f8afe15cc05d405f8926261a00ec163020225a408589528027264c03b40018002003c2c78454802302b4171400d837202e42244009800a00f405e400180de0234004801d00de024c007801107ba07b4006849d188e0bdc00081ad049100360ae831d04a6127c5b5800d009e0134025809d10ae0a9c05e84db03be004c13c84568023113c5d9831b00be263c13c838b017e004410180d5009e013429d8456811b138c4b5811312fd00761ef815d003901be004805b001e03ec07b8005027e0072004c0eb092e029c150806f001e03ec09f80a701ee01840048023013e02341ef405d808200fc0fb4001800200241ee81ed01ea01741a3824b03b5017e18d805e81eb0f740f6820918f5017e584805e813f035c0be809e81af11ec24084750a41032e04a822f1876315c25840bb8ae20b7a050c3a7075a1d4204fc3db05320f7a044c5150112282c09a8a68811304ac09489ec80e724f4206406f89a6135c48b400d801a000c00581a105e1014e52f812f140100462b08571022a31041c584c304a6127463f82a516d9003e007849700e6004405d82e3000a0f6400ec36f0045004600784970022160c03980bb07060f7c00782e3015a007418c809d035d007617180ad0166027c02d858316fe0c6c00e8c3700ea013c5d58c4e803b160c6218bc101160ccc25481b300a60ac425a8857042205c4044820103fa293c07a80cb031a00740f581aa80a730740c84011801e125c03980bb07060f7c008827518ae134c26c84d705c602b400285770ac214fc02981ad052a052c5bc895680a70d74212819e802315dc17180b300a602b4008806f014230da037c2e30166014c056801100de2f14050c04d02e9014e225805280df127c17180ad0166016c2b0806f056214fc1178095016a08ec100841d014102fe04e8571024102ee049800f982e003a058c0bf0162035c555400f801e03aa054c18703022b3a029c23b0a19003e0398015001e2c1c0608c150185003e03980150362003c2c14015814e0b8a007c33f093e15840078407098206a4054400f893e06a44c7800f052e130c152400f87be075c2ed853f001e2e941a7400f8bb600540ba80bb00a6012c00741ed89860f720bac1750a7e08020f4c2cd04a101ce03983da83bf09341be407381f603ac03980fb012501ce16f83dd0aee176c0eb81b10182030c5d280130016014c0258073051e08cc0d98bab163a0d3a0ebc4f109fa13dc27f8b268363030c060804b1861052e269836b05560f12050c0a1189614cc12b84c1029505a60b481df036106be18481af094e09b42b340598566174402c82d8838713b4278834c801f01cc0078250836713b429b82330b0506561d983a1105e22ea075c4cb099a03aa0c6c11f023228c20b8c17103662bbc1328ae2803b2aa421781ed003a20520b8c2670385007655e85431581006e00d801d149903360b8818d032902fe07080cc802b005400880bf04a1070e130826915cd06ce131826b15c906465b8834e82cb06440b241ab83561fe20d8c1690ff906be137830e83570f8c17287fa8247272c0918a448353305c06083231611068e1708796832b0874270418f87ce088c10e87a482e306340b887ea831b087c10a82230f01062624484e883072cd457d41118222047408389bc82232a2c08889c482f7111c2334173888631820b8c21504321dda0b0c21502c105a6111821d0fc5055610e87e681d314d428d8be2811b055407482708073023401c4163820225f20b0c48f0bcd057e5cf8aff0c35057615d898e8293225457f81fa824304541c540f58306) (ReplayFast.packedGroup 6 0x27c1e98043013e0f4c01180c50f960e6c3e140c587a60e840654023813e0f5c1e983b700462e3c315859f018a038c04f83d701e62f0406283d301ce27ec0898a0c81e703ac04f80c5076e0f4c1eb8023171e18ac2cf80e381da039c09e40c587a6031407d80ea818b027c08383b707a60f5c0118b8f0c56167c07180c50282039e03f810881c70f4c08c811f07ae2f0407180e5820e014a071c0f9072e07c2011c09f07a60a1c475809f07a60a1c1d0802281c3048c08c811d1365027e2bc809e81ab035407085790ed103861d9874e81bf047c09e402d805a0c3410340a1814202aa025c04b05350366052845481af160c04fc09f072a035c06f809f0ae6003c070846301b1038606b802281bf15cc010860b01ae03661d5804481af15cc12140d584861d3a00fc01f01cd010626884d5008102465ed83d5052e128c5a182f5056e08d4040822c806b02441c74033936a10844ee8131006500c601880350ed5034e1da83b3008903460e581cd0c3101de0be807707b5033e48780cb8766008a01ecb21034200f410040838a160ad202ec2a100b900fe01f80830eb5030e263819c806f14f40f08036805b0f0c016406d842a2cb200bc06d002d02fe092838e817b015417140bb83860b1c136404590ca1ebc05e804510c215fc05d4045817202f44318045087a111c42d80bf0b261e14107881e817f02e405e88630fe2088c04240bd808a02e42b98861088e310c42d4045808a076440f819b0172131c05e88630ae621842d286290c4e17a40e4878508d6216c30f8352817b02e4257848b043a07d2022c7f10172207c02288610ae6037c43140458172207c2578529008902ee5e688628173217c05c8581001102e62bb8522808b1fc40e98215122a1cda011c8c1017220a402280228173230405c8579001102e62bb88bb0ae622f462188b7088e122428588290aba1abc29480b90ffe074c2d286290c4e2d542f485df086a26142098be10f4e1d74114815305da0bac1b2817e8173111c28584af0a520764124822702a207940bd83eb031101261dd81a7175a2d22022c8bf0f7616042bf820f117622f402287870916169412386290ffe2d54124846b02a2316c45b4023917e0eb400440138092004a001c003004502d60018202807b000c16d401780060b02002c0170007000c00280f7007a00140a640af84de0712046c1370b1e0232056ca951536045c08d8a391382163c04081368157027c3af83b30011027e2b98020805f062c0174021837202e4004c82b0156231c01088010e92233404f882d0c4a2bf400480ad0f1211ac4618447037215cc465816f0f7902b63a488cd0042200404f80ab118e20b43128afd160900263a488cd0042200404f80ab118e20b43148b55095e02bc3c48009119615cc05681b8815f12fc23582491186054461c84131196142c1dc409f879e0f2404f40ad8042200446680ab118e1d242d2862515fa189c0ec84bf06a6230c2358b050f1102ae5f58563043a15f4105409f9152015c45a40218e92008446585730aee23340dc88c70f3a1692010c09f097e172430b84530042233204fc8b5119a0854232409783362c5c2dc8b0a80432d041b988c5112200841aa88a8812b123456340858a1214a42cb406582b2169201dc3bf042e066401d86170c4a2bd2031c06300ca021203bc38100ed0246093811f062d02360468a4713c204e451a408d811a27940958a38811b04cc09689de80cb0194020408381e203cc3994007800e035a000c007000101de00380aa80e7001c0c9406f800e02ba02fc00708c101760038c6e80b3001c1414057800e04fa012c0070049015600380b48097001c1554041800e121201bc0070a0900c60188036807f03c4077883a806f23fc1e18912806b1d5c1e0875a8067015c4da4031879217ca005c58f0186030460b804b00160c8c4378083026d007600e8a13026604c44fa401d950a2b0a009c2f500b1003612e8292801312640cb4007800e02541178405080e102c00e800d007e00d401b805d00120d8c4c486e50dde0d040b3899303cd00260068009001a00f4020801d000e0de402a805f07de1aca006c095045e00c4258800d04f600740038c1f012a004c0198989001a08bc01884b104f60a7c00e800708fa11c4203840912a60de419780d1012225ec19b840f031603fc0f4808c806702541178031096209dc0064013812a08bc01884b1001a09ec00e8007183e004c21e8095045e00c425883a9013a003400e800709ea13fc23f850109f6101423884ef16f2159c0fc82df029e2f1c2b84013801a00740038b7900260b12018c01d0062003400e800706de215c5bc8013131200cc4cf830b06222be42bb839c8067001c04a82a307e204ea009c00704fd003600e8007080a101c009800d074e004c0488577003a001c2038405002600346018091012a08bc019840f075211f427f82df0ae20e140b6836b07bd00ce00e80130063001c2038405001a0e9c1d580ac802707540038095045e004c15684b08027001c156801d000e300c09d82a901c6025c009401d800e13d427f806f006200741fb828505390076003805d006e00cc1f18095080a0f2c039830300ee007421d809f075e08c42ba86f6813f00140018007080a0b5435f84410d6d01ce003805d006e00d4019809509ea11dc04f898b00e6))) (q (q (ReplayFast.packedGroup 6 0x2c0c57b83fb07f2093c04580290376006c054800d023207c2006ca4115662abc535832d001900a600580ed002e062c0b480410c56167c0c7807f01bd009e0058017005200540088081004e0e3a014c029038e002a014c49700160c4c00b85db112e0e3c02880cd178605e2013c1250065002e00580170126176c03080e4801700a40168067002e062c1df8027002e002c01f80ac8053005c024803f00a600a40b483c7015a0f7401183e0805301240298029072a019a014c0170092014c0c583c9007e0e7c021839b015a0e8415e83e305ea03ac04980810bb60ddc214818f07f2047c0e580b1152627ec13380c50051014e02981550215014e1118215029500fe00b80ef01e200fc11187e6809303ac00b804902d2014c03f818e80a7020408f811313f5012600583d5052e2c04018404380a6087410a80fe80630e2c04980590005002e00b800b012500be0698122802f027c0168043005e03540248031002e02143968017042e1cc2024c02f01aa010c04f8031005a1cc40ec801700921d2c2358723041e1c9a024c48b00c9010e3a980318766005a017c57f013d009e031800e802f04ec07a81530a5200bc59981390086189457e8027002e015c08a81d30c360572013c13d006205f400b813b01ea054c2948057022a009c0ae403181da005c080844f007d00be017813a802f04ec00b802f897a057200bc01702ce04ec07a81530a5205c40b68031020e064c57d86290c4e16a42e685e90baa177c0248135027a0c5455681570a92183407180a3047e09045a780c9087a31a42cd815d02d60344017807d05ce06f40e04049809204ec0b38031020e2bec31485b701ea054c2ee802c809300c40c2813d01560f7c00b80ed0746183c080403182fe0124079816701ea054c09d813d06b201b40a680310bd6051431385df01c6020c09a406d827a01240798167027603d40a9852900da189c2b48469076e004c055406d81ea054c1ac813b0a52177c306875d087a035a024c167027603d40a98529094604f4021809101560eec23486270baa177c588860d047e10f43e780cf009202e200bc043027203e43128afd00da03e431385df02ce03d40a981150206005c07a80cf005a027a00bc561027204ec07a81530a520ef4190832302ba05240c8801702fd040e306813c81f304ec07a81530a5222540ae40f5827a15fc1d380aa8083131c09f400980820022057c4c7015d038e5b280088003000400440d78a220022067c4c70301031e2638304808f131c02340b9851a002204bc4c70b6901ee2638b1c80f3131c22c40638afa0022024c2f7001100ee263845a805b1604004c10f00c6033c024874d1062012402b8803005a239401d800917b60ed405c40638092018c3e0857f039e01243a688af11ca14b444a862515fa20c40b7802c80c706240248008802702440094049876600b60b1802d025e012409083d115f204a2024c049005a0f4c0634049823a04bc0248129024e01fc0168057028204840e9806301de066c0af85fb0a520a22031c02d00ae050409780490252049c03f831b029e018c1c680ed0286025a031c56108e611e4148822100c60634513404995f200b60968127009205ac0908531025e0f3c016812900fe17d408e402d80f2049c09084bd025a04bc1e785310ad2189457e862916aa06240a7807b0282047458280ef0c3603d426f824908d605440958c71023600b41cf845f020a105c117825a80f7049c090812d025e0f3c298807a80f304740938121025a04bc1e785310312053c024816b02c217d407d814100f201fc094845501b20f5400a8034809304840968049079e04ba024c12d0a62049c024814100f7058408e404981ae10ac09384bd025a14c4097856d023a18a40778b1302be2d542db80f509be092423580f902a204ac0b981cf08261854024807b082a121c082814f025208bc5a140d7822e14f407181d901ad038e08e8127025a14c40b08140818f053c1d380e280c30204081808101d60184063413f905a2e740e7412382460ec409f4163819e043e1cd83a101c5041e39e83b302c50396072810e81f3076429c80d781b2080200bc4ab16d6005c00240498a16110402440b5898e035a029c045076603e201cc107023e014a014c029007102861bf80b4813f027c0504031813e00c20c9c09f0929033e04f80ce807f027c01f4191813e13aa066c09f0199063e04f818e82d3027c0b4418d813e068a0c5c09f06ad05ce04f81728313027c0db4185813e08120c0c09f030905fe04f832480cf027c033417d813e0fca07ec09f01f905ee04f82de82ef027c4024175813e12ca0b8c09f0c7d05b604f863a82cf027c3ab4163813e1d0a0aec09f0e55056604f888a82a7027c3b4414f813e247a0a6c09f0eb5052e04f883a8283027c40d413f813e23aa09ec09f0ea104ee04f876a8273027c3994135813e1d92097c09f0ecd04b604f88fa8257027c4954129813e2282093c09f0fb9048e04f888c8243027c49c411d813e213208dc09f121d045e04f8932822b027c397410b813e2022084c09f10a5041604f88868203027c39d40ff813e1fda07cc09f104103de04f888281eb027c3cf40f3813e1d8a073c09f10f9038e04f88e281bb027c45940cb813e224a062c09f0d8102f604980bd092d00760ee80dd0039010e04f80428047) (ReplayFast.packedGroup 4 0x96012809901d500a6257817707620ca4195853106b204242b48159048a18a407b8b5501d205d420880e6804b00940698013005e0fec21e801707a60edc007842901fa05dc1d8882d0c4e177c306857f02b1009600983d3014a024a009c01300ae000a009c013001e2cac0084013802e004c09b8035017e0054019401383fe02940fc8002801f0f540098c71160613dc00b8561001e00942c783ff0536026c01a402781f6004200dc31700d604c409989a48023005c030808d016e024a007c4550005003600b808901020442005c53d00b9000e005815b001603ec013838306260a8400b82e3002a004404080030052003402f806f02ca006a006c00b05c602cc15080810022016c00a80fb07060e041898017001a006c039841f047212d405e8433008d00361fd82cb013a003c1ef80af018e06d2001c00b05c602cc15080810022016c00a80fb004e0e0400b80290006315c03880750036013c0268073007601e400784a3028e106c01b4003804e00a4624800d000500a6031802d001d000e013800b05c602cc15080810022005407d838116fe005c00d83fb013a012c007807b171614e405e803d0aa2030c05d80028037128406d81bb08ba1324086400d80160b8c05982a10102004400a80fb07060e041db8b7f002e01cc00783e3005a)) (q (ReplayFast.packedGroup 3 0xacc0054005802e03ac040800d007210a4072802b0b32044c25d83771526025c0c38267003e10c2000c00308aa0004002800702f614e402b80a10061001e00180fb00ae01da002c01700220054053855f0b1e00d2000c00303c6005c05a80210002050c008800705422dfc1898015014e157c2c78005003600ac04380690032309c004801d011d002e009843d07a60edc007802f095e00941c080d3005200cc02d8177076214c40848569048a189c07b85df0c1a05642a7800a805300bc257843d0ac2034c0198177076214c42b486270bbe18340ac854f0a9a01cc014805501c207640604033808a037406581830129) (ReplayFast.packedGroup 1 0x600040028013004d0016000857f005a092422a81e300460fec1fc80d9000a005407d8423012e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16141 : (runProg 6 (evenMask 217) (s16141,get4 s16141 0) p16141).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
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
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h14 h46 h64 h78 h91 h95 h96 h106 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u96 (R u95 (R u91 Z1580 91) 95) 96)
  have u87 := (R u96 (R u95 (R u91 Z1584 91) 95) 96)
  have u79 := (R u96 (R u95 (R u91 Z1585 91) 95) 96)
  have u127 := (R u96 (R u95 (R u91 Z1586 91) 95) 96)
  have u32 := (R u96 Z1606 96)
  have u94 := (R u128 (R u96 (R u95 Z1636 95) 96) 128)
  have u92 := (R u128 (R u96 (R u95 Z1639 95) 96) 128)
  have u88 := (R u128 (R u96 (R u95 Z1641 95) 96) 128)
  have u80 := (R u128 (R u96 (R u95 Z1642 95) 96) 128)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s16141 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5375 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u91 Z1391 91) u92 92),(R Z6922 u94 94),(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,(R u57 (R u53 Z2512 53) 57),Z3835⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z5699,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1871,Z7275,Z1871,Z1871⟩,(R u117 Z2750 117),(R Z4398 u93 93)⟩,⟨⟨(R u14 Z653 14),Z5817,(R u14 Z653 14),(R u14 Z653 14)⟩,Z2068,(R u121 Z2943 121),Z4704⟩,⟨⟨(R u4 Z982 4),(R Z6318 u80 80),(R u4 Z982 4),(R u4 Z982 4)⟩,Z2334,(R u128 (R u96 Z3310 96) 128),(R Z5113 u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5530 u93 93),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1518,(R Z6998 u94 94),Z1518,Z1518⟩,Z2607,Z3880⟩,⟨⟨(R u1 Z395 1),Z5748,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u46 Z1929 46),(R Z7405 u80 80),(R u46 Z1929 46),(R u46 Z1929 46)⟩,(R u117 Z2784 117),Z4528⟩,⟨⟨(R u14 Z669 14),(R Z5849 u127 127),(R u14 Z669 14),(R u14 Z669 14)⟩,(R u121 Z2126 121),(R u121 Z2979 121),(R Z4732 u127 127)⟩,⟨⟨(R u117 Z1059 117),Z6678,(R u117 Z1059 117),(R u117 Z1059 117)⟩,(R u46 (R u14 Z2358 14) 46),Z3488,Z5190⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5568 u93 93),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1770,(R (R Z7072 u80 80) u94 94),Z1770,Z1770⟩,Z2668,(R Z4116 u79 79)⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z5767 u106 106) u127 127),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z2001,(R Z7477 u80 80),Z2001,Z2001⟩,(R u117 Z2833 117),(R Z4581 u106 106)⟩,⟨⟨(R Z731 u31 31),(R Z5982 u88 88),(R Z731 u31 31),(R Z731 u31 31)⟩,Z2214,Z3052,(R Z5005 u79 79)⟩,⟨⟨Z1152,Z6776,Z1152,Z1152⟩,Z2413,Z3620,(R (R Z5273 u87 87) u106 106)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z5669 u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u4 Z1831 4),Z7180,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2725 53),(R Z4230 u87 87)⟩,⟨⟨(R u4 Z564 4),(R Z5783 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z2032,(R Z7760 u94 94),Z2032,Z2032⟩,(R u57 Z2920 57),(R Z4648 u127 127)⟩,⟨⟨Z903,Z6206,Z903,Z903⟩,Z2258,(R u121 (R u117 Z3148 117) 121),(R (R Z5041 u79 79) u127 127)⟩,⟨⟨(R u121 (R u91 Z1277 91) 121),(R Z6886 u80 80),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R (R Z2453 u79 79) u127 127),Z3758,(R (R Z5312 u87 87) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5395,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1469 u31 31),(R (R Z6934 u80 80) u88 88),(R Z1469 u31 31),(R Z1469 u31 31)⟩,(R u121 (R u117 Z2550 117) 121),Z3858⟩,⟨⟨(R u4 Z339 4),(R Z5704 u127 127),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u53 Z1885 53),(R (R Z7295 u80 80) u88 88),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u53 Z2754 53),(R Z4474 u106 106)⟩,⟨⟨(R u14 Z657 14),(R Z5822 u127 127),(R u14 Z657 14),(R u14 Z657 14)⟩,Z2077,(R u57 Z2947 57),Z4714⟩,⟨⟨(R u4 Z989 4),(R Z6342 u80 80),(R u4 Z989 4),(R u4 Z989 4)⟩,(R Z2345 u110 110),Z3337,(R Z5150 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5543 u93 93) u106 106),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u1 Z1668 1),Z7028,(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2611,Z3884⟩,⟨⟨(R u65 Z421 65),(R Z5754 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u46 Z1942 46),(R (R Z7438 u80 80) u92 92),(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R u117 Z2788 117),Z4546⟩,⟨⟨Z706,Z5855,Z706,Z706⟩,(R u46 Z2147 46),(R u57 Z3000 57),(R (R Z4929 u79 79) u87 87)⟩,⟨⟨Z1090,(R Z6719 u88 88),Z1090,Z1090⟩,(R u46 Z2362 46),Z3540,(R Z5206 u87 87)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5575 u93 93),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1789,(R Z7080 u80 80),Z1789,Z1789⟩,Z2679,(R Z4150 u106 106)⟩,⟨⟨(R Z514 u27 27),(R Z5771 u106 106),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z2010,(R (R Z7501 u88 88) u92 92),Z2010,Z2010⟩,Z2878,(R (R Z4585 u106 106) u127 127)⟩,⟨⟨(R u1 Z823 1),(R Z6054 u88 88),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2232,(R Z3075 u64 64),(R (R Z5014 u79 79) u106 106)⟩,⟨⟨Z1186,(R Z6787 u80 80),Z1186,Z1186⟩,Z2417,Z3651,(R Z5287 u87 87)⟩⟩,⟨⟨⟨(R u65 Z219 65),Z5680,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u4 Z1837 4),(R (R Z7191 u80 80) u92 92),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2732 53),(R Z4246 u87 87)⟩,⟨⟨(R u68 Z587 68),(R (R Z5787 u106 106) u127 127),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z2044,Z7820,Z2044,Z2044⟩,(R u57 Z2928 57),Z4666⟩,⟨⟨Z914,(R Z6234 u80 80),Z914,Z914⟩,Z2267,(R Z3232 u64 64),(R Z5054 u79 79)⟩,⟨⟨Z1299,(R Z6902 u80 80),Z1299,Z1299⟩,(R u46 Z2458 46),Z3778,(R Z5336 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5401,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1473 u31 31),(R Z6940 u80 80),(R Z1473 u31 31),(R Z1473 u31 31)⟩,Z2581,Z3862⟩,⟨⟨(R u4 Z346 4),(R Z5710 u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u117 Z1905 117),(R Z7301 u80 80),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u53 Z2758 53),Z4488⟩,⟨⟨(R u46 (R u14 Z661 14) 46),Z5835,(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,Z2082,(R u57 Z2952 57),(R Z4720 u127 127)⟩,⟨⟨(R u68 Z1012 68),(R Z6470 u88 88),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R u46 Z2350 46),Z3353,Z5172⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5547 u93 93) u106 106),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1729,(R Z7043 u94 94),Z1729,Z1729⟩,Z2635,(R Z4080 u79 79)⟩,⟨⟨(R u65 Z428 65),(R Z5758 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1971 u110 110),(R (R Z7447 u80 80) u94 94),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u53 Z2809 53),(R Z4560 u106 106)⟩,⟨⟨Z712,(R Z5862 u127 127),Z712,Z712⟩,Z2160,(R u57 Z3011 57),(R (R (R Z4969 u79 79) u93 93) u106 106)⟩,⟨⟨(R (R Z1123 u88 88) u94 94),(R Z6738 u94 94),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,(R u46 (R u14 Z2366 14) 46),Z3568,(R Z5254 u87 87)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5586 u93 93) u127 127),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1814,Z7093,Z1814,Z1814⟩,Z2713,(R Z4186 u127 127)⟩,⟨⟨Z546,(R Z5775 u106 106),Z546,Z546⟩,⟨Z2023,(R Z7520 u92 92),Z2023,Z2023⟩,(R u128 Z2890 128),Z4600⟩,⟨⟨Z864,Z6106,Z864,Z864⟩,Z2241,(R u128 Z3090 128),(R (R Z5019 u79 79) u106 106)⟩,⟨⟨(R Z1208 u32 32),(R (R Z6819 u88 88) u94 94),(R Z1208 u32 32),(R Z1208 u32 32)⟩,Z2421,Z3696,(R Z5295 u87 87)⟩⟩,⟨⟨⟨(R Z275 u78 78),Z5690,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u68 Z1853 68),(R Z7197 u80 80),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2738 117),Z4290⟩,⟨⟨(R u14 Z603 14),Z5800,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z2055,Z7840,Z2055,Z2055⟩,(R u121 Z2933 121),Z4680⟩,⟨⟨(R u91 Z952 91),(R Z6256 u94 94),(R u91 Z952 91),(R u91 Z952 91)⟩,(R Z2290 u106 106),(R Z3237 u31 31),(R Z5078 u106 106)⟩,⟨⟨Z1313,Z6909,Z1313,Z1313⟩,(R u46 Z2469 46),Z3803,(R Z5353 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z5410,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u14 Z1508 14),Z6965,(R u14 Z1508 14),(R u14 Z1508 14)⟩,Z2599,Z3874⟩,⟨⟨(R u68 Z361 68),Z5730,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u117 Z1913 117),(R (R Z7333 u88 88) u94 94),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u53 Z2762 53),Z4506⟩,⟨⟨(R u46 (R u14 Z665 14) 46),(R Z5842 u127 127),(R u46 (R u14 Z665 14) 46),(R u46 (R u14 Z665 14) 46)⟩,(R u57 Z2095 57),(R u121 Z2973 121),Z4724⟩,⟨⟨(R u53 Z1036 53),Z6642,(R u53 Z1036 53),(R u53 Z1036 53)⟩,(R u46 Z2354 46),Z3422,Z5179⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5552 u93 93),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1761,Z7065,Z1761,Z1761⟩,Z2663,(R Z4112 u79 79)⟩,⟨⟨(R u14 Z459 14),(R Z5763 u106 106),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R Z1975 u110 110),(R Z7462 u80 80),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u53 Z2819 53),(R Z4572 u106 106)⟩,⟨⟨Z720,(R Z5871 u127 127),Z720,Z720⟩,Z2198,(R u121 (R u91 Z3029 91) 121),(R Z4993 u79 79)⟩,⟨⟨(R Z1127 u94 94),Z6761,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2404,Z3591,(R (R Z5268 u87 87) u106 106)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5665 u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u4 Z1822 4),(R Z7173 u80 80),(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2717,(R (R Z4214 u87 87) u106 106)⟩,⟨⟨(R u4 Z555 4),(R Z5779 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z2027,(R Z7586 u92 92),Z2027,Z2027⟩,(R u128 Z2902 128),Z4616⟩,⟨⟨Z895,Z6142,Z895,Z895⟩,Z2245,(R u57 (R u53 Z3116 53) 57),(R Z5029 u79 79)⟩,⟨⟨(R u121 (R u91 Z1265 91) 121),Z6864,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,Z2438,Z3735,(R Z5301 u87 87)⟩⟩,⟨⟨⟨Z281,Z5694,Z281,Z281⟩,⟨(R u68 Z1860 68),(R Z7245 u92 92),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2744 117),(R Z4310 u127 127)⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z5809,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,Z2060,(R u121 Z2938 121),(R Z4690 u127 127)⟩,⟨⟨(R u4 Z973 4),(R (R Z6302 u80 80) u88 88),(R u4 Z973 4),(R u4 Z973 4)⟩,(R Z2294 u106 106),(R u128 (R u96 Z3306 96) 128),(R Z5087 u127 127)⟩,⟨⟨(R (R Z1337 u92 92) u94 94),Z6915,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,(R u128 Z2486 128),Z3827,Z5366⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z5378 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1415 u27 27) u32 32),Z6924,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,(R u57 (R u53 Z2518 53) 57),Z3837⟩,⟨⟨(R Z329 u79 79),Z5700,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u53 Z1874 53),Z7280,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2751 117),(R Z4406 u93 93)⟩,⟨⟨(R u14 Z654 14),Z5819,(R u14 Z654 14),(R u14 Z654 14)⟩,Z2070,(R u121 Z2944 121),(R Z4708 u127 127)⟩,⟨⟨(R u4 Z984 4),(R Z6322 u80 80),(R u4 Z984 4),(R u4 Z984 4)⟩,Z2336,(R u128 (R Z3311 u127 127) 128),(R (R Z5114 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5532 u93 93) u106 106),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u14 Z1519 14),Z7010,(R u14 Z1519 14),(R u14 Z1519 14)⟩,Z2608,Z3881⟩,⟨⟨(R u1 Z398 1),Z5750,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u46 Z1935 46),(R (R (R Z7424 u80 80) u88 88) u94 94),(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u117 Z2785 117),Z4532⟩,⟨⟨(R u46 (R u14 Z670 14) 46),Z5850,(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,(R u121 Z2128 121),(R u121 Z2981 121),(R (R Z4911 u79 79) u106 106)⟩,⟨⟨(R (R Z1070 u87 87) u93 93),Z6682,(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,(R u46 Z2359 46),Z3489,(R Z5192 u127 127)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5569 u93 93),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1776,(R Z7076 u80 80),Z1776,Z1776⟩,Z2670,(R Z4122 u87 87)⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z5768 u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z2002,(R Z7480 u80 80),Z2002,Z2002⟩,(R u117 Z2835 117),(R Z4582 u106 106)⟩,⟨⟨(R u14 Z762 14),Z6006,(R u14 Z762 14),(R u14 Z762 14)⟩,Z2215,Z3072,(R Z5010 u79 79)⟩,⟨⟨(R Z1153 u31 31),(R (R Z6781 u80 80) u88 88),(R Z1153 u31 31),(R Z1153 u31 31)⟩,Z2414,Z3633,(R (R Z5275 u87 87) u106 106)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z5670 u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u4 Z1833 4),Z7182,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2726 53),(R Z4238 u87 87)⟩,⟨⟨(R u4 Z566 4),(R Z5784 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z2033,Z7803,Z2033,Z2033⟩,(R u57 Z2921 57),Z4652⟩,⟨⟨Z908,Z6214,Z908,Z908⟩,Z2259,Z3158,(R Z5045 u79 79)⟩,⟨⟨Z1288,(R Z6891 u94 94),Z1288,Z1288⟩,Z2454,Z3763,(R Z5329 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5397,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1470 u31 31),(R (R Z6935 u80 80) u92 92),(R Z1470 u31 31),(R Z1470 u31 31)⟩,(R u121 (R u117 Z2551 117) 121),Z3859⟩,⟨⟨(R u4 Z340 4),Z5705,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u53 Z1888 53),(R (R Z7296 u80 80) u92 92),(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u53 Z2755 53),(R Z4476 u106 106)⟩,⟨⟨(R u14 Z658 14),Z5826,(R u14 Z658 14),(R u14 Z658 14)⟩,Z2078,(R u57 Z2948 57),Z4715⟩,⟨⟨(R u4 Z990 4),(R Z6402 u88 88),(R u4 Z990 4),(R u4 Z990 4)⟩,(R Z2346 u110 110),Z3341,(R Z5151 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5544 u93 93) u106 106),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u65 Z1689 65),Z7034,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2613,Z3885⟩,⟨⟨(R u65 Z422 65),(R Z5755 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1954,(R (R Z7439 u80 80) u92 92),Z1954,Z1954⟩,(R u117 Z2789 117),Z4548⟩,⟨⟨Z707,Z5858,Z707,Z707⟩,(R u46 Z2148 46),(R u57 Z3001 57),(R (R Z4935 u79 79) u87 87)⟩,⟨⟨Z1098,Z6728,Z1098,Z1098⟩,(R u46 (R u14 Z2363 14) 46),Z3548,(R (R (R Z5225 u87 87) u93 93) u106 106)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5579 u93 93),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1802,(R Z7083 u88 88),Z1802,Z1802⟩,Z2693,Z4166⟩,⟨⟨(R Z517 u27 27),(R Z5772 u106 106),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z2011,(R (R Z7502 u88 88) u94 94),Z2011,Z2011⟩,(R Z2880 u64 64),(R (R Z4586 u106 106) u127 127)⟩,⟨⟨(R u65 Z840 65),Z6077,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2236,Z3076,(R (R Z5015 u79 79) u106 106)⟩,⟨⟨Z1189,(R Z6788 u80 80),Z1189,Z1189⟩,Z2418,Z3682,(R Z5290 u87 87)⟩⟩,⟨⟨⟨Z225,Z5681,Z225,Z225⟩,⟨(R u4 Z1838 4),(R (R Z7192 u80 80) u94 94),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2735 53),(R (R Z4250 u87 87) u127 127)⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R (R Z5788 u106 106) u127 127),(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨Z2047,Z7824,Z2047,Z2047⟩,(R u57 Z2929 57),Z4668⟩,⟨⟨Z917,(R Z6236 u80 80),Z917,Z917⟩,Z2273,(R (R Z3233 u31 31) u64 64),(R (R Z5056 u79 79) u127 127)⟩,⟨⟨Z1300,(R Z6905 u88 88),Z1300,Z1300⟩,Z2459,Z3780,(R Z5338 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5402 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1505,(R Z6941 u80 80),Z1505,Z1505⟩,Z2582,Z3866⟩,⟨⟨(R u4 Z351 4),(R Z5715 u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u117 Z1907 117),(R Z7302 u80 80),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2759 53),Z4492⟩,⟨⟨(R u46 (R u14 Z662 14) 46),(R Z5837 u127 127),(R u46 (R u14 Z662 14) 46),(R u46 (R u14 Z662 14) 46)⟩,Z2083,(R u57 Z2953 57),Z4721⟩,⟨⟨Z1023,(R Z6486 u88 88),Z1023,Z1023⟩,(R u46 Z2351 46),Z3355,Z5174⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5548 u93 93) u106 106),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1734,Z7050,Z1734,Z1734⟩,Z2644,(R (R Z4084 u79 79) u106 106)⟩,⟨⟨(R u65 Z430 65),(R Z5759 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1972 u110 110),(R (R Z7448 u80 80) u94 94),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u53 Z2810 53),(R Z4564 u106 106)⟩,⟨⟨Z714,Z5864,Z714,Z714⟩,Z2189,(R u57 Z3013 57),(R (R Z4977 u79 79) u93 93)⟩,⟨⟨(R (R Z1124 u88 88) u94 94),Z6743,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,(R u46 (R u14 Z2367 14) 46),Z3585,(R Z5256 u87 87)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5661,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1815,(R (R Z7108 u88 88) u94 94),Z1815,Z1815⟩,Z2714,(R Z4190 u87 87)⟩,⟨⟨(R u4 Z548 4),(R Z5776 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z2024,Z7544,Z2024,Z2024⟩,(R u128 Z2893 128),Z4608⟩,⟨⟨Z879,(R Z6110 u80 80),Z879,Z879⟩,Z2242,(R u128 Z3095 128),(R (R (R Z5020 u79 79) u106 106) u127 127)⟩,⟨⟨(R u57 Z1242 57),(R Z6842 u94 94),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2428,Z3710,(R Z5296 u87 87)⟩⟩,⟨⟨⟨(R Z276 u78 78),Z5691,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u68 Z1854 68),(R Z7199 u80 80),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2740 117),Z4298⟩,⟨⟨(R u14 Z609 14),(R Z5801 u127 127),(R u14 Z609 14),(R u14 Z609 14)⟩,Z2057,(R u121 Z2934 121),Z4682⟩,⟨⟨(R u91 Z958 91),Z6286,(R u91 Z958 91),(R u91 Z958 91)⟩,(R Z2291 u106 106),(R u128 (R u96 Z3303 96) 128),Z5081⟩,⟨⟨Z1322,Z6911,Z1322,Z1322⟩,Z2472,Z3806,Z5356⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z5413,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1509,(R Z6976 u88 88),Z1509,Z1509⟩,Z2600,Z3875⟩,⟨⟨(R u68 Z367 68),Z5736,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u117 Z1914 117),(R Z7359 u94 94),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2780 117),Z4508⟩,⟨⟨(R u14 Z666 14),Z5843,(R u14 Z666 14),(R u14 Z666 14)⟩,(R u121 Z2121 121),(R u121 Z2974 121),(R Z4726 u127 127)⟩,⟨⟨(R u53 Z1038 53),Z6646,(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u46 (R u14 Z2355 14) 46),Z3427,Z5181⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5564 u93 93),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1762 u106 106),(R Z7068 u80 80),(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2665,(R Z4113 u79 79)⟩,⟨⟨(R Z487 u78 78),(R Z5764 u106 106),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1976 u110 110),(R Z7471 u80 80),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u53 Z2820 53),(R Z4574 u106 106)⟩,⟨⟨Z723,(R Z5872 u127 127),Z723,Z723⟩,Z2207,(R u121 Z3039 121),(R Z5000 u79 79)⟩,⟨⟨(R (R Z1128 u88 88) u94 94),(R Z6764 u80 80),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,Z2407,Z3594,(R (R Z5269 u87 87) u106 106)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z5666 u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u4 Z1825 4),(R Z7176 u88 88),(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2718,(R Z4222 u87 87)⟩,⟨⟨(R u4 Z557 4),(R Z5780 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z2028,(R (R Z7641 u88 88) u92 92),Z2028,Z2028⟩,(R Z2908 u88 88),(R Z4620 u127 127)⟩,⟨⟨Z897,Z6150,Z897,Z897⟩,Z2248,(R u57 (R u53 Z3122 53) 57),(R Z5034 u79 79)⟩,⟨⟨(R u121 Z1270 121),Z6875,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2450 u79 79) u127 127),Z3739,(R Z5303 u87 87)⟩⟩,⟨⟨⟨Z289,Z5695,Z289,Z289⟩,⟨(R u68 Z1862 68),(R Z7251 u94 94),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2745 117),(R Z4374 u93 93)⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u93 93),Z5812,(R (R (R Z648 u78 78) u79 79) u93 93),(R (R (R Z648 u78 78) u79 79) u93 93)⟩,Z2061,(R u121 Z2939 121),Z4696⟩,⟨⟨(R u4 Z976 4),(R (R Z6306 u80 80) u92 92),(R u4 Z976 4),(R u4 Z976 4)⟩,(R u46 Z2297 46),(R u128 Z3307 128),(R (R Z5105 u93 93) u106 106)⟩,⟨⟨(R Z1339 u94 94),(R Z6917 u80 80),(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u128 Z2488 128),Z3829,Z5369⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z5383,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1418 u27 27),Z6926,(R Z1418 u27 27),(R Z1418 u27 27)⟩,(R u121 (R u117 Z2538 117) 121),Z3841⟩,⟨⟨(R (R Z333 u79 79) u87 87),Z5702,(R (R Z333 u79 79) u87 87),(R (R Z333 u79 79) u87 87)⟩,⟨(R u53 Z1877 53),Z7284,(R u53 Z1877 53),(R u53 Z1877 53)⟩,(R u117 Z2752 117),(R Z4414 u93 93)⟩,⟨⟨(R u14 Z655 14),Z5820,(R u14 Z655 14),(R u14 Z655 14)⟩,Z2071,(R u121 Z2945 121),Z4712⟩,⟨⟨(R u4 Z986 4),(R Z6326 u80 80),(R u4 Z986 4),(R u4 Z986 4)⟩,(R Z2342 u110 110),Z3317,(R Z5128 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5540 u93 93),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u14 Z1520 14),Z7016,(R u14 Z1520 14),(R u14 Z1520 14)⟩,Z2609,Z3882⟩,⟨⟨(R u65 Z415 65),(R Z5752 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u46 Z1939 46),(R (R Z7428 u80 80) u88 88),(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R u117 Z2786 117),Z4540⟩,⟨⟨(R u46 (R u14 Z671 14) 46),(R Z5851 u127 127),(R u46 (R u14 Z671 14) 46),(R u46 (R u14 Z671 14) 46)⟩,Z2138,(R Z2998 u106 106),(R Z4919 u79 79)⟩,⟨⟨Z1076,Z6714,Z1076,Z1076⟩,(R u46 Z2360 46),Z3506,(R (R Z5194 u87 87) u93 93)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5570 u93 93),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1782,(R Z7077 u80 80),Z1782,Z1782⟩,Z2671,Z4126⟩,⟨⟨Z493,(R Z5769 u106 106),Z493,Z493⟩,⟨Z2003,(R Z7481 u80 80),Z2003,Z2003⟩,(R u117 Z2844 117),(R Z4583 u106 106)⟩,⟨⟨Z767,Z6022,Z767,Z767⟩,Z2220,(R Z3073 u64 64),(R (R Z5012 u79 79) u106 106)⟩,⟨⟨(R Z1154 u31 31),(R (R Z6782 u80 80) u92 92),(R Z1154 u31 31),(R Z1154 u31 31)⟩,Z2415,Z3641,(R (R (R Z5276 u87 87) u106 106) u127 127)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z5671 u106 106) u127 127),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u4 Z1834 4),Z7185,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2728 53),(R Z4240 u87 87)⟩,⟨⟨(R u68 Z574 68),(R (R Z5785 u106 106) u127 127),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z2038,Z7806,Z2038,Z2038⟩,(R u57 Z2922 57),Z4656⟩,⟨⟨Z911,Z6222,Z911,Z911⟩,Z2261,(R Z3180 u64 64),(R Z5049 u79 79)⟩,⟨⟨Z1290,Z6898,Z1290,Z1290⟩,(R u46 Z2455 46),Z3775,(R (R Z5330 u93 93) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5399,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1471 u31 31),(R (R Z6936 u80 80) u94 94),(R Z1471 u31 31),(R Z1471 u31 31)⟩,Z2560,Z3860⟩,⟨⟨(R u4 Z341 4),(R Z5707 u127 127),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u53 Z1891 53),(R (R Z7297 u80 80) u94 94),(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u53 Z2756 53),Z4480⟩,⟨⟨(R u46 (R u14 Z659 14) 46),Z5830,(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,Z2080,(R u57 Z2949 57),Z4716⟩,⟨⟨(R u68 Z999 68),Z6430,(R u68 Z999 68),(R u68 Z999 68)⟩,Z2347,Z3351,(R Z5155 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5545 u93 93) u106 106),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u65 Z1698 65),(R Z7038 u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2623,Z3886⟩,⟨⟨(R u65 Z424 65),(R Z5756 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1963,(R (R Z7441 u80 80) u92 92),Z1963,Z1963⟩,Z2805,(R Z4556 u106 106)⟩,⟨⟨Z709,(R Z5859 u127 127),Z709,Z709⟩,(R u46 Z2149 46),(R u57 Z3002 57),(R (R Z4942 u79 79) u106 106)⟩,⟨⟨Z1108,Z6732,Z1108,Z1108⟩,(R u46 (R u14 Z2364 14) 46),Z3550,(R (R Z5233 u87 87) u93 93)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5582 u93 93),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1808,(R Z7085 u94 94),Z1808,Z1808⟩,Z2694,Z4178⟩,⟨⟨(R u91 Z535 91),(R (R Z5773 u106 106) u127 127),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z2014,(R Z7510 u88 88),Z2014,Z2014⟩,(R Z2881 u64 64),(R (R Z4587 u106 106) u127 127)⟩,⟨⟨(R u65 Z843 65),Z6094,(R u65 Z843 65),(R u65 Z843 65)⟩,Z2238,(R u128 Z3083 128),(R (R Z5017 u79 79) u106 106)⟩,⟨⟨Z1192,(R Z6790 u80 80),Z1192,Z1192⟩,Z2419,Z3684,(R Z5292 u87 87)⟩⟩,⟨⟨⟨Z264,Z5685,Z264,Z264⟩,⟨(R u68 Z1848 68),(R Z7194 u80 80),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2736 53),(R Z4258 u93 93)⟩,⟨⟨Z599,Z5794,Z599,Z599⟩,⟨Z2050,Z7834,Z2050,Z2050⟩,(R u121 Z2930 121),(R Z4672 u127 127)⟩,⟨⟨Z924,(R Z6246 u88 88),Z924,Z924⟩,Z2274,(R (R Z3234 u31 31) u64 64),(R Z5071 u87 87)⟩,⟨⟨Z1302,(R Z6906 u92 92),Z1302,Z1302⟩,(R u46 Z2465 46),Z3787,(R (R Z5339 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5405,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u14 Z1506 14),(R Z6943 u80 80),(R u14 Z1506 14),(R u14 Z1506 14)⟩,Z2584,Z3868⟩,⟨⟨(R u4 Z352 4),Z5718,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u117 Z1909 117),(R Z7304 u80 80),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u53 Z2760 53),Z4496⟩,⟨⟨(R u14 Z663 14),Z5839,(R u14 Z663 14),(R u14 Z663 14)⟩,(R u57 Z2086 57),(R u57 Z2954 57),Z4722⟩,⟨⟨(R u53 Z1027 53),(R Z6538 u94 94),(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u46 (R u14 Z2352 14) 46),Z3357,Z5176⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5549 u93 93) u106 106),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1750,(R Z7053 u80 80),Z1750,Z1750⟩,Z2660,(R Z4092 u79 79)⟩,⟨⟨(R u65 Z431 65),(R Z5761 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1973,(R (R Z7450 u80 80) u94 94),Z1973,Z1973⟩,(R u53 Z2817 53),(R Z4566 u106 106)⟩,⟨⟨Z716,Z5866,Z716,Z716⟩,Z2194,(R u121 Z3027 121),(R Z4991 u79 79)⟩,⟨⟨(R Z1125 u88 88),(R Z6749 u80 80),(R Z1125 u88 88),(R Z1125 u88 88)⟩,(R u46 (R u14 Z2368 14) 46),Z3586,(R (R Z5258 u87 87) u106 106)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5663 u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1816,(R Z7134 u94 94),Z1816,Z1816⟩,Z2715,(R (R Z4198 u87 87) u93 93)⟩,⟨⟨(R u4 Z551 4),(R Z5777 u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z2025,(R (R Z7567 u88 88) u92 92),Z2025,Z2025⟩,(R u128 Z2896 128),Z4613⟩,⟨⟨Z882,(R Z6122 u88 88),Z882,Z882⟩,Z2243,(R Z3102 u92 92),(R Z5022 u79 79)⟩,⟨⟨(R u57 Z1253 57),(R Z6845 u94 94),(R u57 Z1253 57),(R u57 Z1253 57)⟩,Z2429,Z3719,(R (R Z5297 u87 87) u127 127)⟩⟩,⟨⟨⟨(R Z279 u78 78),(R Z5692 u127 127),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u68 Z1857 68),(R Z7200 u80 80),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2741 117),Z4302⟩,⟨⟨Z615,Z5803,Z615,Z615⟩,Z2058,(R u121 Z2936 121),Z4686⟩,⟨⟨(R Z966 u87 87),(R Z6294 u80 80),(R Z966 u87 87),(R Z966 u87 87)⟩,(R Z2292 u106 106),(R u128 Z3304 128),Z5084⟩,⟨⟨(R (R Z1335 u92 92) u94 94),Z6912,(R (R Z1335 u92 92) u94 94),(R (R Z1335 u92 92) u94 94)⟩,(R Z2479 u64 64),Z3823,Z5359⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5417 u127 127),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u14 Z1510 14),(R Z6989 u92 92),(R u14 Z1510 14),(R u14 Z1510 14)⟩,Z2601,Z3877⟩,⟨⟨(R u68 Z373 68),(R Z5737 u127 127),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u117 Z1917 117),(R (R Z7400 u80 80) u92 92),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u117 Z2782 117),(R Z4512 u127 127)⟩,⟨⟨(R u46 (R u14 Z667 14) 46),Z5845,(R u46 (R u14 Z667 14) 46),(R u46 (R u14 Z667 14) 46)⟩,(R u121 Z2123 121),(R u121 Z2976 121),(R Z4728 u127 127)⟩,⟨⟨(R u53 Z1039 53),Z6654,(R u53 Z1039 53),(R u53 Z1039 53)⟩,(R u46 Z2356 46),Z3462,Z5183⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5566 u93 93),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1763 u106 106),(R (R Z7070 u80 80) u88 88),(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2666,(R Z4114 u79 79)⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z5765 u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1977,(R Z7474 u80 80),Z1977,Z1977⟩,(R u53 Z2821 53),(R Z4576 u106 106)⟩,⟨⟨(R Z729 u31 31),Z5958,(R Z729 u31 31),(R Z729 u31 31)⟩,Z2210,(R u121 (R u91 Z3040 91) 121),(R (R Z5002 u79 79) u106 106)⟩,⟨⟨Z1132,(R Z6768 u92 92),Z1132,Z1132⟩,Z2409,Z3596,(R (R Z5270 u87 87) u106 106)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z5667 u106 106),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u4 Z1827 4),(R Z7177 u92 92),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2721 53),(R Z4224 u87 87)⟩,⟨⟨(R u4 Z560 4),(R Z5781 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z2029,(R Z7662 u88 88),Z2029,Z2029⟩,(R u57 Z2914 57),Z4624⟩,⟨⟨Z899,Z6162,Z899,Z899⟩,Z2254,(R u57 (R u53 Z3123 53) 57),(R Z5036 u79 79)⟩,⟨⟨(R u121 Z1271 121),Z6884,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2451 u79 79) u127 127),Z3741,(R Z5308 u87 87)⟩⟩,⟨⟨⟨Z291,Z5696,Z291,Z291⟩,⟨(R u68 Z1863 68),(R Z7254 u94 94),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2747 117),(R (R Z4382 u93 93) u106 106)⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u93 93),Z5814,(R (R (R Z649 u78 78) u79 79) u93 93),(R (R (R Z649 u78 78) u79 79) u93 93)⟩,Z2064,(R u121 Z2940 121),Z4700⟩,⟨⟨(R u4 Z978 4),(R (R Z6310 u80 80) u94 94),(R u4 Z978 4),(R u4 Z978 4)⟩,Z2321,(R u128 (R u96 Z3308 96) 128),(R Z5108 u93 93)⟩,⟨⟨(R (R Z1340 u92 92) u94 94),(R Z6920 u88 88),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,(R u128 Z2497 128),Z3830,Z5371⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z5390,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1452,Z6929,Z1452,Z1452⟩,(R u121 (R u117 Z2544 117) 121),Z3854⟩,⟨⟨(R u4 Z335 4),Z5703,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u53 Z1881 53),Z7290,(R u53 Z1881 53),(R u53 Z1881 53)⟩,Z2753,Z4472⟩,⟨⟨(R u46 (R u14 Z656 14) 46),Z5821,(R u46 (R u14 Z656 14) 46),(R u46 (R u14 Z656 14) 46)⟩,Z2072,Z2946,Z4713⟩,⟨⟨(R u4 Z987 4),(R Z6330 u80 80),(R u4 Z987 4),(R u4 Z987 4)⟩,(R Z2344 u110 110),Z3331,(R Z5149 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5542 u93 93) u106 106),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u1 Z1663 1),Z7024,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2610,Z3883⟩,⟨⟨(R u65 Z418 65),(R Z5753 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u46 Z1941 46),(R (R (R Z7434 u80 80) u92 92) u94 94),(R u46 Z1941 46),(R u46 Z1941 46)⟩,(R u117 Z2787 117),Z4544⟩,⟨⟨(R u46 (R u14 Z672 14) 46),(R Z5852 u127 127),(R u46 (R u14 Z672 14) 46),(R u46 (R u14 Z672 14) 46)⟩,Z2145,Z2999,(R (R (R Z4927 u79 79) u87 87) u106 106)⟩,⟨⟨Z1087,(R Z6716 u80 80),Z1087,Z1087⟩,(R u46 (R u14 Z2361 14) 46),Z3534,(R Z5201 u87 87)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5571 u93 93) u127 127),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1787,(R Z7079 u80 80),Z1787,Z1787⟩,Z2677,(R Z4134 u93 93)⟩,⟨⟨Z500,(R Z5770 u106 106),Z500,Z500⟩,⟨Z2008,(R Z7486 u80 80),Z2008,Z2008⟩,Z2859,(R Z4584 u106 106)⟩,⟨⟨(R u1 Z814 1),(R Z6042 u80 80),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2226,(R Z3074 u64 64),(R (R Z5013 u79 79) u106 106)⟩,⟨⟨(R Z1155 u31 31),(R (R Z6783 u80 80) u94 94),(R Z1155 u31 31),(R Z1155 u31 31)⟩,Z2416,Z3644,(R Z5277 u87 87)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z5678,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u4 Z1836 4),(R (R Z7190 u80 80) u88 88),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2729 53),(R Z4242 u87 87)⟩,⟨⟨(R u68 Z581 68),(R Z5786 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z2040,Z7810,Z2040,Z2040⟩,(R u57 Z2927 57),Z4660⟩,⟨⟨Z913,Z6226,Z913,Z913⟩,Z2264,(R (R Z3209 u94 94) u110 110),(R Z5052 u79 79)⟩,⟨⟨Z1291,Z6901,Z1291,Z1291⟩,(R u46 Z2456 46),Z3776,(R Z5332 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5400,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1472,(R Z6938 u80 80),Z1472,Z1472⟩,Z2576,Z3861⟩,⟨⟨(R u4 Z345 4),(R Z5709 u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u117 Z1900 117),(R Z7299 u80 80),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u53 Z2757 53),Z4484⟩,⟨⟨(R u14 Z660 14),Z5833,(R u14 Z660 14),(R u14 Z660 14)⟩,Z2081,(R u57 Z2951 57),(R Z4718 u127 127)⟩,⟨⟨(R u68 Z1006 68),Z6442,(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R u46 Z2349 46),Z3352,(R (R Z5156 u106 106) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5546 u93 93) u106 106),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1712,(R Z7042 u92 92),Z1712,Z1712⟩,Z2634,(R Z4076 u79 79)⟩,⟨⟨(R u65 Z427 65),(R Z5757 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1966,(R (R Z7446 u80 80) u94 94),Z1966,Z1966⟩,(R u53 Z2808 53),(R Z4559 u106 106)⟩,⟨⟨Z710,Z5860,Z710,Z710⟩,(R u46 Z2154 46),(R u57 Z3010 57),(R Z4950 u79 79)⟩,⟨⟨Z1121,(R Z6733 u80 80),Z1121,Z1121⟩,(R u46 Z2365 46),Z3563,(R (R Z5248 u87 87) u106 106)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5584 u93 93),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1813,Z7087,Z1813,Z1813⟩,Z2707,Z4182⟩,⟨⟨(R Z541 u79 79),(R Z5774 u106 106),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z2021,(R (R Z7512 u92 92) u94 94),Z2021,Z2021⟩,(R Z2883 u64 64),Z4596⟩,⟨⟨(R u65 Z845 65),Z6102,(R u65 Z845 65),(R u65 Z845 65)⟩,Z2239,(R u128 Z3089 128),(R (R Z5018 u79 79) u106 106)⟩,⟨⟨(R Z1203 u32 32),(R Z6791 u80 80),(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2420,Z3691,(R Z5294 u87 87)⟩⟩,⟨⟨⟨Z270,Z5689,Z270,Z270⟩,⟨(R u68 Z1851 68),(R Z7196 u80 80),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2737 117),(R Z4274 u106 106)⟩,⟨⟨(R u14 Z602 14),Z5796,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z2052,Z7835,Z2052,Z2052⟩,(R u121 Z2932 121),Z4676⟩,⟨⟨(R Z943 u27 27),(R Z6254 u94 94),(R Z943 u27 27),(R Z943 u27 27)⟩,(R Z2289 u106 106),(R (R Z3235 u31 31) u64 64),(R Z5074 u93 93)⟩,⟨⟨Z1305,(R Z6907 u94 94),Z1305,Z1305⟩,(R u46 Z2467 46),Z3789,Z5352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5406,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1507,(R Z6944 u80 80),Z1507,Z1507⟩,Z2585,Z3873⟩,⟨⟨(R u4 Z353 4),Z5723,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u117 Z1911 117),(R Z7305 u80 80),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u53 Z2761 53),Z4504⟩,⟨⟨(R u14 Z664 14),Z5841,(R u14 Z664 14),(R u14 Z664 14)⟩,(R u57 Z2089 57),(R u57 Z2955 57),Z4723⟩,⟨⟨(R u53 Z1032 53),Z6634,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u46 Z2353 46),Z3359,(R Z5177 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z5550 u93 93) u106 106) u127 127),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1760 u106 106),(R Z7058 u94 94),(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2661,(R Z4096 u79 79)⟩,⟨⟨Z440,(R Z5762 u106 106),Z440,Z440⟩,⟨(R Z1974 u110 110),(R (R Z7451 u80 80) u94 94),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u53 Z2818 53),(R Z4568 u106 106)⟩,⟨⟨Z718,Z5869,Z718,Z718⟩,Z2196,(R u121 Z3028 121),(R (R Z4992 u79 79) u106 106)⟩,⟨⟨(R (R Z1126 u88 88) u94 94),Z6758,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,Z2401,Z3589,(R Z5260 u87 87)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5664 u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1817,(R Z7135 u94 94),Z1817,Z1817⟩,Z2716,(R Z4206 u87 87)⟩,⟨⟨(R u4 Z554 4),(R (R Z5778 u106 106) u127 127),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z2026,(R Z7576 u88 88),Z2026,Z2026⟩,(R u128 Z2899 128),Z4614⟩,⟨⟨Z885,(R Z6130 u94 94),Z885,Z885⟩,Z2244,(R u57 (R u53 Z3110 53) 57),(R Z5027 u79 79)⟩,⟨⟨(R u57 Z1254 57),(R Z6846 u94 94),(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2432,Z3729,(R Z5299 u87 87)⟩⟩,⟨⟨⟨(R Z280 u78 78),Z5693,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u68 Z1859 68),(R Z7243 u92 92),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2742 117),Z4306⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),Z5805,(R (R (R Z646 u78 78) u79 79) u93 93),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,Z2059,(R u121 Z2937 121),Z4688⟩,⟨⟨Z970,(R Z6298 u80 80),Z970,Z970⟩,Z2293,(R u128 (R u96 Z3305 96) 128),Z5086⟩,⟨⟨(R (R Z1336 u92 92) u94 94),Z6914,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,Z2485,Z3826,Z5361⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5522 u93 93) u106 106),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u14 Z1517 14),(R Z6995 u94 94),(R u14 Z1517 14),(R u14 Z1517 14)⟩,Z2602,Z3879⟩,⟨⟨Z387,Z5741,Z387,Z387⟩,⟨Z1924,(R (R Z7401 u80 80) u94 94),Z1924,Z1924⟩,(R u117 Z2783 117),Z4524⟩,⟨⟨(R u46 (R u14 Z668 14) 46),Z5848,(R u46 (R u14 Z668 14) 46),(R u46 (R u14 Z668 14) 46)⟩,(R u121 Z2125 121),(R u121 Z2977 121),(R Z4730 u127 127)⟩,⟨⟨(R u117 Z1056 117),Z6666,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u46 (R u14 Z2357 14) 46),Z3465,Z5188⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5567 u93 93),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1765,(R (R Z7071 u80 80) u92 92),Z1765,Z1765⟩,Z2667,(R Z4115 u79 79)⟩,⟨⟨(R Z490 u106 106),(R Z5766 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1984,(R Z7476 u80 80),Z1984,Z1984⟩,(R u53 Z2822 53),(R Z4580 u106 106)⟩,⟨⟨(R Z730 u31 31),(R Z5970 u80 80),(R Z730 u31 31),(R Z730 u31 31)⟩,Z2212,(R u121 (R u91 Z3041 91) 121),(R Z5003 u79 79)⟩,⟨⟨(R Z1151 u31 31),(R Z6769 u94 94),(R Z1151 u31 31),(R Z1151 u31 31)⟩,Z2411,Z3613,(R (R Z5271 u87 87) u106 106)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z5668 u106 106),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u4 Z1828 4),(R Z7178 u94 94),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2724 53),(R Z4228 u87 87)⟩,⟨⟨(R u4 Z563 4),(R (R Z5782 u106 106) u127 127),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z2030,(R Z7754 u94 94),Z2030,Z2030⟩,(R u57 Z2918 57),Z4644⟩,⟨⟨Z901,(R Z6174 u80 80),Z901,Z901⟩,Z2256,(R u121 (R u117 Z3136 117) 121),(R Z5040 u79 79)⟩,⟨⟨(R u121 (R u91 Z1276 91) 121),Z6885,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R (R Z2452 u79 79) u127 127),Z3756,(R Z5310 u87 87)⟩⟩,⟨⟨⟨Z301,Z5698,Z301,Z301⟩,⟨(R u68 Z1864 68),Z7266,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2748 117),(R Z4390 u93 93)⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z5816 u127 127),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,Z2065,(R u121 Z2942 121),Z4702⟩,⟨⟨(R u4 Z980 4),(R (R Z6312 u80 80) u94 94),(R u4 Z980 4),(R u4 Z980 4)⟩,Z2332,(R u128 (R u96 Z3309 96) 128),(R Z5111 u93 93)⟩,⟨⟨(R u95 (R u91 Z1379 91) 95),(R Z6921 u92 92),(R u95 (R u91 Z1379 91) 95),(R u95 (R u91 Z1379 91) 95)⟩,(R (R Z2502 u80 80) u110 110),Z3833,(R Z5374 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16141 ok16141)
