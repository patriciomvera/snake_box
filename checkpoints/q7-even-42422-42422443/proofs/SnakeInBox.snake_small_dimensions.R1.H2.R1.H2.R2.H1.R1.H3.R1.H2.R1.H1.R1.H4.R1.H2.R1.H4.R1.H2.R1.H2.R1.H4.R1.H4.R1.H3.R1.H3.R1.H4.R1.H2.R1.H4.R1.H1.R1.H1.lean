import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def s34466 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 8523800663) (lf 8117414157129253093408) (lf 90119)) (node (lf 52231030431771) (lf 981871586225405959) (lf 52231030431771) (lf 52231030431771)) (node (lf 16711622837) (lf 9298077846437966217268) (lf 16711622837) (lf 16711622837)) (node (lf 122610245066955) (lf 1044938474623098940) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 1646737) (lf 1040509) (lf 999895880608383024) (lf 1646737)) (node (lf 8412526040113757855876) (lf 13825515598) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13356277955) (lf 17046683732) (lf 13356277955) (lf 13356277955)) (node (lf 6376071249) (lf 7231979437793722482700) (lf 6376071249) (lf 6376071249))) (node (node (lf 10805715087) (lf 3375405) (lf 990910671452045392) (lf 10805715087)) (node (lf 103915728511141) (lf 1026938371845161046) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893198019) (lf 1022395190134030348) (lf 13893198019) (lf 13893198019)) (node (lf 15638257865) (lf 8191345238716696985614) (lf 15638257865) (lf 15638257865))) (node (node (lf 14563942553) (lf 3490139) (lf 14563942553) (lf 14563942553)) (node (lf 12148170915) (lf 9298140884738121613342) (lf 12148170915) (lf 12148170915)) (node (lf 102762974726248130400632900) (lf 1130525562596212762) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114718439) (lf 855766397941694486) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 1597575) (lf 8121032761) (lf 8117540257918819696672) (lf 1597575)) (node (lf 122608365609119) (lf 918828887084204039) (lf 122608365609119) (lf 122608365609119)) (node (lf 105016045559979) (lf 113262180548666) (lf 105016045559979) (lf 105016045559979)) (node (lf 8389369941) (lf 1022438074980466758) (lf 8389369941) (lf 8389369941))) (node (node (lf 11476787339) (lf 3326217) (lf 8191327247407931654200) (lf 11476787339)) (node (lf 3288670247) (lf 15301640199) (lf 3288670247) (lf 3288670247)) (node (lf 918844288368394372) (lf 138553901154406) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 12986931216839938277408) (lf 6789077437138304417806) (lf 12986931216839938277408) (lf 12986931216839938277408))) (node (node (lf 10403111059) (lf 3178809) (lf 10403111059) (lf 10403111059)) (node (lf 1433647) (lf 1144039658738401380) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 1022398488803180558) (lf 112713566560397) (lf 112713566560397)) (node (lf 909355) (lf 6936714443421567451156) (lf 909355) (lf 909355))) (node (node (lf 14698111115) (lf 3260777) (lf 14698111115) (lf 14698111115)) (node (lf 93091568025198314593337380) (lf 126455380754476) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122610110882003) (lf 1022435873407041568) (lf 122610110882003) (lf 122610110882003)) (node (lf 958515) (lf 6789122479731647971354) (lf 958515) (lf 958515)))) (node (node (node (lf 1613957) (lf 2056315) (lf 846766895268331556) (lf 1613957)) (node (lf 8191210140077751713934) (lf 1035923578652311559) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1423171021246464044) (lf 8412643141396086767674) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 8523604047) (lf 1022439175968505948) (lf 8523604047) (lf 8523604047))) (node (node (lf 7527046280383705464964) (lf 3293461) (lf 1044938474622943292) (lf 7527046280383705464964)) (node (lf 12416589993) (lf 112159246417996) (lf 12416589993) (lf 12416589993)) (node (lf 7896134315035445444742) (lf 9371927886321861476428) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 134705812644005) (lf 8117261024846317568014) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 10256524826167014998022) (lf 3178821) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105015105904807) (lf 6862999530218191224862) (lf 105015105904807) (lf 105015105904807)) (node (lf 100949364644900102929465414) (lf 1022405086275698708) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2056395) (lf 999880487445594132) (lf 2056395) (lf 2056395))) (node (node (lf 10805747853) (lf 3449251) (lf 10805747853) (lf 10805747853)) (node (lf 9002857885867424759956) (lf 98967723868206) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061571222) (lf 1044959919126413348) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023635) (lf 8117414153830718210074) (lf 2023635) (lf 2023635)))) (node (node (node (lf 335889) (lf 1139548161054572732) (lf 8191183122324250886182) (lf 335889)) (node (lf 29140078338083) (lf 1135006071204577332) (lf 29140078338083) (lf 29140078338083)) (node (lf 69823216705583) (lf 136353133035596) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202699612367) (lf 7969732107153134878732) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 7600770206283894702214) (lf 3178785) (lf 8191327250706466537534) (lf 7600770206283894702214)) (node (lf 6862972516324592599178) (lf 1117005966212005966) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13490512069) (lf 1135024762163740756) (lf 13490512069) (lf 13490512069)) (node (lf 128108608413863) (lf 7010609502809062080526) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 3825410071) (lf 3539279) (lf 3825410071) (lf 3825410071)) (node (lf 1369121227842879504) (lf 126454441230366) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 5436465225) (lf 1022420479572934678) (lf 5436465225) (lf 5436465225)) (node (lf 15906676941) (lf 720658409120333846) (lf 15906676941) (lf 15906676941))) (node (node (lf 1302559) (lf 774706000279355399) (lf 1302559) (lf 1302559)) (node (lf 12819161239) (lf 9371972905825460846638) (lf 12819161239) (lf 12819161239)) (node (lf 1117012018962432152) (lf 138001057972280) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8389566517) (lf 7231862355198526914592) (lf 8389566517) (lf 8389566517))))) (node (node (node (node (lf 155659) (lf 16712130775) (lf 7969849211738563002400) (lf 155659)) (node (lf 52231030431759) (lf 1035914784774340638) (lf 52231030431759) (lf 52231030431759)) (node (lf 136901614280857) (lf 981883680853753908) (lf 136901614280857) (lf 136901614280857)) (node (lf 9224371956933029675162) (lf 972881979761164350) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 7379454317793767374980) (lf 3195139) (lf 846777890384609336) (lf 7379454317793767374980)) (node (lf 88859811084653856798556166) (lf 1089620) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14161600707) (lf 138552827412566) (lf 14161600707) (lf 14161600707)) (node (lf 6376005665) (lf 8191237151226128269324) (lf 6376005665) (lf 6376005665))) (node (node (lf 11879587985) (lf 3408175) (lf 8191345279398627213400) (lf 11879587985)) (node (lf 130304812916909) (lf 1135024762768031830) (lf 130304812916909) (lf 130304812916909)) (node (lf 14698504331) (lf 1022405085738827788) (lf 14698504331) (lf 14698504331)) (node (lf 16712016101) (lf 7969669061156398088212) (lf 16712016101) (lf 16712016101))) (node (node (lf 50029859659795) (lf 3514795) (lf 50029859659795) (lf 50029859659795)) (node (lf 1466515) (lf 95669054717996) (lf 1466515) (lf 1466515)) (node (lf 102762974726246480931749908) (lf 1022413883174158368) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114718383) (lf 7969876227838769135638) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 1335443) (lf 136905775456441) (lf 6936723459416915230756) (lf 1335443)) (node (lf 105014032031887) (lf 1144008872278605868) (lf 105014032031887) (lf 105014032031887)) (node (lf 105015911276699) (lf 125356808634426) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832853197) (lf 138003205521488) (lf 14832853197) (lf 14832853197))) (node (node (lf 7453250302387237781643) (lf 3260685) (lf 8117423179721670639676) (lf 7453250302387237781643)) (node (lf 3825541157) (lf 15436144742) (lf 3825541157) (lf 3825541157)) (node (lf 1026932878649892996) (lf 139654889193596) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 811043) (lf 7305586271203111387150) (lf 811043) (lf 811043))) (node (node (lf 14161240211) (lf 3309881) (lf 14161240211) (lf 14161240211)) (node (lf 91277957943850287122169894) (lf 1135043454465704056) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306960629901) (lf 1130491476929937422) (lf 130306960629901) (lf 130306960629901)) (node (lf 109412288176133264657432618) (lf 8191102047635353419796) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 120409073901723) (lf 3391851) (lf 120409073901723) (lf 120409073901723)) (node (lf 101716973740181) (lf 918828887621337132) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804653084887) (lf 1022439171941974048) (lf 135804653084887) (lf 135804653084887)) (node (lf 974899) (lf 720660608143589402) (lf 974899) (lf 974899)))) (node (node (node (lf 581639) (lf 1007675) (lf 7231979450987862016036) (lf 581639)) (node (lf 10805829785) (lf 12080021509) (lf 10805829785) (lf 10805829785)) (node (lf 12685107381) (lf 8412697184591615311930) (lf 12685107381) (lf 12685107381)) (node (lf 69825364451415) (lf 5903624713299868942348) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 81605370651179753903570950) (lf 3227927) (lf 8560280145480326545468) (lf 81605370651179753903570950)) (node (lf 3154485291) (lf 1035940073541779532) (lf 3154485291) (lf 3154485291)) (node (lf 8486466157489704943750) (lf 1135020364117213262) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 134705543946405) (lf 7010483402019495477262) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 10256777031044682629126) (lf 3342661) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 131403384938639) (lf 102265185058846) (lf 131403384938639) (lf 131403384938639)) (node (lf 113813078204559) (lf 846758100450377748) (lf 113813078204559) (lf 113813078204559)) (node (lf 1941613) (lf 6789095455934860443670) (lf 1941613) (lf 1941613))) (node (node (lf 14832377997) (lf 3416479) (lf 14832377997) (lf 14832377997)) (node (lf 12819308723) (lf 112161863598126) (lf 12819308723) (lf 12819308723)) (node (lf 1777753) (lf 1022435873809694758) (lf 1777753) (lf 1777753)) (node (lf 2056371) (lf 8191210137324945391642) (lf 2056371) (lf 2056371)))) (node (node (node (lf 79791760605869320014184452) (lf 8523735103) (lf 8191246172719034187814) (lf 79791760605869320014184452)) (node (lf 88255274378863047984037892) (lf 12482723847) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819325087) (lf 117661569302606) (lf 12819325087) (lf 12819325087)) (node (lf 122609976598687) (lf 7010555458514021908492) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 1187857) (lf 3293473) (lf 990899676335702084) (lf 1187857)) (node (lf 26941055082509) (lf 1144027563506122759) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638012101) (lf 9150566962934502342742) (lf 15638012101) (lf 15638012101)) (node (lf 8781695141208057757862) (lf 8117414147233648443406) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 5972893717) (lf 3490133) (lf 5972893717) (lf 5972893717)) (node (lf 97318524526737) (lf 7600977379558972555294) (lf 97318524526737) (lf 97318524526737)) (node (lf 6107603027) (lf 1022438071759241238) (lf 6107603027) (lf 6107603027)) (node (lf 15906480301) (lf 8117306065240637866006) (lf 15906480301) (lf 15906480301))) (node (node (lf 52229017165851) (lf 837756396002066439) (lf 52229017165851) (lf 52229017165851)) (node (lf 1107989974287270054) (lf 9371783757939645825076) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 52232909840411) (lf 882808887701962812) (lf 52232909840411) (lf 52232909840411)) (node (lf 16980582645) (lf 8191102054232423186464) (lf 16980582645) (lf 16980582645))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2089207) (lf 882793493264105504) (lf 77978150488493595035746308)) (node (lf 88521357615247) (lf 1144001175697211422) (lf 88521357615247) (lf 88521357615247)) (node (lf 33539064487963) (lf 1144013269855010868) (lf 33539064487963) (lf 33539064487963)) (node (lf 1810525) (lf 124807723745348) (lf 1810525) (lf 1810525))) (node (node (lf 2885787659) (lf 3514795) (lf 8191210153817619808312) (lf 2885787659)) (node (lf 11745435815) (lf 14362001415) (lf 11745435815) (lf 11745435815)) (node (lf 55531042021443) (lf 136354072559706) (lf 55531042021443) (lf 55531042021443)) (node (lf 6241853473) (lf 8191345237617185357836) (lf 6241853473) (lf 6241853473))) (node (node (lf 1812111379) (lf 3211569) (lf 1812111379) (lf 1812111379)) (node (lf 130303739076749) (lf 1117012563281772634) (lf 130303739076749) (lf 130303739076749)) (node (lf 42336231399437) (lf 1022421578413490188) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712016073) (lf 8191048004439824875540) (lf 16712016073) (lf 16712016073))) (node (node (lf 10404368998033136959498) (lf 3506533) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 31339638579237) (lf 7527109346167288709164) (lf 31339638579237) (lf 31339638579237)) (node (lf 52232775721031) (lf 1130506871300915232) (lf 52232775721031) (lf 52232775721031)) (node (lf 15973843176) (lf 8191246163922941165590) (lf 15973843176) (lf 15973843176)))) (node (node (node (lf 1089541) (lf 136905641107641) (lf 7969786163542802956324) (lf 1089541)) (node (lf 122606218043535) (lf 11677319175) (lf 122606218043535) (lf 122606218043535)) (node (lf 9224227824150619963546) (lf 139650460008506) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1826911) (lf 138003608223824) (lf 1826911) (lf 1826911))) (node (node (lf 81000834017446539126980612) (lf 3244303) (lf 8191237177614407335996) (lf 81000834017446539126980612)) (node (lf 7046897705) (lf 16912449541) (lf 7046897705) (lf 7046897705)) (node (lf 98531217785703672605851654) (lf 1026932871938080844) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859747) (lf 8191029986742780477454) (lf 1859747) (lf 1859747))) (node (node (lf 10182836929063844724740) (lf 3440955) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105015240155307) (lf 1144052852273938439) (lf 105015240155307) (lf 105015240155307)) (node (lf 1062970472097464460) (lf 846754801915494414) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1941707) (lf 7969840197942238478356) (lf 1941707) (lf 1941707))) (node (node (lf 12684894363) (lf 3285391) (lf 12684894363) (lf 12684894363)) (node (lf 103916265447589) (lf 981879282807242796) (lf 103916265447589) (lf 103916265447589)) (node (lf 122609976631495) (lf 846766896543399972) (lf 122609976631495) (lf 122609976631495)) (node (lf 111830139851395718072385586) (lf 8191093043734633545754) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1630343) (lf 2056379) (lf 8117450188125295378468) (lf 1630343)) (node (lf 2617548835) (lf 918833289090400308) (lf 2617548835) (lf 2617548835)) (node (lf 16980091067) (lf 9371972912422530613306) (lf 16980091067) (lf 16980091067)) (node (lf 69825364451359) (lf 8191029985643268849676) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 96217938927759) (lf 3162395) (lf 8117450202418946539582) (lf 96217938927759)) (node (lf 11611234467) (lf 1144026464464650316) (lf 11611234467) (lf 11611234467)) (node (lf 5973286983) (lf 8412697195586731589710) (lf 5973286983) (lf 5973286983)) (node (lf 9003074083391570215076) (lf 8117288046444081840142) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10671546515) (lf 3342663) (lf 10671546515) (lf 10671546515)) (node (lf 8781442908838841073806) (lf 8412553054010376405022) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131406606491791) (lf 124804502519828) (lf 131406606491791) (lf 131406606491791)) (node (lf 8389501005) (lf 693636811356061718) (lf 8389501005) (lf 8389501005))) (node (node (lf 14832607381) (lf 3539325) (lf 14832607381) (lf 14832607381)) (node (lf 12819308695) (lf 125356003328046) (lf 12819308695) (lf 12819308695)) (node (lf 8120901717) (lf 846773493613166640) (lf 8120901717) (lf 8120901717)) (node (lf 9224480056518695862450) (lf 990876586591518746) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1384583) (lf 115457101795695841518534718) (lf 8560289140584953397286) (lf 1384583)) (node (lf 125906229436579) (lf 981886979388424199) (lf 125906229436579) (lf 125906229436579)) (node (lf 140200551866527) (lf 138552290541646) (lf 140200551866527) (lf 140200551866527)) (node (lf 1004422578034032798) (lf 7231952416195958210572) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 5435957263) (lf 3227941) (lf 972886377069412422) (lf 5435957263)) (node (lf 90673421238059478307651620) (lf 119855693643860) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5167996995) (lf 9298185953719744233562) (lf 5167996995) (lf 5167996995)) (node (lf 66527500755045) (lf 8191210130727875624974) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10268893333) (lf 3473751) (lf 10268893333) (lf 10268893333)) (node (lf 11879686313) (lf 8043708244528061857822) (lf 11879686313) (lf 11879686313)) (node (lf 14430134419) (lf 1022405086678351898) (lf 14430134419) (lf 14430134419)) (node (lf 7449927727) (lf 6936804516513626652694) (lf 7449927727) (lf 7449927727))) (node (node (lf 34636831121423) (lf 918821194462494750) (lf 34636831121423) (lf 34636831121423)) (node (lf 1107989973884518550) (lf 117659824472116) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 104576584825608357357895706) (lf 103360737443900) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980549813) (lf 6936804522011184791584) (lf 16980549813) (lf 16980549813))))) (node (node (node (node (lf 1597573) (lf 2039929) (lf 8191246169420499304480) (lf 1597573)) (node (lf 105014166282391) (lf 837764092583575559) (lf 105014166282391) (lf 105014166282391)) (node (lf 94905178124558541550600218) (lf 9298185932829023305780) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398294605) (lf 1044959921273897028) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 10403029131) (lf 3211529) (lf 972878680488017976) (lf 10403029131)) (node (lf 15503581351) (lf 14630469639) (lf 15503581351) (lf 15503581351)) (node (lf 97926090784102505085681668) (lf 136354743648356) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 729169) (lf 8117234003248553295886) (lf 729169) (lf 729169))) (node (node (lf 10134659219) (lf 3326257) (lf 10134659219) (lf 10134659219)) (node (lf 8707655931444491223180) (lf 1144034161180262490) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 51132727140365) (lf 137998105182220) (lf 51132727140365) (lf 51132727140365)) (node (lf 893003) (lf 720657309608706068) (lf 893003) (lf 893003))) (node (node (lf 14698143899) (lf 3424615) (lf 14698143899) (lf 14698143899)) (node (lf 33538930286629) (lf 11543412780) (lf 33538930286629) (lf 33538930286629)) (node (lf 52232641372183) (lf 1022424878290599968) (lf 52232641372183) (lf 52232641372183)) (node (lf 15973810352) (lf 8117540252421261557782) (lf 15973810352) (lf 15973810352)))) (node (node (node (lf 565253) (lf 1121531563521802424) (lf 828752496758816804) (lf 565253)) (node (lf 8191075032088930599054) (lf 963865983540641799) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 33539064504365) (lf 8412634134196832010298) (lf 33539064504365) (lf 33539064504365)) (node (lf 6376087583) (lf 1022439175700070488) (lf 6376087583) (lf 6376087583))) (node (node (lf 11611021453) (lf 3178773) (lf 8191246184813662093372) (lf 11611021453)) (node (lf 15637749927) (lf 17046683653) (lf 15637749927) (lf 15637749927)) (node (lf 118211393151171) (lf 1144026463994544204) (lf 118211393151171) (lf 118211393151171)) (node (lf 107598678076773038304280644) (lf 7010456380421731205134) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 12147925139) (lf 3244349) (lf 12147925139) (lf 12147925139)) (node (lf 131403519221927) (lf 8043555122140730982430) (lf 131403519221927) (lf 131403519221927)) (node (lf 52232238784583) (lf 124804099866638) (lf 52232238784583) (lf 52232238784583)) (node (lf 1958091) (lf 8191237155624174780436) (lf 1958091) (lf 1958091))) (node (node (lf 14832328853) (lf 3424627) (lf 14832328853) (lf 14832328853)) (node (lf 134702591025301) (lf 9298140892434703007788) (lf 134702591025301) (lf 134702591025301)) (node (lf 122609976533143) (lf 124805576261668) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007251) (lf 8191183115727181119514) (lf 2007251) (lf 2007251)))) (node (node (node (lf 335879) (lf 114852565098911132447113276) (lf 8117540260117842952228) (lf 335879)) (node (lf 12013838499) (lf 981883680853491719) (lf 12013838499) (lf 12013838499)) (node (lf 16980091053) (lf 117661435084876) (lf 16980091053) (lf 16980091053)) (node (lf 69825364353055) (lf 8191075021639542636556) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 113810124955787) (lf 3293467) (lf 990896377800818750) (lf 113810124955787)) (node (lf 12550791339) (lf 981897977390645326) (lf 12550791339) (lf 12550791339)) (node (lf 7047028805) (lf 9298185947122674466894) (lf 7047028805) (lf 7047028805)) (node (lf 108203214782563847118798918) (lf 6936804512115580141582) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 7895918115861830975622) (lf 3408207) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1450033) (lf 10603888670) (lf 1450033) (lf 1450033)) (node (lf 1071978770998050958) (lf 1044959918052671508) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2072813) (lf 6789122477532624715798) (lf 2072813) (lf 2072813))) (node (node (lf 990895282853200020) (lf 3473791) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 16577405079) (lf 139649654702126) (lf 16577405079) (lf 16577405079)) (node (lf 136354006221000) (lf 1022420481854636088) (lf 136354006221000) (lf 136354006221000)) (node (lf 8121131093) (lf 8191345245313766752282) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 1384581) (lf 1148555360443547838) (lf 8191210149419573297200) (lf 1384581)) (node (lf 6641602578041397330052) (lf 13691297868) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 140200551768223) (lf 15301640276) (lf 140200551768223) (lf 140200551768223)) (node (lf 9371950412022486253726) (lf 846753701128798220) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 3288604689) (lf 3211559) (lf 8117540278809540624454) (lf 3288604689)) (node (lf 97318390292621) (lf 139646903238740) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893214411) (lf 9372081016405773746266) (lf 13893214411) (lf 13893214411)) (node (lf 13282196222757233557544) (lf 972855590743834638) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 10805780629) (lf 3359067) (lf 10805780629) (lf 10805780629)) (node (lf 3959857203) (lf 1134993975838146590) (lf 3959857203) (lf 3959857203)) (node (lf 46734814781461) (lf 1022424877887946778) (lf 46734814781461) (lf 46734814781461)) (node (lf 1958119) (lf 846759198686937110) (lf 1958119) (lf 1958119))) (node (node (lf 34636696870935) (lf 963857190602063902) (lf 34636696870935) (lf 34636696870935)) (node (lf 11511308765289616048152) (lf 136351522422836) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122610379350219) (lf 1022435875286089788) (lf 122610379350219) (lf 122610379350219)) (node (lf 8523817079) (lf 8191183119025716002848) (lf 8523817079) (lf 8523817079)))))) (node (node (node (node (node (lf 155655) (lf 7986798679) (lf 8191201133424225517600) (lf 155655)) (node (lf 34636696838159) (lf 981871589245796382) (lf 34636696838159) (lf 34636696838159)) (node (lf 16711622825) (lf 9371864822732938641460) (lf 16711622825) (lf 16711622825)) (node (lf 122610245066907) (lf 1022424880303865918) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 1384601) (lf 1040505) (lf 8191327243009885143088) (lf 1384601)) (node (lf 1368103) (lf 13825064967) (lf 1368103) (lf 1368103)) (node (lf 13624713411) (lf 119861129461846) (lf 13624713411) (lf 13624713411)) (node (lf 778329) (lf 8117423153333391573004) (lf 778329) (lf 778329))) (node (node (lf 11879456911) (lf 3440941) (lf 999917870841004112) (lf 11879456911)) (node (lf 97318390243469) (lf 1035945570965700694) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698537163) (lf 1022398488668962828) (lf 14698537163) (lf 14698537163)) (node (lf 15638257833) (lf 5682272796012252938260) (lf 15638257833) (lf 15638257833))) (node (node (lf 14564139161) (lf 3539291) (lf 14564139161) (lf 14564139161)) (node (lf 12148170899) (lf 9371927861033094037534) (lf 12148170899) (lf 12148170899)) (node (lf 102762089264516544363790356) (lf 1022407286104293408) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16040911055) (lf 7969849206241004863510) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 1204363) (lf 8120901689) (lf 8191327234213792120864) (lf 1204363)) (node (lf 87421577519247) (lf 927836090164428844) (lf 87421577519247) (lf 87421577519247)) (node (lf 105016045559963) (lf 12482936890) (lf 105016045559963) (lf 105016045559963)) (node (lf 8389369933) (lf 1130525565549002822) (lf 8389369933) (lf 8389369933))) (node (node (lf 13624270987) (lf 3178765) (lf 8191345261806441168952) (lf 13624270987)) (node (lf 3825541159) (lf 15301927012) (lf 3825541159) (lf 3825541159)) (node (lf 8412634141899923931268) (lf 139653412798566) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 827491) (lf 6936651389728249266190) (lf 827491) (lf 827491))) (node (node (lf 12013723795) (lf 3211577) (lf 12013723795) (lf 12013723795)) (node (lf 26941189316623) (lf 1144040758115811430) (lf 26941189316623) (lf 26941189316623)) (node (lf 121509793849485) (lf 1022399588314824718) (lf 121509793849485) (lf 121509793849485)) (node (lf 811083) (lf 7231862348601457147924) (lf 811083) (lf 811083))) (node (node (lf 14698373275) (lf 3309929) (lf 14698373275) (lf 14698373275)) (node (lf 93091568025196665124454420) (lf 136350985551916) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441748167) (lf 1130522264463933472) (lf 119311441748167) (lf 119311441748167)) (node (lf 1007735) (lf 6936696432321592819738) (lf 1007735) (lf 1007735)))) (node (node (node (lf 122887) (lf 1024123) (lf 7969840206738331500580) (lf 122887)) (node (lf 1318945) (lf 1116988374025961518) (lf 1318945) (lf 1318945)) (node (lf 1423205656064114732) (lf 9371873833230728282170) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 6375989279) (lf 1044959922884509788) (lf 6375989279) (lf 6375989279))) (node (node (lf 1171471) (lf 3326229) (lf 8117540273311982485564) (lf 1171471)) (node (lf 15637815465) (lf 963882479369502796) (lf 15637815465) (lf 15637815465)) (node (lf 8486430125394151096454) (lf 9298185946023162839116) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108474179749) (lf 8191048001141289992206) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 84023517438318590189256710) (lf 3195205) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 96218744414351) (lf 98966650126366) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364644900102929465358) (lf 1130491477332590612) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2056363) (lf 8191327227616722354196) (lf 2056363) (lf 2056363))) (node (node (lf 12684894357) (lf 3187075) (lf 12684894357) (lf 12684894357)) (node (lf 9002839869819446395028) (lf 102266258800686) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076770979996205891734) (lf 846767996055027750) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023603) (lf 8191201130125690634266) (lf 2023603) (lf 2023603)))) (node (node (node (lf 598033) (lf 1139548160517701820) (lf 8191201136722760400934) (lf 598033)) (node (lf 55528894308389) (lf 1144013270325116980) (lf 55528894308389) (lf 55528894308389)) (node (lf 69823216705567) (lf 138552156323916) (lf 69823216705567) (lf 69823216705567)) (node (lf 122610245034143) (lf 8117306059743079727116) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 7600842263877932630150) (lf 3211553) (lf 8191345265104976052286) (lf 7600842263877932630150)) (node (lf 1417261) (lf 1135020364721520718) (lf 1417261) (lf 1417261)) (node (lf 14564270279) (lf 1035947767908483156) (lf 14564270279) (lf 14564270279)) (node (lf 131407143297191) (lf 7305757407988951777294) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5972893719) (lf 3375445) (lf 5972893719) (lf 5972893719)) (node (lf 1369121227842846736) (lf 136350046027806) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 5436448785) (lf 1130506870629826582) (lf 5436448785) (lf 5436448785)) (node (lf 15906676909) (lf 7969714098252183502870) (lf 15906676909) (lf 15906676909))) (node (node (lf 18144022454295) (lf 783713199668314119) (lf 18144022454295) (lf 18144022454295)) (node (lf 16577454231) (lf 102266661453876) (lf 16577454231) (lf 16577454231)) (node (lf 136354006106264) (lf 1022439173552586808) (lf 136354006106264) (lf 136354006106264)) (node (lf 7852564565) (lf 7969732118148251156512) (lf 7852564565) (lf 7852564565))))) (node (node (node (node (lf 548875) (lf 2040055) (lf 8117423164328507850784) (lf 548875)) (node (lf 86441664369572614550798350) (lf 1116979577932939294) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1116994424494424216) (lf 1026919677798547508) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 9224371956933029609626) (lf 1022439173955239998) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 1138699) (lf 3227907) (lf 7969840217733447778360) (lf 1138699)) (node (lf 10847144904496058220550) (lf 688135) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14161633475) (lf 139652339056726) (lf 14161633475) (lf 14161633475)) (node (lf 778273) (lf 8191246158425383026700) (lf 778273) (lf 778273))) (node (node (lf 792721505079378060) (lf 3457327) (lf 8560289170271767347292) (lf 792721505079378060)) (node (lf 130304007577741) (lf 1144031962022789206) (lf 130304007577741) (lf 130304007577741)) (node (lf 8043708269824413548682) (lf 1022413881831981068) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15638241481) (lf 8117243013746342936596) (lf 15638241481) (lf 15638241481))) (node (node (lf 50029859659787) (lf 3375461) (lf 50029859659787) (lf 50029859659787)) (node (lf 12550824099) (lf 98967589650476) (lf 12550824099) (lf 12550824099)) (node (lf 102762974726248130400518164) (lf 1130504672277626912) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16040714415) (lf 8117450180428713984022) (lf 16040714415) (lf 16040714415)))) (node (node (node (lf 1597587) (lf 136905775325369) (lf 8191102056431446442020) (lf 1597587)) (node (lf 122606218076303) (lf 810743599364210734) (lf 122606218076303) (lf 122606218076303)) (node (lf 105015911211163) (lf 126456320278586) (lf 105015911211163) (lf 105015911211163)) (node (lf 16980353243) (lf 124809334456400) (lf 16980353243) (lf 16980353243))) (node (node (lf 1155085) (lf 3293453) (lf 8191210156016643063868) (lf 1155085)) (node (lf 7046766629) (lf 16643981317) (lf 7046766629) (lf 7046766629)) (node (lf 1630279) (lf 9298086866831360507980) (lf 1630279) (lf 1630279)) (node (lf 1876195) (lf 675618014800035854) (lf 1876195) (lf 1876195))) (node (node (lf 7748434236364146507923) (lf 3326265) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 91277957943850287122169870) (lf 1135043454599921784) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062970472097464516) (lf 1022407284896333838) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1958125) (lf 828743700665794580) (lf 1958125) (lf 1958125))) (node (node (lf 8043618172539877081226) (lf 3457387) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 103915996995749) (lf 8043699245025388494892) (lf 103915996995749) (lf 103915996995749)) (node (lf 122610110881943) (lf 1130525562998865952) (lf 122610110881943) (lf 122610110881943)) (node (lf 811091) (lf 7969714100451206758426) (lf 811091) (lf 811091)))) (node (node (node (lf 1171591) (lf 2072827) (lf 855774094523088932) (lf 1171591)) (node (lf 10805829777) (lf 12080685108) (lf 10805829777) (lf 10805829777)) (node (lf 139100906021045) (lf 9298140900131284402234) (lf 139100906021045) (lf 139100906021045)) (node (lf 52232909938719) (lf 8117234002149041668108) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 81605370723245044590043142) (lf 3277079) (lf 8560289152679581302844) (lf 81605370723245044590043142)) (node (lf 3959791659) (lf 1117004866700378188) (lf 3959791659) (lf 3959791659)) (node (lf 1646665) (lf 8043744299713359953998) (lf 1646665) (lf 1646665)) (node (lf 9003074085041039229124) (lf 7231844330904412749838) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 10268893331) (lf 3162439) (lf 10268893331) (lf 10268893331)) (node (lf 131404458745999) (lf 7527109338470707314718) (lf 131404458745999) (lf 131404458745999)) (node (lf 122609439694991) (lf 1022420479438716948) (lf 122609439694991) (lf 122609439694991)) (node (lf 8389501029) (lf 6936669408524805292054) (lf 8389501029) (lf 8389501029))) (node (node (lf 14832607393) (lf 3441021) (lf 14832607393) (lf 14832607393)) (node (lf 12416606375) (lf 11677630510) (lf 12416606375) (lf 12416606375)) (node (lf 5973401685) (lf 1022438072832983078) (lf 5973401685) (lf 5973401685)) (node (lf 1859795) (lf 8117450182627737239578) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1106053) (lf 8523604031) (lf 999890383050244134) (lf 1106053)) (node (lf 88255274414891845003001860) (lf 12483354682) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114325179) (lf 119860592590926) (lf 17114325179) (lf 17114325179)) (node (lf 140202699579551) (lf 7969786150348663422988) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 1140973581) (lf 3359011) (lf 999906875724660804) (lf 1140973581)) (node (lf 33538393350157) (lf 1144027564110495822) (lf 33538393350157) (lf 33538393350157)) (node (lf 15638143177) (lf 9298140915524447191126) (lf 15638143177) (lf 15638143177)) (node (lf 9076843046387410583718) (lf 8191201123528620867598) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 3825475609) (lf 3359063) (lf 3825475609) (lf 3825475609)) (node (lf 11879702701) (lf 8043699237328807100446) (lf 11879702701) (lf 11879702701)) (node (lf 6107619411) (lf 1022439171270885398) (lf 6107619411) (lf 6107619411)) (node (lf 1957999) (lf 8191093041535610290198) (lf 1957999) (lf 1957999))) (node (node (lf 18144022421519) (lf 10604290078) (lf 18144022421519) (lf 18144022421519)) (node (lf 1107989974287270038) (lf 112162266251316) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 50033349713947) (lf 1022424880169648188) (lf 50033349713947) (lf 50033349713947)) (node (lf 16712114405) (lf 792721500716531744) (lf 16712114405) (lf 16712114405))))) (node (node (node (node (lf 1138821) (lf 16577781975) (lf 7969876233336327274528) (lf 1138821)) (node (lf 105014166282395) (lf 1144001175226662919) (lf 105014166282395) (lf 105014166282395)) (node (lf 34638576115739) (lf 9150548929844295155764) (lf 34638576115739) (lf 34638576115739)) (node (lf 6241869909) (lf 1022435875822960708) (lf 6241869909) (lf 6241869909))) (node (node (lf 1812062219) (lf 3547567) (lf 882806687403638840) (lf 1812062219)) (node (lf 127005338443943) (lf 14362402902) (lf 127005338443943) (lf 127005338443943)) (node (lf 55530505183301) (lf 138553095848026) (lf 55530505183301) (lf 55530505183301)) (node (lf 761937) (lf 5534689832924518449166) (lf 761937) (lf 761937))) (node (node (lf 5570207763) (lf 3244337) (lf 5570207763) (lf 5570207763)) (node (lf 130304812884109) (lf 1135026961925505114) (lf 130304812884109) (lf 130304812884109)) (node (lf 51132458688525) (lf 1022424876948422668) (lf 51132458688525) (lf 51132458688525)) (node (lf 16712016041) (lf 6051252713483388846100) (lf 16712016041) (lf 16712016041))) (node (node (lf 10671579283) (lf 3539301) (lf 10671579283) (lf 10671579283)) (node (lf 31339638579221) (lf 9371783753541599313964) (lf 31339638579221) (lf 31339638579221)) (node (lf 65427317923927) (lf 855771896774901792) (lf 65427317923927) (lf 65427317923927)) (node (lf 130857723297968) (lf 972859988790345750) (lf 130857723297968) (lf 130857723297968)))) (node (node (node (lf 106501) (lf 136904835801273) (lf 8191147092427720228900) (lf 106501)) (node (lf 122608365592727) (lf 11678048302) (lf 122608365592727) (lf 122608365592727)) (node (lf 9224218816401005428890) (lf 7600977394952135344186) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6376087639) (lf 127558583386192) (lf 6376087639) (lf 6376087639))) (node (node (lf 9887797121270329483268) (lf 3260687) (lf 8560172059089269456956) (lf 9887797121270329483268)) (node (lf 11342766245) (lf 16912523388) (lf 11342766245) (lf 11342766245)) (node (lf 98531217821732469624815622) (lf 1035940071327039564) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876069) (lf 5903651735997144842254) (lf 1876069) (lf 1876069))) (node (node (lf 10182981044251920580612) (lf 3473723) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 97318524510351) (lf 1144052852877934716) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854107422429315212) (lf 1022420479036063758) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941675) (lf 8191201126827155750932) (lf 1941675) (lf 1941675))) (node (node (lf 14832378011) (lf 3482023) (lf 14832378011) (lf 14832378011)) (node (lf 103916265447573) (lf 1135001672419541036) (lf 103916265447573) (lf 103916265447573)) (node (lf 122609976631447) (lf 1022420480512458788) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023669) (lf 8191102050933888303130) (lf 2023669) (lf 2023669)))) (node (node (node (lf 57349) (lf 2072701) (lf 8191246171619522560036) (lf 57349)) (node (lf 87650737709102135901454371) (lf 927840488210939956) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 12685058221) (lf 9372080998813587701818) (lf 12685058221) (lf 12685058221)) (node (lf 69825364418639) (lf 7231844329804901122060) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 113810124972175) (lf 3195163) (lf 8191237178713918963774) (lf 113810124972175)) (node (lf 12550774955) (lf 1144026464598868044) (lf 12550774955) (lf 12550774955)) (node (lf 7047028807) (lf 9150566958536455831630) (lf 7047028807) (lf 7047028807)) (node (lf 1892455) (lf 8191075022739054264334) (lf 1892455) (lf 1892455))) (node (node (lf 118208171532435) (lf 3375437) (lf 118208171532435) (lf 118208171532435)) (node (lf 8781505959783715651726) (lf 9371783745845017919518) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071978770998051014) (lf 1022435872601735188) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8389500973) (lf 7969687076654419230742) (lf 8389500973) (lf 8389500973))) (node (node (lf 14832607373) (lf 3383707) (lf 14832607373) (lf 14832607373)) (node (lf 16577454265) (lf 126455514972206) (lf 16577454265) (lf 16577454265)) (node (lf 103972048106303450790821912) (lf 1022424879364341808) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2007157) (lf 999883785980477466) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1646727) (lf 140204310257855) (lf 7010609521500759752752) (lf 1646727)) (node (lf 99517413531813) (lf 1144016568860000314) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819226783) (lf 139651802185806) (lf 12819226783) (lf 12819226783)) (node (lf 1144036915530088606) (lf 828739302619283468) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 2214731789) (lf 3260709) (lf 990900775847329862) (lf 2214731789)) (node (lf 90673421238057828838834188) (lf 119855827861588) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6107537483) (lf 9371972930014716657754) (lf 6107537483) (lf 6107537483)) (node (lf 57731273498697) (lf 7969876223440722624526) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10805780631) (lf 3490135) (lf 10805780631) (lf 10805780631)) (node (lf 11879686289) (lf 8486430102297896402974) (lf 11879686289) (lf 11879686289)) (node (lf 14698569923) (lf 1130491477735243802) (lf 14698569923) (lf 14698569923)) (node (lf 8523735119) (lf 8117396137233185439766) (lf 8523735119) (lf 8523735119))) (node (node (lf 52229017165839) (lf 927828393583034398) (lf 52229017165839) (lf 52229017165839)) (node (lf 1515577) (lf 119858847760436) (lf 1515577) (lf 1515577)) (node (lf 104576584816600607743361050) (lf 124807186874428) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 16443547829) (lf 828750297735561248) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 1138823) (lf 8121147449) (lf 972865486348484640) (lf 1138823)) (node (lf 122606352326807) (lf 11543814188) (lf 122606352326807) (lf 122606352326807)) (node (lf 94905178115550791936065562) (lf 9371972909123995729972) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 68725718605909) (lf 138001997496390) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 11476770955) (lf 3227913) (lf 990893079265935416) (lf 11476770955)) (node (lf 8486285992611741450374) (lf 14630838362) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926681079912863791333380) (lf 138553766936676) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 5973352481) (lf 8191020979543525720078) (lf 5973352481) (lf 5973352481))) (node (node (lf 10403094675) (lf 3375413) (lf 10403094675) (lf 10403094675)) (node (lf 8707709976289488486540) (lf 1117018060839911524) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 51132458639373) (lf 1022435872064864268) (lf 51132458639373) (lf 51132458639373)) (node (lf 892971) (lf 7969714097152671875092) (lf 892971) (lf 892971))) (node (node (lf 12550627475) (lf 3457383) (lf 12550627475) (lf 12550627475)) (node (lf 33538930286613) (lf 117659287601196) (lf 33538930286613) (lf 33538930286613)) (node (lf 103367511432038939215151174) (lf 1130512368859136032) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 15839592624) (lf 8191345243114743496726) (lf 15839592624) (lf 15839592624)))) (node (node (node (lf 1155205) (lf 9187586568371679461560) (lf 7969822192339821985828) (lf 1155205)) (node (lf 8191210140627843104918) (lf 981880385204600878) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723570860085) (lf 9298077849736501100602) (lf 68723570860085) (lf 68723570860085)) (node (lf 6376054863) (lf 1130525566756962392) (lf 6376054863) (lf 6376054863))) (node (node (lf 13758505101) (lf 3195157) (lf 972880879511273532) (lf 13758505101)) (node (lf 11879653541) (lf 17046741118) (lf 11879653541) (lf 11879653541)) (node (lf 127007486173379) (lf 9371909871923351961676) (lf 127007486173379) (lf 127007486173379)) (node (lf 107598678076773038304280612) (lf 7231817309306648477710) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 12147957909) (lf 3309885) (lf 12147957909) (lf 12147957909)) (node (lf 105015240155279) (lf 9371720695450234617886) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535523106831) (lf 137998239399950) (lf 44535523106831) (lf 44535523106831)) (node (lf 1958059) (lf 8191246162823429537812) (lf 1958059) (lf 1958059))) (node (node (lf 12684845197) (lf 3473779) (lf 12684845197) (lf 12684845197)) (node (lf 103915996881045) (lf 9371927868729675431980) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804116066455) (lf 990882084619517988) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007219) (lf 7010609509406131847194) (lf 2007219) (lf 2007219)))) (node (node (node (lf 598023) (lf 139104127525053) (lf 8191327236412815376420) (lf 598023)) (node (lf 11476983971) (lf 1035926879268028468) (lf 11476983971) (lf 11476983971)) (node (lf 1135011022429913260) (lf 119860458373196) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 122610245099727) (lf 6936714439023520940044) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 113811198697611) (lf 3408159) (lf 999903577189777470) (lf 113811198697611)) (node (lf 11745452171) (lf 981897977524863054) (lf 11745452171) (lf 11745452171)) (node (lf 5973352521) (lf 9371972923417646891086) (lf 5973352521) (lf 5973352521)) (node (lf 108203214782563297027211302) (lf 7969822180245194080270) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1253401) (lf 3440975) (lf 1253401) (lf 1253401)) (node (lf 26941189365777) (lf 117658348077086) (lf 26941189365777) (lf 26941189365777)) (node (lf 1071978770998018190) (lf 1022401787874983958) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1941709) (lf 6936696430122569564182) (lf 1941709) (lf 1941709))) (node (node (lf 990895282853200012) (lf 3506559) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 12819259559) (lf 9371864819434403758126) (lf 12819259559) (lf 12819259559)) (node (lf 119311374549144) (lf 1130506872911527992) (lf 119311374549144) (lf 119311374549144)) (node (lf 8121131061) (lf 6789140497428692369440) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1646725) (lf 1148555359906676926) (lf 8117450194722365145136) (lf 1646725)) (node (lf 8412490009117514285188) (lf 13690830855) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1144019321196232862) (lf 15435874388) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 6376104017) (lf 7969840193544191967244) (lf 6376104017) (lf 6376104017))) (node (node (lf 5436088337) (lf 3227943) (lf 8191327255104513048646) (lf 5436088337)) (node (lf 103915460059301) (lf 139647037456468) (lf 103915460059301) (lf 103915460059301)) (node (lf 13758980291) (lf 9371981942711529554020) (lf 13758980291) (lf 13758980291)) (node (lf 15638257893) (lf 990869989521752078) (lf 15638257893) (lf 15638257893))) (node (node (lf 12416393365) (lf 3391835) (lf 12416393365) (lf 12416393365)) (node (lf 3557187619) (lf 8043744273325080887326) (lf 3557187619) (lf 3557187619)) (node (lf 51133264076869) (lf 124804905173018) (lf 51133264076869) (lf 51133264076869)) (node (lf 2089199) (lf 7969840199041750106134) (lf 2089199) (lf 2089199))) (node (node (lf 52228882915351) (lf 963857187447488519) (lf 52228882915351) (lf 52228882915351)) (node (lf 1405189058262794264) (lf 138550545711156) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 122610379350171) (lf 1130522266342981692) (lf 122610379350171) (lf 122610379350171)) (node (lf 8121147495) (lf 7010609512704666730528) (lf 8121147495) (lf 8121147495)))))) (node (node (node (node (node (lf 286727) (lf 17114800375) (lf 7231979448788838760480) (lf 286727)) (node (lf 52228882882575) (lf 1026907585519583262) (lf 52228882882575) (lf 52228882882575)) (node (lf 16711622809) (lf 9371873829932193398836) (lf 16711622809) (lf 16711622809)) (node (lf 122610245001371) (lf 124807321092158) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 1646745) (lf 1024121) (lf 8191345257408394657840) (lf 1646745)) (node (lf 56627600613411) (lf 13825531982) (lf 56627600613411) (lf 56627600613411)) (node (lf 14161584323) (lf 125358687682646) (lf 14161584323) (lf 14161584323)) (node (lf 6376071201) (lf 8191210129628363997196) (lf 6376071201) (lf 6376071201))) (node (node (lf 10805715085) (lf 3457325) (lf 1044953867785797712) (lf 10805715085)) (node (lf 130304007577765) (lf 1035945571099918422) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893197963) (lf 1022399588180606988) (lf 13893197963) (lf 13893197963)) (node (lf 136904835915977) (lf 5903633724897170210836) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7969822190145161576596) (lf 3318163) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1532083) (lf 9371972897029367824414) (lf 1532083) (lf 1532083)) (node (lf 102762974726248130400632852) (lf 1130493677161185312) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16040911023) (lf 8117423158830949711894) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1335435) (lf 66527500640313) (lf 8191345248612301635616) (lf 1335435)) (node (lf 105014032031895) (lf 963864887183458348) (lf 105014032031895) (lf 105014032031895)) (node (lf 103916399648939) (lf 117660227125306) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718556749) (lf 1044959921408114758) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 11476885643) (lf 3195149) (lf 7231979464182001549372) (lf 11476885643)) (node (lf 7046766631) (lf 15435874309) (lf 7046766631) (lf 7046766631)) (node (lf 1026930679425286276) (lf 138555109113976) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 843875) (lf 7010438366023221690382) (lf 843875) (lf 843875))) (node (node (lf 14161207443) (lf 3227961) (lf 14161207443) (lf 14161207443)) (node (lf 61027123601455) (lf 1144040757645852679) (lf 61027123601455) (lf 61027123601455)) (node (lf 121509793800333) (lf 1022401787338113038) (lf 121509793800333) (lf 121509793800333)) (node (lf 811051) (lf 738671708118220820) (lf 811051) (lf 811051))) (node (node (lf 102815008776339) (lf 3342697) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916265447603) (lf 138550008840236) (lf 103916265447603) (lf 103916265447603)) (node (lf 119311441748119) (lf 1022438072430329888) (lf 119311441748119) (lf 119311441748119)) (node (lf 974947) (lf 7010483408616565243930) (lf 974947) (lf 974947)))) (node (node (node (lf 188423) (lf 1040507) (lf 8117414159328276348964) (lf 188423)) (node (lf 2214846489) (lf 1144009971790233646) (lf 2214846489) (lf 2214846489)) (node (lf 1423205656064065580) (lf 1026922976333430842) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 8523603999) (lf 5903597691702104670220) (lf 8523603999) (lf 8523603999))) (node (node (lf 43433863667727) (lf 3162391) (lf 8191327249606954909756) (lf 43433863667727)) (node (lf 15637881001) (lf 963882479503720524) (lf 15637881001) (lf 15637881001)) (node (lf 8486466154191170060422) (lf 9371981929517390020684) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 134706081079461) (lf 6789122473134578204686) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 10256777027746147745798) (lf 3227973) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 105015105904783) (lf 8043591150937750011934) (lf 105015105904783) (lf 105015105904783)) (node (lf 100949364644899552838074382) (lf 1022407285298987028) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1663147) (lf 8191345242015231868948) (lf 1663147) (lf 1663147))) (node (node (lf 14832378005) (lf 3219847) (lf 14832378005) (lf 14832378005)) (node (lf 9002857884217955877012) (lf 7527109347266800336942) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061472918) (lf 1022424878693253158) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056419) (lf 7969849208440028119066) (lf 2056419) (lf 2056419)))) (node (node (node (lf 335897) (lf 9335178535360133824700) (lf 8191210143922015158310) (lf 335897)) (node (lf 55528894341157) (lf 1144013269854748679) (lf 55528894341157) (lf 55528894341157)) (node (lf 69823216607263) (lf 139651667968076) (lf 69823216607263) (lf 69823216607263)) (node (lf 140202699612319) (lf 8191093036038052151308) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 7600842271574581174406) (lf 3244321) (lf 8560289153779092930622) (lf 7600842271574581174406)) (node (lf 24741897609229) (lf 1144027563506122757) (lf 24741897609229) (lf 24741897609229)) (node (lf 15638012103) (lf 1135026961187029076) (lf 15638012103) (lf 15638012103)) (node (lf 9076870068535266394310) (lf 846754800640425998) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 2214797333) (lf 3424597) (lf 2214797333) (lf 2214797333)) (node (lf 1369121227708629008) (lf 138549069316126) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1728595) (lf 1022424877619511318) (lf 1728595) (lf 1728595)) (node (lf 16980484301) (lf 8117288050842128351254) (lf 16980484301) (lf 16980484301))) (node (node (lf 18144022454287) (lf 810734803271188510) (lf 18144022454287) (lf 18144022454287)) (node (lf 16577257623) (lf 837768492375031860) (lf 16577257623) (lf 16577257623)) (node (lf 1794139) (lf 1044959920468590648) (lf 1794139) (lf 1794139)) (node (lf 7852564533) (lf 8117306070738196004896) (lf 7852564533) (lf 7852564533))))) (node (node (node (node (lf 286739) (lf 17114783975) (lf 8191210140623480274976) (lf 286739)) (node (lf 86441664369572064459407374) (lf 1134993976442454046) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1531963) (lf 1116991671688134708) (lf 1531963) (lf 1531963)) (node (lf 9224362949183415074970) (lf 1130525565012131902) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 1006739467) (lf 3260675) (lf 8191201146618365050936) (lf 1006739467)) (node (lf 10847144907794660253702) (lf 1106004) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8338874188302428700867) (lf 125358956118106) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6241853521) (lf 999876089399083020) (lf 6241853521) (lf 6241853521))) (node (node (lf 1204243) (lf 3506479) (lf 1204243) (lf 1204243)) (node (lf 103915460010125) (lf 1144031961552699399) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 846753702403866636) (lf 1679437) (lf 1679437)) (node (lf 136904835899593) (lf 8191029990041315360788) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 50031738740763) (lf 3424613) (lf 50031738740763) (lf 50031738740763)) (node (lf 12550824083) (lf 9371756731943835041836) (lf 12550824083) (lf 12550824083)) (node (lf 1761367) (lf 846764697520144416) (lf 1761367) (lf 1761367)) (node (lf 16040927409) (lf 8191237156723686408214) (lf 16040927409) (lf 16040927409)))) (node (node (node (lf 1597603) (lf 136905641238745) (lf 6936768495413189017636) (lf 1597603)) (node (lf 122608365592731) (lf 837765197128482862) (lf 122608365592731) (lf 122608365592731)) (node (lf 9224227824150620029098) (lf 136351925076026) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980353229) (lf 138003473989712) (lf 16980353229) (lf 16980353229))) (node (node (lf 9887652990688889487364) (lf 3326221) (lf 882808886426894396) (lf 9887652990688889487364)) (node (lf 3825606697) (lf 16644087928) (lf 3825606697) (lf 3825606697)) (node (lf 56630687948871) (lf 9371873843126332932172) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892579) (lf 7969669057857863204878) (lf 1892579) (lf 1892579))) (node (node (lf 1220629) (lf 3359035) (lf 1220629) (lf 1220629)) (node (lf 91277957943849737030778894) (lf 1144050653854679160) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 990904631520952460) (lf 1022413881966198798) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1941731) (lf 7969822183543728963604) (lf 1941731) (lf 1941731))) (node (node (lf 10805797013) (lf 3506539) (lf 10805797013) (lf 10805797013)) (node (lf 103915996995733) (lf 9371864818334892130348) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804250415303) (lf 1044959918857977888) (lf 135804250415303) (lf 135804250415303)) (node (lf 811059) (lf 8117288053041151606810) (lf 811059) (lf 811059)))) (node (node (node (lf 1237127) (lf 2089211) (lf 8117423166527531106340) (lf 1237127)) (node (lf 88521290481808) (lf 12080021511) (lf 88521290481808) (lf 88521290481808)) (node (lf 12685107373) (lf 9371927876426256826426) (lf 12685107373) (lf 12685107373)) (node (lf 69825364451407) (lf 5903633720499123699724) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 96216999387275) (lf 3293463) (lf 7305793463174249873470) (lf 96216999387275)) (node (lf 3959808043) (lf 1117004866834595916) (lf 3959808043) (lf 3959808043)) (node (lf 4899528773) (lf 9150548944137946316878) (lf 4899528773) (lf 4899528773)) (node (lf 9003074085041039229092) (lf 720654011073822734) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 10671562903) (lf 3260743) (lf 10671562903) (lf 10671562903)) (node (lf 7010555477762724118670) (lf 7600896314765679738910) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122609439662223) (lf 1130506870495608852) (lf 122609439662223) (lf 122609439662223)) (node (lf 7315693645) (lf 7010456384819777716246) (lf 7315693645) (lf 7315693645))) (node (node (lf 12684796045) (lf 3473789) (lf 12684796045) (lf 12684796045)) (node (lf 12416606359) (lf 117659421818926) (lf 12416606359) (lf 12416606359)) (node (lf 66526426882133) (lf 999890383385903142) (lf 66526426882133) (lf 66526426882133)) (node (lf 1859763) (lf 8191246166121964421146) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1187975) (lf 69826975227999) (lf 8191327237512327004198) (lf 1187975)) (node (lf 99517413499043) (lf 963872583764852794) (lf 99517413499043) (lf 99517413499043)) (node (lf 105015911243935) (lf 125358150811726) (lf 105015911243935) (lf 105015911243935)) (node (lf 140202699514015) (lf 8191147079233580695564) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 2214731791) (lf 3178789) (lf 8560262135479863541828) (lf 2214731791)) (node (lf 59927477755949) (lf 117656670355540) (lf 59927477755949) (lf 59927477755949)) (node (lf 1663051) (lf 9371927891819419615318) (lf 1663051) (lf 1663051)) (node (lf 9076870067985174806694) (lf 7969849201842958352398) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5972959257) (lf 3408215) (lf 5972959257) (lf 5972959257)) (node (lf 11879702697) (lf 9371864810638310735902) (lf 11879702697) (lf 11879702697)) (node (lf 14698602707) (lf 1130525562327777302) (lf 14698602707) (lf 14698602707)) (node (lf 8523735143) (lf 8191102048734865047574) (lf 8523735143) (lf 8523735143))) (node (node (lf 34636831121431) (lf 10603446279) (lf 34636831121431) (lf 34636831121431)) (node (lf 1107986675349635222) (lf 113261777895476) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 104576584825608357357961290) (lf 891816086956720188) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16712114357) (lf 7969786161343779700768) (lf 16712114357) (lf 16712114357))))) (node (node (node (node (lf 1204357) (lf 2023655) (lf 8117450185926272122912) (lf 1204357)) (node (lf 122606352326811) (lf 1144001175831429150) (lf 122606352326811) (lf 122606352326811)) (node (lf 94905178124558541550665770) (lf 9298140896832749518900) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6241869901) (lf 1022438074846249028) (lf 6241869901) (lf 6241869901))) (node (node (lf 5033385995) (lf 3383707) (lf 8117450199120411656248) (lf 5033385995)) (node (lf 11745419427) (lf 14630469637) (lf 11745419427) (lf 11745419427)) (node (lf 55531042054213) (lf 139652607492186) (lf 55531042054213) (lf 55531042054213)) (node (lf 6241787937) (lf 5682263785514463297550) (lf 6241787937) (lf 6241787937))) (node (node (lf 1812127763) (lf 3260721) (lf 1812127763) (lf 1812127763)) (node (lf 6936768500368374268044) (lf 1144034161046044762) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 51132727140421) (lf 1022425976460066828) (lf 51132727140421) (lf 51132727140421)) (node (lf 9150634525732254580904) (lf 6789122476433113088020) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10671579275) (lf 3359079) (lf 10671579275) (lf 10671579275)) (node (lf 33538661834773) (lf 112161729380396) (lf 33538661834773) (lf 33538661834773)) (node (lf 52232775720983) (lf 1022421579755667488) (lf 52232775720983) (lf 52232775720983)) (node (lf 130857723297968) (lf 990874387568263190) (lf 130857723297968) (lf 130857723297968)))) (node (node (node (lf 172037) (lf 1121531563521933528) (lf 6936804524210208047140) (lf 172037)) (node (lf 122608365592719) (lf 918829990421299246) (lf 122608365592719) (lf 122608365592719)) (node (lf 9224227823600260169882) (lf 918836584202731578) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6376087631) (lf 990910671921840216) (lf 6376087631) (lf 6376087631))) (node (node (lf 11610988683) (lf 3293455) (lf 891816085681651772) (lf 11610988683)) (node (lf 11879653543) (lf 16912449543) (lf 11879653543) (lf 11879653543)) (node (lf 118211393167559) (lf 1117004865827668044) (lf 118211393167559) (lf 118211393167559)) (node (lf 59930430971941) (lf 6789095451536813932558) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 10182981059645284720644) (lf 3506491) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 105015240155303) (lf 6420241643651337650206) (lf 105015240155303) (lf 105015240155303)) (node (lf 1062970472097415308) (lf 1130506870092955662) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1958115) (lf 8117423157731438084116) (lf 1958115) (lf 1958115))) (node (node (lf 10403094669) (lf 3359091) (lf 10403094669) (lf 10403094669)) (node (lf 101716973625493) (lf 1144008871808499756) (lf 101716973625493) (lf 101716973625493)) (node (lf 118211661586583) (lf 1130506871569350692) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056437) (lf 8191147086930162090010) (lf 2056437) (lf 2056437)))) (node (node (node (lf 139271) (lf 8389500989) (lf 972867685371740196) (lf 139271)) (node (lf 11208532131) (lf 98965106884660) (lf 11208532131) (lf 11208532131)) (node (lf 139100905971885) (lf 113263388508236) (lf 139100905971885) (lf 139100905971885)) (node (lf 52232641437727) (lf 720652911562194956) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 113811198713999) (lf 3244315) (lf 8191246185913173721150) (lf 113811198713999)) (node (lf 11611234443) (lf 963883578881130574) (lf 11611234443) (lf 11611234443)) (node (lf 5436416069) (lf 9298140911126400680014) (lf 5436416069) (lf 5436416069)) (node (lf 65428391796839) (lf 6936714440123032567822) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 14429642899) (lf 3457357) (lf 14429642899) (lf 14429642899)) (node (lf 8781505959783715618958) (lf 112160789856286) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 999912930287337614) (lf 1022438071625023508) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7315497005) (lf 8117261029244364079126) (lf 7315497005) (lf 7315497005))) (node (node (lf 846764701211852940) (lf 3408255) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 12416508055) (lf 136351119769646) (lf 12416508055) (lf 12416508055)) (node (lf 136903762043081) (lf 124806381568048) (lf 136903762043081) (lf 136903762043081)) (node (lf 8389599349) (lf 8117540254620284813338) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1187973) (lf 1148555360443678942) (lf 7969840213335401267248) (lf 1187973)) (node (lf 125906229469349) (lf 1144016568389681159) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325167) (lf 14362001492) (lf 17114325167) (lf 17114325167)) (node (lf 1144036915530023070) (lf 8117396131735627300876) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 3288473613) (lf 3309861) (lf 999907975236288582) (lf 3288473613)) (node (lf 97318390292645) (lf 136348368306260) (lf 97318390292645) (lf 97318390292645)) (node (lf 5167996939) (lf 9298194960918998990938) (lf 5167996939) (lf 5167996939)) (node (lf 108807751456828358694338600) (lf 8117459183229922230286) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 12416393367) (lf 3211609) (lf 12416393367) (lf 12416393367)) (node (lf 797232803100295312) (lf 9371873817837565493278) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14698569875) (lf 846761398985261082) (lf 14698569875) (lf 14698569875)) (node (lf 8523735087) (lf 8191183113528157863958) (lf 8523735087) (lf 8523735087))) (node (node (lf 52231030448159) (lf 927828393717252126) (lf 52231030448159) (lf 52231030448159)) (node (lf 1405154423310975000) (lf 125356405981236) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 104576584825607806998102042) (lf 138001326407740) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1135043461982748852) (lf 7969822190140798730272) (lf 1135043461982748852) (lf 1135043461982748852))))) (node (node (node (node (lf 1204359) (lf 66528440295481) (lf 990879885126402080) (lf 1204359)) (node (lf 105014166282383) (lf 11543085063) (lf 105014166282383) (lf 105014166282383)) (node (lf 94905178124557991190806554) (lf 9372080995515052818484) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725718605901) (lf 1022435875957178438) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 13624254603) (lf 3260681) (lf 999900278654894136) (lf 13624254603)) (node (lf 1384489) (lf 15301640197) (lf 1384489) (lf 1384489)) (node (lf 97926681115941660810297348) (lf 139653278580836) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 729121) (lf 5682272792713718054926) (lf 729121) (lf 729121))) (node (node (lf 12013707411) (lf 3424565) (lf 12013707411) (lf 12013707411)) (node (lf 8707709974640019669132) (lf 1117018059967332359) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947140) (lf 1022438071088152588) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909411) (lf 8117288049742616723476) (lf 909411) (lf 909411))) (node (node (lf 14698111123) (lf 3506535) (lf 14698111123) (lf 14698111123)) (node (lf 31339638464533) (lf 119858310889516) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151126) (lf 124805307826208) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 958563) (lf 8560280124589605617686) (lf 958563) (lf 958563)))) (node (node (node (lf 1220741) (lf 1121531562716496056) (lf 7010609514903689986084) (lf 1220741)) (node (lf 8191210140627843104910) (lf 981880382318559239) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 68723570860077) (lf 9371864826031473524794) (lf 68723570860077) (lf 68723570860077)) (node (lf 8523604055) (lf 1044959922616074328) (lf 8523604055) (lf 8523604055))) (node (node (lf 112711552868493) (lf 3227925) (lf 990895278289190972) (lf 112711552868493)) (node (lf 12416524453) (lf 17046683655) (lf 12416524453) (lf 12416524453)) (node (lf 127008023044291) (lf 8412697194487219961932) (lf 127008023044291) (lf 127008023044291)) (node (lf 107598678076771388835266596) (lf 693632413309550606) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 810731505810817156) (lf 3350935) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 131404458762415) (lf 6641611579735509680158) (lf 131404458762415) (lf 131404458762415)) (node (lf 52232238784527) (lf 972855591482097678) (lf 52232238784527) (lf 52232238784527)) (node (lf 1859787) (lf 972858889278717972) (lf 1859787) (lf 1859787))) (node (node (lf 14832328845) (lf 3506547) (lf 14832328845) (lf 14832328845)) (node (lf 6936804533563976614036) (lf 9372080991117006307372) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061571270) (lf 1022438072698765348) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056439) (lf 846761397710192666) (lf 2056439) (lf 2056439)))) (node (node (node (lf 204805) (lf 1139548161054703836) (lf 8191345250811324891172) (lf 204805)) (node (lf 8338730055520019054755) (lf 1035926877187244039) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1564735) (lf 125358016593996) (lf 1564735) (lf 1564735)) (node (lf 140202699612375) (lf 7010501415318493364236) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 113811198828687) (lf 3490079) (lf 1044939574134571070) (lf 113811198828687)) (node (lf 12550758563) (lf 1026933973664432206) (lf 12550758563) (lf 12550758563)) (node (lf 7047094345) (lf 9298194954321929224270) (lf 7047094345) (lf 7047094345)) (node (lf 131407277777063) (lf 8117396132835138928654) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1677910037) (lf 3457359) (lf 1677910037) (lf 1677910037)) (node (lf 11215841098488869093392) (lf 119857371365406) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8781650092016033906830) (lf 1022405086409916438) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1941677) (lf 7010483406417541988374) (lf 1941677) (lf 1941677))) (node (node (lf 990895282450497676) (lf 3539327) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 12819259543) (lf 9298086850338686091310) (lf 12819259543) (lf 12819259543)) (node (lf 136354006220952) (lf 1022424879901212728) (lf 136354006220952) (lf 136354006220952)) (node (lf 8389566565) (lf 6936714450018637217824) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1253521) (lf 9408965512754617893054) (lf 8191246178216592326704) (lf 1253521)) (node (lf 8412526037914533249156) (lf 13691314252) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4765294659) (lf 16643981396) (lf 4765294659) (lf 4765294659)) (node (lf 778333) (lf 8191201122429109239820) (lf 778333) (lf 778333))) (node (node (lf 5436219409) (lf 3309863) (lf 8560262136579375169606) (lf 5436219409)) (node (lf 95119232770189) (lf 981902375437156438) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698520779) (lf 9372081021903331885156) (lf 14698520779) (lf 14698520779)) (node (lf 136904835916005) (lf 8117540248023215046670) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14563877013) (lf 3440987) (lf 14563877013) (lf 14563877013)) (node (lf 1482931) (lf 9371909846634584522782) (lf 1482931) (lf 1482931)) (node (lf 48933972254741) (lf 1022438072027676698) (lf 48933972254741) (lf 48933972254741)) (node (lf 1958095) (lf 8117414151631694954518) (lf 1958095) (lf 1958095))) (node (node (lf 34636696870927) (lf 963857190736281630) (lf 34636696870927) (lf 34636696870927)) (node (lf 12416622761) (lf 139650057355316) (lf 12416622761) (lf 12416622761)) (node (lf 121510733439131) (lf 990895278759051324) (lf 121510733439131) (lf 121510733439131)) (node (lf 8121147479) (lf 846764696245076000) (lf 8121147479) (lf 8121147479)))))) (node (node (node (node (node (lf 548871) (lf 16712130791) (lf 855771895499833376) (lf 548871)) (node (lf 52231030431767) (lf 1035914782559158279) (lf 52231030431767) (lf 52231030431767)) (node (lf 136901614280873) (lf 963869282075836468) (lf 136901614280873) (lf 136901614280873)) (node (lf 9224371956933029675210) (lf 138001460625470) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 1646761) (lf 3162371) (lf 7231970454783723536440) (lf 1646761)) (node (lf 10846892702916925472774) (lf 688133) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13624729795) (lf 136353804124246) (lf 13624729795) (lf 13624729795)) (node (lf 778321) (lf 8117450174931155845132) (lf 778321) (lf 778321))) (node (node (lf 11879456909) (lf 3522861) (lf 999920069864292432) (lf 11879456909)) (node (lf 103915728511117) (lf 1117010364258517078) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698504387) (lf 1022401787203895308) (lf 14698504387) (lf 14698504387)) (node (lf 136904835915945) (lf 6936651393026784149524) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1269787) (lf 3473761) (lf 1269787) (lf 1269787)) (node (lf 1466531) (lf 9372080983420424912926) (lf 1466531) (lf 1466531)) (node (lf 102762974708232082422267924) (lf 1022408385615937568) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17114718415) (lf 8191210135125922136086) (lf 17114718415) (lf 17114718415)))) (node (node (node (lf 1597579) (lf 136905775456473) (lf 8560289137286418513952) (lf 1597579)) (node (lf 122606218076311) (lf 1116987274514333740) (lf 122606218076311) (lf 122606218076311)) (node (lf 105015911276715) (lf 119859250413626) (lf 105015911276715) (lf 105015911276715)) (node (lf 139103053766861) (lf 124809065988176) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 13624369291) (lf 3244301) (lf 855787288662622268) (lf 13624369291)) (node (lf 3288670245) (lf 15436128358) (lf 3288670245) (lf 3288670245)) (node (lf 1026932878448541828) (lf 139654620758136) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 811075) (lf 7231799294908138962958) (lf 811075) (lf 811075))) (node (node (lf 12013756563) (lf 3277113) (lf 12013756563) (lf 12013756563)) (node (lf 34637770711055) (lf 1144040758250029158) (lf 34637770711055) (lf 34637770711055)) (node (lf 130305886822541) (lf 1022405085873045518) (lf 130305886822541) (lf 130305886822541)) (node (lf 614443) (lf 7969732111551181389844) (lf 614443) (lf 614443))) (node (node (lf 102815008776331) (lf 3359083) (lf 102815008776331) (lf 102815008776331)) (node (lf 101716973740197) (lf 139649520484396) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610110881991) (lf 1130524463487221792) (lf 122610110881991) (lf 122610110881991)) (node (lf 974931) (lf 7231844337501482516506) (lf 974931) (lf 974931)))) (node (node (node (lf 319495) (lf 1007707) (lf 8191201135623248773156) (lf 319495)) (node (lf 1297054836638023696) (lf 1144009971319816199) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 103916399665325) (lf 1144016568389894202) (lf 103916399665325) (lf 103916399665325)) (node (lf 52232909938767) (lf 639588118269378572) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 81604190059559036492267526) (lf 3211543) (lf 8191345264005464424508) (lf 81604190059559036492267526)) (node (lf 1400875) (lf 1026932871938015239) (lf 1400875) (lf 1400875)) (node (lf 8486466157489772093574) (lf 9372081008709192351820) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 130307497435301) (lf 6936696425724523053070) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 10256777031044749778950) (lf 3293509) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 105015105872015) (lf 9371756724247253647390) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609439695047) (lf 1022418280415428628) (lf 122609439695047) (lf 122609439695047)) (node (lf 9224444023323630321834) (lf 5903651740395191353366) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12684894349) (lf 3375485) (lf 12684894349) (lf 12684894349)) (node (lf 9002857885867424645268) (lf 9371783754641110941742) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798001593970114710) (lf 124805710479398) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056403) (lf 8117423161029972967450) (lf 2056403) (lf 2056403)))) (node (node (node (lf 598041) (lf 2089087) (lf 8191237165519779430438) (lf 598041)) (node (lf 88253503491431971867082756) (lf 12483338298) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819325103) (lf 13825114190) (lf 12819325103) (lf 12819325103)) (node (lf 140202699579599) (lf 8191102043237306908684) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 7600842271574514024582) (lf 3277089) (lf 8191246189211708604484) (lf 7600842271574514024582)) (node (lf 33538393350181) (lf 1144027563976278094) (lf 33538393350181) (lf 33538393350181)) (node (lf 14564270277) (lf 1135033558256894036) (lf 14564270277) (lf 14564270277)) (node (lf 9076870068535266394278) (lf 7969840194643703595022) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 3825410069) (lf 3473749) (lf 3825410069) (lf 3825410069)) (node (lf 97318524526761) (lf 139648580960286) (lf 97318524526761) (lf 97318524526761)) (node (lf 5839167571) (lf 124804636737558) (lf 5839167571) (lf 5839167571)) (node (lf 16980484269) (lf 8191075027137100775446) (lf 16980484269) (lf 16980484269))) (node (node (lf 34636831121435) (lf 810734797835190279) (lf 34636831121435) (lf 34636831121435)) (node (lf 855785096216887446) (lf 8412553066105004310580) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 52232909905995) (lf 855787289937690684) (lf 52232909905995) (lf 52232909905995)) (node (lf 7852433461) (lf 8191093047033168429088) (lf 7852433461) (lf 7852433461))))) (node (node (node (node (lf 548899) (lf 17114783959) (lf 8560145022098342395936) (lf 548899)) (node (lf 88521357615255) (lf 1134993975837704199) (lf 88521357615255) (lf 88521357615255)) (node (lf 34638710399003) (lf 1135006070466052148) (lf 34638710399003) (lf 34638710399003)) (node (lf 9224371956382669815962) (lf 1022425980218163268) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 1812045835) (lf 3416479) (lf 8117423177522647384120) (lf 1812045835)) (node (lf 10847144907794593103878) (lf 14362001413) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1613893) (lf 126458467762266) (lf 1613893) (lf 1613893)) (node (lf 761945) (lf 8191327223218675843084) (lf 761945) (lf 761945))) (node (node (lf 1543675923) (lf 3522863) (lf 1543675923) (lf 1543675923)) (node (lf 130304812884133) (lf 1144031962157006934) (lf 130304812884133) (lf 130304812884133)) (node (lf 51132458688581) (lf 1022420478901846028) (lf 51132458688581) (lf 51132458688581)) (node (lf 136904835899561) (lf 5903651739295679725588) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10404224882845061103626) (lf 3457381) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1482805) (lf 102266124582956) (lf 1482805) (lf 1482805)) (node (lf 52232775721043) (lf 1022420480244023328) (lf 52232775721043) (lf 52232775721043)) (node (lf 15906709681) (lf 8117459187627968741398) (lf 15906709681) (lf 15906709681)))) (node (node (node (lf 7158066364012550996100) (lf 136905641238713) (lf 7010555471708161441828) (lf 7158066364012550996100)) (node (lf 105014031999119) (lf 11678031918) (lf 105014031999119) (lf 105014031999119)) (node (lf 9224227824150620029082) (lf 138550948364346) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138553297944780) (lf 124809468690512) (lf 138553297944780) (lf 138553297944780))) (node (node (lf 9887797105876965343236) (lf 3211535) (lf 8117450201319434911804) (lf 9887797105876965343236)) (node (lf 7046832169) (lf 16644104312) (lf 7046832169) (lf 7046832169)) (node (lf 98530627489893313900199942) (lf 981896874993287244) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859779) (lf 8117243010447808053262) (lf 1859779) (lf 1859779))) (node (node (lf 46732801155093) (lf 3391803) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318524510375) (lf 1144052852743716988) (lf 97318524510375) (lf 97318524510375)) (node (lf 1062962225558880396) (lf 1130504671069667342) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056429) (lf 846758099175309332) (lf 2056429) (lf 2056429))) (node (node (lf 10805797005) (lf 3539307) (lf 10805797005) (lf 10805797005)) (node (lf 99517816152213) (lf 9371873825534146887724) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441649815) (lf 1022418281489170468) (lf 119311441649815) (lf 119311441649815)) (node (lf 679987) (lf 8191075029336124031002) (lf 679987) (lf 679987)))) (node (node (node (lf 1368199) (lf 2056411) (lf 8191210142822503530532) (lf 1368199)) (node (lf 1335331) (lf 12080701492) (lf 1335331) (lf 1335331)) (node (lf 139100906021037) (lf 9298185936127558189114) (lf 139100906021037) (lf 139100906021037)) (node (lf 52232909873183) (lf 8117243009348296425484) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 113809185431691) (lf 3326231) (lf 882809985938522174) (lf 113809185431691)) (node (lf 11745468587) (lf 1135019265344110668) (lf 11745468587) (lf 11745468587)) (node (lf 5436416071) (lf 9371909873022863589454) (lf 5436416071) (lf 5436416071)) (node (lf 9003056068993060733092) (lf 7969714093854136991758) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 14429659287) (lf 3293511) (lf 14429659287) (lf 14429659287)) (node (lf 8781505959783715651750) (lf 837756397747126302) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131405532684431) (lf 1022424877485293588) (lf 131405532684431) (lf 131405532684431)) (node (lf 7315693613) (lf 7231817313704694988822) (lf 7315693613) (lf 7315693613))) (node (node (lf 14832279693) (lf 3506557) (lf 14832279693) (lf 14832279693)) (node (lf 12819308711) (lf 119858445107246) (lf 12819308711) (lf 12819308711)) (node (lf 8120901719) (lf 1130525563401519142) (lf 8120901719) (lf 8120901719)) (node (lf 1728691) (lf 972862187813601306) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1253511) (lf 69826975227967) (lf 8191345251910836518950) (lf 1253511)) (node (lf 125905692565667) (lf 963872580610506759) (lf 125905692565667) (lf 125905692565667)) (node (lf 140200551866543) (lf 136353267253326) (lf 140200551866543) (lf 140200551866543)) (node (lf 1144036915530088654) (lf 6936804511016068513804) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 3288473615) (lf 3195173) (lf 8191345268403510935620) (lf 3288473615)) (node (lf 33538124849165) (lf 117656804573268) (lf 33538124849165) (lf 33538124849165)) (node (lf 5302231115) (lf 9372081014206750490710) (lf 5302231115) (lf 5302231115)) (node (lf 1908841) (lf 8117423154432903200782) (lf 1908841) (lf 1908841))) (node (node (lf 5973155865) (lf 3424599) (lf 5973155865) (lf 5973155865)) (node (lf 11879702673) (lf 7896134291938117009438) (lf 11879702673) (lf 11879702673)) (node (lf 14430134467) (lf 1044959918186889238) (lf 14430134467) (lf 14430134467)) (node (lf 7449927759) (lf 8191147084731138834454) (lf 7449927759) (lf 7449927759))) (node (node (lf 52229017165847) (lf 10604306462) (lf 52229017165847) (lf 52229017165847)) (node (lf 1107989974287171734) (lf 12080283700) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 104576584825608357357961242) (lf 1130512370738184252) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980549861) (lf 8191147090228696973344) (lf 16980549861) (lf 16980549861))))) (node (node (node (node (lf 1335429) (lf 2023639) (lf 8191237162221244547104) (lf 1335429)) (node (lf 88521357582479) (lf 810742499986800684) (lf 88521357582479) (lf 88521357582479)) (node (lf 94905178124558541550665754) (lf 9371927873127721943092) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389369947) (lf 1022439174357893188) (lf 8389369947) (lf 8389369947))) (node (node (lf 9597722763) (lf 3178761) (lf 8191246182614638837816) (lf 9597722763)) (node (lf 15503515811) (lf 14630821978) (lf 15503515811) (lf 15503515811)) (node (lf 55531042086981) (lf 126459138850916) (lf 55531042086981) (lf 55531042086981)) (node (lf 761889) (lf 5903624714399380570126) (lf 761889) (lf 761889))) (node (node (lf 5570256915) (lf 3309873) (lf 5570256915) (lf 5570256915)) (node (lf 8707709976289488486564) (lf 1144034160575987719) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388872717) (lf 124803965648908) (lf 44535388872717) (lf 44535388872717)) (node (lf 893027) (lf 6936696429023057936404) (lf 893027) (lf 893027))) (node (node (lf 12550660251) (lf 3408231) (lf 12550660251) (lf 12550660251)) (node (lf 29140480991253) (lf 113261241024556) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106488855) (lf 1130507970812559392) (lf 48934106488855) (lf 48934106488855)) (node (lf 15973843120) (lf 999881586957221910) (lf 15973843120) (lf 15973843120)))) (node (node (node (lf 303109) (lf 1121531563521933496) (lf 7231952429390097743908) (lf 303109)) (node (lf 7010483411371519295630) (lf 963865986695086126) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1548349) (lf 8043699252721969889338) (lf 1548349) (lf 1548349)) (node (lf 8523604059) (lf 1022438076188426328) (lf 8523604059) (lf 8523604059))) (node (node (lf 13758472331) (lf 3326223) (lf 8117459208518689669180) (lf 13758472331)) (node (lf 12416524455) (lf 16912539772) (lf 12416524455) (lf 12416524455)) (node (lf 127007486189767) (lf 1135019264605585484) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731139018789) (lf 6936669404126758780942) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10268876947) (lf 3522875) (lf 10268876947) (lf 10268876947)) (node (lf 97318524477583) (lf 94568603549726) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695823) (lf 1022424877082640398) (lf 1695823) (lf 1695823)) (node (lf 2056431) (lf 8191210134026410508308) (lf 2056431) (lf 2056431))) (node (node (lf 12684845205) (lf 3391859) (lf 12684845205) (lf 12684845205)) (node (lf 134702591025317) (lf 9371909854331165917228) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804653068487) (lf 1022424878559035428) (lf 135804653068487) (lf 135804653068487)) (node (lf 2007267) (lf 7969822186842263846938) (lf 2007267) (lf 2007267)))) (node (node (node (lf 204807) (lf 8389369917) (lf 999889283538616356) (lf 204807)) (node (lf 11476967587) (lf 963869285229969460) (lf 11476967587) (lf 11476967587)) (node (lf 16980091061) (lf 13690896460) (lf 16980091061) (lf 16980091061)) (node (lf 69825364418591) (lf 8117288045344570212364) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 96217938911371) (lf 3277083) (lf 972881979022901310) (lf 96217938911371)) (node (lf 11745452195) (lf 963883579015348302) (lf 11745452195) (lf 11745452195)) (node (lf 5973286981) (lf 9371927887421373104206) (lf 5973286981) (lf 5973286981)) (node (lf 57731273252903) (lf 8191147080333092323342) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14429708439) (lf 3490125) (lf 14429708439) (lf 14429708439)) (node (lf 8781505959233624260750) (lf 113260301500446) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071970524325265550) (lf 1022439171136667668) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1941733) (lf 8191048005539336503318) (lf 1941733) (lf 1941733))) (node (node (lf 990879889287708812) (lf 3441023) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 16577405095) (lf 138550143057966) (lf 16577405095) (lf 16577405095)) (node (lf 136903762043033) (lf 846777891659677752) (lf 136903762043033) (lf 136903762043033)) (node (lf 8121131109) (lf 8191327230915257237530) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1253509) (lf 1148555360443678910) (lf 8191201142220318539824) (lf 1253509)) (node (lf 125906229502117) (lf 13690830853) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325151) (lf 14630469716) (lf 17114325151) (lf 17114325151)) (node (lf 1144036915261587614) (lf 7010609501709550452748) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 5435957261) (lf 3162407) (lf 1044943972181082182) (lf 5435957261)) (node (lf 103915728511147) (lf 138547525812308) (lf 103915728511147) (lf 103915728511147)) (node (lf 6107553867) (lf 9371981937213971415130) (lf 6107553867) (lf 6107553867)) (node (lf 13282196222757367775272) (lf 8191246159524894654478) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 14563877015) (lf 3342681) (lf 14563877015) (lf 14563877015)) (node (lf 1466419) (lf 1026907583170641950) (lf 1466419) (lf 1466419)) (node (lf 981902380672499858) (lf 1130507970409906202) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7449731119) (lf 7010609507207108591638) (lf 7449731119) (lf 7449731119))) (node (node (lf 17044242358287) (lf 86870478979102) (lf 17044242358287) (lf 17044242358287)) (node (lf 1405189058262892568) (lf 126455917625396) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 122610379350227) (lf 972880880249536572) (lf 122610379350227) (lf 122610379350227)) (node (lf 2023543) (lf 8117396142730743578656) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1335431) (lf 8121032793) (lf 999887084515360800) (lf 1335431)) (node (lf 122606352326799) (lf 11543830572) (lf 122606352326799) (lf 122606352326799)) (node (lf 105016045559987) (lf 112162668904506) (lf 105016045559987) (lf 105016045559987)) (node (lf 6241820749) (lf 1130522267014070342) (lf 6241820749) (lf 6241820749))) (node (node (lf 10403045515) (lf 3293449) (lf 8117540271112959230008) (lf 10403045515)) (node (lf 2751782949) (lf 15301910628) (lf 2751782949) (lf 2751782949)) (node (lf 125907840311491) (lf 136354877866086) (lf 125907840311491) (lf 125907840311491)) (node (lf 663585) (lf 5903633721598635327502) (lf 663585) (lf 663585))) (node (node (lf 14161191059) (lf 3473717) (lf 14161191059) (lf 14161191059)) (node (lf 8707709976289488437388) (lf 1144039658604183652) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939107644646129676) (lf 1022439170599796748) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 909387) (lf 8191075026037589147668) (lf 909387) (lf 909387))) (node (node (lf 12550627467) (lf 3178857) (lf 12550627467) (lf 12550627467)) (node (lf 33538661720085) (lf 125355869110316) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038389123694614) (lf 137999447359520) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 958547) (lf 8560289131788860375062) (lf 958547) (lf 958547)))) (node (node (node (lf 1351813) (lf 1121530463204868280) (lf 7231970443788607258660) (lf 1351813)) (node (lf 8191210140627843072142) (lf 1026916381478387758) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 68723570810925) (lf 927843783457488954) (lf 68723570810925) (lf 68723570810925)) (node (lf 6376054815) (lf 999920070199853148) (lf 6376054815) (lf 6376054815))) (node (node (lf 13758734477) (lf 3277077) (lf 999902477678149692) (lf 13758734477)) (node (lf 15637749925) (lf 17046757502) (lf 15637749925) (lf 15637749925)) (node (lf 127008023109831) (lf 9298140910026889052236) (lf 127008023109831) (lf 127008023109831)) (node (lf 130307766132901) (lf 7969687072256372719630) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1237015) (lf 3547567) (lf 1237015) (lf 1237015)) (node (lf 131403519221903) (lf 95668115193886) (lf 131403519221903) (lf 131403519221903)) (node (lf 52232104501263) (lf 1022438071222370318) (lf 52232104501263) (lf 52232104501263)) (node (lf 1859755) (lf 990873288056635412) (lf 1859755) (lf 1859755))) (node (node (lf 14832607387) (lf 3252619) (lf 14832607387) (lf 14832607387)) (node (lf 9002857885867424759972) (lf 6862999539014284247086) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8191327264458147414166) (lf 1022439172210409508) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023651) (lf 7969840201240773361690) (lf 2023651) (lf 2023651)))) (node (node (node (lf 204817) (lf 1139548161054703804) (lf 8191147093527231856678) (lf 204817)) (node (lf 1351717) (lf 1116991672560844852) (lf 1351717) (lf 1351717)) (node (lf 34638576082975) (lf 126457528238156) (lf 34638576082975) (lf 34638576082975)) (node (lf 122610245099679) (lf 7231862344203410636812) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 6420178585566483398790) (lf 3522847) (lf 8117540274411494113342) (lf 6420178585566483398790)) (node (lf 12550758539) (lf 1035941172919189582) (lf 12550758539) (lf 12550758539)) (node (lf 7047159881) (lf 9372081009808703979598) (lf 7047159881) (lf 7047159881)) (node (lf 135805324288167) (lf 8191183109130111352846) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 2214797335) (lf 3490127) (lf 2214797335) (lf 2214797335)) (node (lf 11215841098488869093392) (lf 125354929586206) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5436465229) (lf 846759199962005526) (lf 5436465229) (lf 5436465229)) (node (lf 16980484325) (lf 7231844335302459260950) (lf 16980484325) (lf 16980484325))) (node (node (lf 990895282853150860) (lf 1089543) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 12013854871) (lf 9298140893534214635566) (lf 12013854871) (lf 12013854871)) (node (lf 1117012018962432152) (lf 124806918438968) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8389566549) (lf 7010501426313609642016) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1384593) (lf 8523849849) (lf 972874282441506864) (lf 1384593)) (node (lf 8412526040113556504708) (lf 13825064965) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5570650179) (lf 16912449620) (lf 5570650179) (lf 5570650179)) (node (lf 6376103969) (lf 8560136003903971360780) (lf 6376103969) (lf 6376103969))) (node (node (lf 9731956877) (lf 3326247) (lf 8191345269503022563398) (lf 9731956877)) (node (lf 103915460059277) (lf 1026938371710943318) (lf 103915460059277) (lf 103915460059277)) (node (lf 13758980235) (lf 138001326563388) (lf 13758980235) (lf 13758980235)) (node (lf 16712016103) (lf 8191327224318187470862) (lf 16712016103) (lf 16712016103))) (node (node (lf 12416458905) (lf 3473755) (lf 12416458905) (lf 12416458905)) (node (lf 12550840499) (lf 8412697169198452523038) (lf 12550840499) (lf 12550840499)) (node (lf 51132995510293) (lf 1022439171539320858) (lf 51132995510293) (lf 51132995510293)) (node (lf 1958063) (lf 8191201127926667378710) (lf 1958063) (lf 1958063))) (node (node (lf 52228882915343) (lf 981871589111578654) (lf 52228882915343) (lf 52228882915343)) (node (lf 12416622745) (lf 8043699249423435006004) (lf 12416622745) (lf 12416622745)) (node (lf 121510733373595) (lf 999902478013808700) (lf 121510733373595) (lf 121510733373595)) (node (lf 8523800679) (lf 7969840204539308245024) (lf 8523800679) (lf 8523800679)))))))
set_option maxRecDepth 524288 in
private def p34466 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x497e0818088a35749c442886370f7a1f244199273185e381e93892690e2649e441987c90f7a46ac703846124be02241b78bd6a35749a4938871324f249fc93a828306b21bfc427884d10821d0439b845d066a0a6c016927d0bae169c04481030aae31c45eb8ca10ee60b343ff91aaa4fb19bc33984c5046a155a93ac71324f220cc427884d0f921ef442892751c0e49f4339823384660fb293ec5d724f949fe718869f1b5549f604485db06de11ec93dc15707d949e60c092778212022293ac7c90f7a11741f44e079c0e1a7c6cb5273809a013c1f652718e6e1e42937cab7011149b64408aba8bcf213455f87ff0eda213c54d885114d621045198461059a1004527843b06f210544998931126e26cc4e0893f135626e44ee87290f62179c438525b8e6e496c935c7090f2149a639b92678e221e42932c0b90635498e3e487410e6e21443da806d02060dcc2ab845b098a0f0c016827aa4c30f0c8c583eca4bf05dc1f5525d92c6161292dcc9b109a49664408c9ca4af0dcc044525580960d5a478c9bf11e1494e8ed922ca4a3060c044524f859610f420c524d8efe0d4a925c419247a17d2924c56d09121302923c3f107d204840ba8158a48b489c30687470aea15cc16a82d1005d490e0cb912d889a44b2920c1b1037e402a91fc38d0716475291ec937127e260a91dc84d101a1e0443b5239821209324b7c9c112dd48de4c4895ea46b24fc49b499b9366266a919c4bf0dc948c68a889c6a45f1cbc3958477221d48b62b586330bd948ae424818d0c7217c2914c10301c1489e39e87cb0c19489625686d8a4471d6442f52218582102a90fc4f90a5547662748088a237214488b843322360e2c1c691d8a43b2384468c9c311a1486e473889d913a01a288bc8510e8a0b7416f9116a4332394492c9bf124926a64d489c912b124a64c28928a42f1b8438a5215829a0222909c75b0f2148463bf8796a41f26ac394520d8ef621d2905c75d2413140c8f351d790a21f3c1c5838d23ae183a903c3852381481616c8746a40747543a3520181ba15628ffc1970bb947ee3b491faa3fb0b4c22691fb817e0c6a4bcc9d312f147e625f9112a3ef1df43c851f588a221443b2862d10c54516428914490f71dec43d51f38efa45ea8f8c5cb0b391776428838508d210ba2ecc5d9010a17728f7c85108e221f28f6c0d306e947ae1618374a3d321440d491cc8b8b205c0ab83f08b7f17143e085bea3cf1df43a351e58a0a140401746db8d4a1b6a8f1c6ad0f0612fc40986eca39713e48e551e1901e21d28efc47510ed269e15c82b30d99260635686b10535225644a89a70e5122464488980a3bb02fc18e51db939225ea8ecc50923af141c01751d589fe13ec017488f911e25ea8e9c0a7091604a401751d19332275a8e7c6af0d6200ba8e6c56d0cbe183a4aac9b312a9472e3b4917aa39315a430c85eca38f1aac3f7875f0d9947160618556a3871aac3b1917aa383205c0ab83ea921f1f3c2e348939126243a4ccc9c1133146fe1668328a24b449439451bd933626cc4b851ab90e246ac19451bb8e5225fc4d989aaa373159c2cd51b78ada205c32f91b582ae171a8d9c97913a6254a8d8c4e70bc546be2b685c6a35b25e44e989c6921726cc48551ab921626cc4ec51a981ce0394011807d02b1469e08c813ca34b0fec0348927113b26c444e51a387121f4409283ea8dbb12042614339809e1b7419c829a878f00fc159825504f90ef61de87bb078d468645d919f938a238a8cec56d0c11466e0798246823b047c08e87d0a3330004001818ea32f0dfc2165195902e05628c9c37d07d5444e40a91128b5316842d487d0a32300f40bd8088a31f1ab43718746a31b095413d82790fe60f028c5c25504f54626028848709f213028c3c04f059e0b4414d5185a2f61d1c42781aaa307151c24384c0a303096c170517da2fa45fc26284810a5545fe270852aa2fb151c888517b90a20b4c3a35179830613ac8bbc04f056e02228bac2ad07e945ce167876922e313f43a3516f80a21394044516d835a06c41e2516b8382071c1e248ef938a23ba8b4c17f0499252e4e1894a925f24bc4e488daa2cf210c8b285f1082e25e43d08895138e21628b2c843125a24d444a8891138e26042f785f10f3e1c6442c516388be0314105516185a60c740de8432a2bf212c3af87ef10bd45768ae8859138e225449689b5082a1c943d8515d8e2e1c6c3d8841522b726e44e08930a2b301f42ed515792ae1ca444889aca2ab159c2e5859aa2a71e2c2ae51298ada213c894860f0a0e130a8a8c9d31259223e44789d4a29f055c1205115a22a183a853d0a51cee145c853514d81ba0d4a897c6a30fca1d3c897514b82ae17028a4c84b0ece11643f4885ea28f1aac3655145885e10c43dd873310c9450e40b87d0a283213c27e860ca27f139c41a513d831a107289dc49f005d44e6427856d0cb6140c3035137909e15b432d85030c1d44d64ea9133939224ba898c379082944be13286bca25b0b4c218512b831a0b342f787af083944a6281856d0c1d449e39489d5224b27244d45123908e15a430d85eca243120427087eb0949447e423818d0831447644889daa23718343e78432a233187c2c051178c1a44562b98575005d444e356878505321bb2888c4870991443e408887ca21b18ec27784ad0a81) (ReplayFast.packedGroup 6 0x179c3f087bf10862a7c5178a670e9610ec7168859138e274c496902d08ba11845534e2d8e7a00ec02086111c59494e27b9122a38b179c03587bf197e3b5455d406b80d644c28adc77d0f2544c66cf8a4aa05b0b3489850298dfe201c452406b80d63b564408ab280d7179c035880b157601dc03a920d1a52088412649ab85ee1d1a035c0410f7a01ac54f43299d020a0c1ac832880d7202c559838f00ea00f401d806b002e00fc03c85e713560dd4740829b22b6116c8e28867143610fc132902d205228bc53384610646075481e8ed5045211ea8e2c03d007600540098abb03be07549068d290bf608b40d5515b997e49b2740c6ff0ef21e4a65fc46b1a512a9e6948aba93572acc3a586a310161f84421803b0082179c5538d29157628bc3ba8cbf14ce10ec166837908c21054496893313a626cc4e389ab10b21ca430884ed0a6629e4289850f1d01350e2b586490bdd25764d9895c997f0e14169844d08592a9e65f86ff154e32fc377845d15661d2c35187e1108600ec0208d429c6300f401d80150026077c0ea85fb035532fe4058ab300ee01ec2f38e31154e1de437288a5079e20f42ed8cbf24d9350e6a18a67145e10ec1668379082a1dc4496893313a626cc4c589c713561ae442c87290c22143c276853314f138c622e8ab30e961a8c3f08843007601046a18a67145e10ec1668379082a1dc4496893313a626cc4e389ab10b21ca430884ed1c5b14cc3118a789c53168c3e84e1f839614ca6a1c03b007e350a4c7c3a1131e26cc48f4e1b807600fc1b582cf063137ee1788df5931a27044814d9f8fda367a6f7c73b0f2d369e80386992011368e8ad87b09b3f00f401f837d08020f0a6c8c2651b65362e94280689b0b0ccc19d84349a870b4c226831c9a7701d403c83749a6b153c3c84d298ef621da65fd20d2476169c1e7883c914b1de437347c98cd648323dec6ab0fd61c24365471f9366263a2f3c5e71566213493645e78f6a1ef493492710e261cdc3cb925b197e179c69a871f1b3e229437f86b31a5234ec41c87c901120dcc6cf884d10a21a4c44086871b4e31cc6188ba71b5610f43348d9103a2498a3e4c7c90f7a1ed403e817702fa350c1b592611b45350e6a18d8b0f921ed41ba8d8507820c041e14d85909a21444408c3117fa10ec1ce8d910602361269dc8331a75368e428928908b63642694c71f114a49c4389925b197e179c3da87bd24d21cdc3cb8d351a5134be4268851067611ea694cd9f109e21343a0873711021a1c34c8c731b56368c3398d2f0b4e471238fc8a524b649c465f85e70e6e1e5c38986a324d2213c42687411a521a7c38f81e111021a2c6398e310ce6175c2d380890206155a38fc84d0e3e21064408b668e3f20cc2e486ff0dde213c42688410e821cdc44086970d16328c64a8c731c6219a464588030ad637bc2ab84ab2356166c38f925312d937be3e487bd046a08c41f54d298d3e34a244dc9bf113601a26f0cb3f08c22d2268cc98d1382272a66ac1750111229629b87b50f7a49a493887130e6e1e5c92d8cbf0bce34d437f88a5098e34646cf8cd50b4e1a2c7184cd58f6a1ef469a8cd49b370cd414d4d298d3a38a268cd26924e21c4c65f87370f2e496c2f388a50a6e1bfc263869f1a52346269ad279164e20e2694c7c70f7a1ed4318853d1a5e20e42e08b2702ea34a2697d2790bae34a692f8d289a331ef43da8d19107249e42d38daa9a3320cc5938d3a914b496c9388cbf0bce1cdc3cb871324d21ef43da8d35114a20e45938d191a5e34ee34c8da2918b270c4624d2f8f7a1ed441c869f1a332c9c66ace290d3a367a452c713106649e466a85d7011203a408381031a5e229429d869f1a51229629b884f109a367c68c8d3b02d600cc046853f0d2e38c471686750c5e078428688a499ab14dc427884d1b3619bc66a8e309b3749e429b884f109a14e434f866f1b5534d692d9271197e179c39b87970e2649a470d8d3524f21a7c6cd4d359c361a6470f4b2782fe49da2f3c7370f2e1f743a586ff0dde1a8c42688410f8e1ef43a0804d009601442ab85e7086e49cc41985c3150a2c9c3b78a93095a386c70f8803244a26544e9898b138e1ae442c848f0c2214542bd852b158126de4e489b70f6134be6f0853b1a5d179e027804d0f921ef41f687dd0e961bfc3518851106634d4535843d1552179c1b58a1e9a6b1f1c02680510f7a170c3a0804b0e6e155c6fa8dfb1a6a37bc6b1853b0b2e2b5a944d289171e10ec5c55289887a10fc5f148bb938a22ea943cb8d08762e4a942ce0711314a0e15691a4964f220459352738f921ef49395281821e050a66ac84d19aa339631986350c6e333a66ac84f109a332e6658ced0c76335a665c63d0c82332a65fc73719aa1e5a65bccbf0c26185465b4cbf997e187c672527f86c60fec8cfc925122522960578247233e229293ecca908c22f5a93ac04d009e0fc28dec7e5137327044dc87b099ab49c492d92690f7a1ed466a8839080a46f28e8c7ff0eda170c8e885c0a4df1ffc3b685590aae474631884ab10e2474436c51bd8e261ef43da8839080249bc359885106e60a04617885108b62e945fd843904ca36d28d5c8030b3646f436c4cd599aa21346544e07938a229266ad2710e2649a442787410e6e21448d58c4b1626381c31886410c7a335467585590bae)) (q (ReplayFast.packedGroup 6 0x217a966c78723c14b2e31692c98eca218a963c765258b18b442e52c38ad61874960c4f30bd94afe15d8280a57b1fa441b52b98ad24ad627b85eca5231604940c96512f949be44c891706c9496e2b68606a49f125c35c524b8e962162923c2cd08394916402922d8f0e21d2912c95b12de166a907c10301c9477e164898c8aab1ce42aa51dd890213128e8c8910bd926562798994a38b1f948e251c9908a47428d5c84524dd46a64279244a31b2124925516190a24582895c45f22554576421915ca2fb0b2c95c513d80964ad2894c6a52355445693a9246a21b213c88a502d807e4632365c6ab0d95366e40192249b0b01448be4d4380a244a265fc84922792c9e3b7910c93a7202494849c58f82496a4e1c84d197d270642691de937f21446c249bd909240b24ddc04525011f2642687c8936b013c6cd49b385822c9a4d8c8451a8526be424924e935b211c91649a5809a46a24d0c76923b9265642391c88833212420c46b98d461ae2098c03502611b6635286d884d300dc134426b806e09aa133c03704cd126e01c849a893300e424c449d80721272058c033016102b601980ac815f00cc05740b3806602ca0a2c0450289050e0228142829301140a44147808a051a0a0c0450281031e02180c68193010c06440cb8086032a144c04705110a2e023828a850f011c143428f808e0a3a09ac03502690a36023828c826700d409944b1809212c2259c049096512be02484ae9143274c450425393a6094a4c4c9d3132925ae4e9896a802326c400848f3936223ca454c9b1115125364d889a0922b26c448a48b3936222ca4a2c9b11299222e4df888a927f26fc4a248fb937e23ea464c9bf119122f64df88bc920f24fc48348df927e237a4b9c98912e525a64c4896892af26244ab48dd931223724c6c9b3241d24764e0891c92cb27044b249499382263249ec93d1291268e49e89a492ef24f44bb4951927a25424c2c985134524ee4c2893a922f261448b48fd930a23f247ac98511e922264e28888928727144a148d3938a234a443c9c3110d23de4e188f68f6326f43d848eb93761ec2450c9b50f611ca64d78728913f26b4394425391d6094a034c8a100d1226644f8068912f2264034488d912e01a2008c88d0021222e44580109113222400849c9892e1d343f1851f01560c7412f86bc926f24dc49f897b93ba21c2390c65108c6063420b87af108a106439387a90e4221c44ea89c912f617d220ac84908291076424841c882f212420b441b9092106a42cc84310b121c642288708be3211c2f845f5908e17d22f6c8470bd917be42385ee8be7211c2f946bb8d461aea35ec6a30d794a8e02892a2a543012c95052958eba4a52553c84d154d34a64268d28a453012c91448a58d5a229295dc75b24d147f63b491fc8bcf212c2f3524980a24922896c8512259490e428924290f7213443d52239096488a906c84d2419478642691e0a32b01348ca4339856a0ce24d3c6ab134d469e01e91a68dbb014436e51cd909e47328cec84f2339465e4289196a30701448c1518b8566462a14dc04f0535131602884c48993014426444c380a2130a260c0510981131e02884c6a22301448884879909a21e243bc84d10ed21d6426887490fb213443e510f909a443a13dc03f04f5182e427860a8c13213c304443590a210d2307c84f0c1d181e42786068c1b213c30648619096218212ec6b104b91236357848c81c7012c07140e78096039a376c6ad0dd90566026815881cb012c07240df8096037a070c04b01c1030601d80c0827b00f409e46cd8d561b32367c6ab0d9d1bae35686ea8dd31ab437446e78d5a1b9a372c6ad0dc909e601f8278850300fc140427d807e09f213fc03f04fd128e02084a28943010425044a78082129a252c041094912a602084a8885b2144216442f90a210ba218c851086110ce42884328da31aac368486590962192431c84b10c5217e425885e90bb212c42e4c4b9086312a3dec7570f79386e3ae8e1aa44f213c9134981809e2602890c04122414ae621e92b6935326a439452b7831a459488f4887910e004295ac0df01424ace0518746a563131435784890fa14abe3e8812b254d4ab639f82df05ba1f44955c56f0ae200ba954d2a91ffa1a647ff52a98d3e1a7485d52a78e7e1cf405491ce846708cc1f452a5804615da88ec1df03b20264060495f908a1dcc2a18871223a257a951c48709854a8605180e0a53f0b642338352a0531ab414c90289897211c4248c4aa53b1fac3848834a5371d3c13282f0a5330e1423485c49703191431b8b80a46720243be86ad0dfe48ca41fc83f00a216fa94bc4ef0abe150a94ac37324d149de2029276a527442c82e86b721dd4a46202814f07d91b2e3f5913f0d954a3e40485c10f7220e241fc8090b7e170424484c2907b20f43d9883ea51b141406c80a8a51705dc0ba8838a50b1df427c8558a4ef100c0445273994212b46444fa790161c4c20188369ebf3f9c78f839d1ff13b2e7658f5f03ee3e9a938cfad1eca07dc76852698efa1e5a931c80b080a05341f552618efa499a92fc1672349496e3dc85a510714716351898b12361aec1d086ef07e620da898c6ad20512a9e4028d2880d701ac55985e7154e49b2716c3590f252a9e3bf880523bd24b648f890593662412035d131238a01ac55980410f7a) (q (ReplayFast.packedGroup 6 0x488aa39c17302b151c63e785f70c06445c21a476b8ed621da8ebc60f0a12475aa37c60322354e664059398a8db13bc2a0546b891e1ae29ccc851273151a633481570b7d244607a835d015a381c4885467870604741e25465870a10b2a31c6fb0ef21e42a30c77b23c1517e4c688eaa8bb1c7c4bf545b8d721474a2cc957132144fe25484e9227d515e15f8280a8ab13a42545453895a44a2a28c84d10225022a27c2cb082951361c181390781512e18f831b04da0b540175449901610048c9544782fa176aa22c1a3288715b499d535d8ec64d729b9c85126e52ece091817702b216941ee943e9763510c5d886171765510e309862117715106389806b0111048e0918125287f20b441387d0a87b0c9c143543b873a099aa1cc12502461f42a1bc4f90f164e0245bc951116d50d60128101042e0a5406f453582ee16bc0ac452d8e561ce429745298a6a1cc429645238a52148c3a3543387160b74219543182620fd4a17c929118150b646288f702820a1c0f0942b8642037aa14c7330e8a14c2a13c3b50279509641984eb0e2a1b4441994238eae1c522adc7f30da115562aa855a9f2301240228f90a8431e0443e435f9132245c1af48ad927a22b2a0fc0830bc1507627284c6a8371cac39c8530a7031da49c04e1f8e721cec39580bf1c3e0c6aa0cc4d31135505e1be93dc921f205c0ab890f0b89505640a878505321b9a1f7c7f110c90f9e1f787c307cd504e0b4810f0b2e0512a08c5a70bb5503e26585daa7ab03fc9ea540d824e1f42a05c10f026550261be87d0a80f096413e54058d8209f2004c131001202b2a01c3d9079a1f42a00c6c309494ffe0888132a7fb26ec46393fb917604ca9fcc26b27ef0a2c47b88ec91eb23d446053e9811a4fa2457ce07115d4fd6632862319514fce09893b902854fc61c4802ea7df1eec1f553ed910a32a29f5cc6f110631ca9f4c0c9115e381c05753e7811e02b40c888d111454f9604b80ff01c14f8e3e687bf07d94f8628186630c1d4f7e15d827ca76f47949db53dd90160fa29edc22127b304248b451d9808247629ebcbfb174a10e461753d5812e03029e9c0d301aa11ea671c6210c2e338a9e8c56d0b813ffe86290bb0d123ffa9e7cda313794f3608a8140a797024c06448c991920502791c035007200dc7914e1d85420a326e4ce1d1b921b5c71e4d2f82060cec697913c8df322644c286f8a7934aac2e051dd89c247729e3c2f906e94f161288266a7870c0c13d53a78676040c1ba492f88be0b348b1892f08310dee16993a70f7610ca130c37b04c20e8a9d6c38527594f062b38584a77f040407253bd8f060a5c37653bb82624ee645d88c6a76f1e0c3a353b588ca4ece3ba8870a76307dc76453af85b24dd2975c7df25d54dde3a69376915322a445f53ad88ce0b6421a53ab891215da9d4c4f30a3d4e9e3b3844f10bd4e1e4059386a74b0e142339370a7470a641f853a1824205629b8c2d926e24bf2973c40125cd4e7e169844d08594e76408846b10ed447e166911ea7371d9c42f5399870a1f429cbc6990a394c962e49324a70f1fb49c353958f06204c25f86e4a72709943f286baa7231ea4438538f887626f2973c37d25cd4e363f8885e938320443c489c0a7170e1c14d538988be0b3465f5387880220e29c2c37d08020efa9c1c2cf06a54e061678746a6ff03cc059537d831a106a9bdc26507414de62b485eea6ef125c35e53758892465a9acc44926b14dce1bf92ad232d151627b87770a894dc60df8434a6df13cc915536da3ca1d1a9b5c8930e514da69568432a6631e0c99853678e4617b29adc7e10ea64d6a9b2c435037e10b29b1c80510f14d8604b802e8b3b17342ce535f8ea24bb29aec2770d994d6e21f8858a6b30dfc21751df8eee477a9abc2df08614d561ac832b818a1ddc1954f8383c6079c7c153539142271a90dd21b048d4d4604380830bc54d3e0628777252d47c62b391f0a69b1d1418d534b89ee03143bb8542a693459420b534789f219c28cfc1810bc602041264365a33e0d929a2c4bb005d4d0e1bf83c0a60b1134982430f861e1d1a9a0c4fd26514cfe165837908354cf63c58746a67713f4314860ca6730dfc3e8514588a2451299bc0a101cd4cd61699196a66705fc0445331897e154a997c7d1265b1214250532b901a1e0443a53298ed202fc29853278fce26e2992c6ef10694c8e44885eea643068c88d531f84b209e298ec48109814c6e0f1859ca6331d342e587e30ace187c98bc4970b0214744aa8966a62b1f5c2b585cd26154c4e0909194a623126449e8068a61f1d7c3f7885c8e1b44f42ab46cb8e1a1b2a986c8910f614b963af92e4a617125c9785309813e037a983c1830bc54c161698432a6071124219499d89ee15ac4cb899d23b648dc4b985f50a8a07dc2cf5301913223f414352ff8b3625bc4be52fd85b210b297dd2ed0be124de23189370e414be613291c4a5ef027c07352f5922e0d8a979c6f1249f1d3492752f18c324a444ca52ef93aa476c4ca52eda35a2162975c75310b1446624b85cb0ace1f8c88c52e9911222ba973c7ed07814b963f79146a5c71d9442e52e1813e48a296fc09f01c14b764028874935b185427989aca583185496052db86f2107296cc6b925af160496ac96913214b4e3b2862710b92c9e2af8b26a5a325744bf52cf8eca) (ReplayFast.packedGroup 6 0x106aaf1c88f10e1578640a86eca4a30b0492855df857609e2abfc4a12afe1292aeec4db01fa2232aedc467260a0dd2aecc09727ca1e2c06f55d584465754aebc78b2611575611192deaba7021c04083032786009406055d1810e02043bf8374ab9f1fac36648ad915a126aae6c6e10985572e11592deab931df43ca95c78e621562ae2c78b0aad570e361827cab831d743ca4499807224fc44d8007093156fe08193088abb1cec3a2855cab7b146c9f455bb8e561cec18b491589061282473c91511cd56e640485c6814f029c0528746ab6f0e0401755b58efa13e43ad8746ab67203c694533990a24ce2ad8c78908f221daad7c62d07dd56b6982917b2b57067c0cd91ceab531d6c27c92852b4f0cfcad2c1032279568e277851c86ab1ee43e08838869b0d5439d834c8f471e943d18728ab4311a49ac559f8dfa5052a4fc75f293d5676305860d0ada19da97ec38525f9566e2b6865d0c0d566616a80a8ab2f1de437255958f821ee441a55938c1a08543035129895a1bc489455918cbe496aac7c66510f1539e08794e6aa7b084c110860a8a73135423e85392a79502e0ae940aab1b1d5c366558b810601fc12655898106021c2ed5587930a1bd2ac2c4c1013a1312a06c1292819560e0469582aaeb0c9caba558381d602baac0c389025555fe3b086ccaafb0bf43a355558a725552abdc4e30111549e0499526aaf320ac418811caaef254403455758dae0a32a08c4e303025042a81c39d2a050c7e2759520862b0c54399831eaae7205438a552183025482ab8c1832adf13ac2f1556d89d21292ab5c4e509895326a6485c6aad309e4a4c827caacf060caae53fb830620cc27585de92eb174c9fd8974aacb04c48d08246aac71ecc1ec83c0aac3120427084a0aabf0604aaec4e70bb5556e07b8517015d556604780aeaaaf203c333951eaaab133c257555389d61e62a73c15d29cd554633886730f0e553e4088876aa9b03ac28b853d27d1552e10793a0aa93023407580c8aa8f1c24aa2c7570f25550ea1c8158a9cf04cc45c88c529cd4866123921907f555061ee83e30fa154fe1119522aa7b1664257553b823208bc0ac553987a60f243e84a15942a28440445537858a102aa0cc049283154d6009801b01110ede1db83a70fa100267038008aa67146c057553180fa02042f1552fa8725432a96c4830945265e4db89970db5149629284a0aa570e9c13e43b9858a1c521d4c13d07520ee43e8409d8f061b9a04dc09b013a1d1aa00c4e9280154a619380c6a91f0acca4755278a7603229e5c1f72795549611493088163023428b80b0aa4705dc9d0552180760414044551f8f0e21f2966c667259932de24284a6995f547c65b86210c4632baa8fc617196d547631781bf22bd546e2a4854f0e8d0cfe199833f0e8d546611393a0aa2f04441ce8130aa2b00b425d829aaa270a8c1fa551189ca1b84951550f8d820f1aa86c1770b560562a85c8fd05155426016827caa0f16cc0928158aa0b152c950550385520fd2a80c4c70992020401380e2a2b302048ac54ff8536009406f54fd853e094413554fb858a0af436654f98a9a4b7a9fec15d021e07ec9fe54f78eb614caa7ac03909ae2272a79c093018d53c63b387b708b2217a6b7c5971add53b604f91ce9bb31cfca764daf880252aa6a3c04d009e4f8a6a2cd451b5e37641cf8d46a9df03b469c54ed863a536418d54eb8736059c09854e982ba539e0878140a9a3534470c84d51c654f161cf93c4a9cb22fc09954e381fe538604b80dea9bf00fc01d831ca9bb03cca6dc08f0159536635586b127bd535e07e80ef1a71535610f83569a8b53546a583991a8953561cd839d1b65534e01c80371b6d534626e84d91c21533e07980fb1a2d002645d8008a99b0ed4a5554cb812e038aa57c4e3295d38e671c8e270d0a38ba71cc69b0d1238e2a64c18309c6178aa63c8cb028553164c68933083532d603f807d081532ce0428087081532c665a8cb30de232c2a61cbef17ea125c5f554ab8d561ac4a5554c18d6e3662a5fc183081552f607c926ea977034c2ac54b98f7e1f3435686b1053611d41f554a5a94a1a6c34a8e36a94b38ac3488e269b4352946d054b78d561ac415f827ca5b31d3424b92d8a96b18cc2b585eea9671a7c70854b18d561abc2524da19b3a1a646d04985930a2262a57c6ad0d5e169c262435f86460d7aa52c69d0d3e389a6f2c371058a1e4a6e0c03d294935666e08d59073a3792a56c3c7069d52ae15e827ca9530dac3c954a7856a0a6aa52c11b0132473aa51c7b710b952864c19235082d527e3f78864833b06840ce802ea93b1e1c336910ea6bb1fcc9ae521789ca485aa4dc899125245d2a4cc763228d525e0bb85af09c6177a90bc2b9242d2c7641286b71639525624084a4a927140c2ac45bb8b6a16ec3e8549182e2469a550ca4d143a0994550548f84aa09e2a46c2b505861baaa45c38b05ba10b2a44c6d1057e451aa43c769063941de73e904705d241daa42c1070a5d446e0d186292235520e0809308a90301340258240a8ff06a48eb81a928fa10d28ebc7cf23ad51f63a282dd05be4432a2dc49728b551ee27e8606a8f30af41405477805209f29c6c7790dfe1e429afc8b311ad112e3ac844b27194b0e40583ea8f374b0c30e935e8f331e6c39587989b371a946cd54758fd2)))) (q (q (ReplayFast.packedGroup 6 0x5bf691e9378adf713e429751fb86d60b3c8fd56f989f24ca2b7bc477221d19ae23b866b221d5b8624b96e0889f113cb014141821e05740a056f588a24bf2b79c18104995bc616995b6add7184cb7543ff86fa04ec1ff83c0addf139c25456ed8eee455e8ab95a28da31fbc3af86d0ac63010401f86d08ab758c42ad56eb8c6a4ae2b74c78908f221f2b73c639261715a4985530799664c1a624c497189116762b3859cadcb095418c56e389fa14c2b70c9cb12ca1602b6fc17b02795b760d1844903b55b6e352876f09ee26322b8c1550ae204aa93dc81724f55b663df838508d2589c0d39275034a473a956c81725595b5e0ba9220adab55848a356d38c4a186c66056d18e7a1f42b67c8090fda0dfc95693028dcb1e0c37256cd87061f42b65c7ed06fa1004a2483c302765872b64c5672d05460eaff91832c251c9639287ad08295b1e44388a2a7a320249e8561b804a0e1cb0d829504ae1ce428196348b27164c4dc56c590161fb4200883aad8700ec01e81d6ad83186c9bc56398c3658e2981c37f26055afe3dc860cad7b125cad156bb8f161562b5cc1a92c4d5ade1bf9624ad6b201c3725693892e5a4ab59c1f71e015ac63bb898cad5f013c02886ecad5b1d1418c56ab8c365a9ab54c08705355a9e32792b88be715a42f956a584aa0fb2b51c25505355a862358446a77704440984141a7760502b4fc035007216229b4c7f326d15a7622e9420ad370634b2d56838d4a5a0ab4cc3872c355a5e16d82d7005d5a562819200a5ab4b5435e56938b124ea409680ab03a94e163f69384a74711cc9d1569188e6470290ac23d0476034490a568fa8b24ea23d8c58112d21ec2b46c56d0fa15a2e3b78894a75318649d456898e4e1062739c4a50a5139c673985151ce15a1eaf29650ad0b4f540eb47238e4626e2b41c8031371583e1c0960ead03046c09e567f909225f44c189b9246a1c9420e567d89ce1282b28c6192ca159ee0c6918c933b12b44ce8d9a8be713dc2f9560f85a2583ab3cc7310e8a0c72b3bd3e503b558beb1781aaaceb06ac08d81deace71e2423a910e8d9b02ec05b80de8ab7156cb3986cc8b3b1ff42ce567389d21282b38c4f90a6159be01581aaacdb50340d5509ba136145c73a51718eb645c2b26c6192c9959ae041807d06e959a6277851eaccf041c06049098656596c8ed8908accb1d544c6566385820dd2b30cec71eb608148014ed19da23d941029024acbf597c7bf81f31d45597e0f781eb1dd53b7e76f8ff91eb208147624edf9dbe3dd40f98ea0acbb0e7c81d53359e0a3c7c1028e969c9b396472282051c99111e2239334acb715a432784f70be9596616c8430acaf51f48eb8432a2771fcc89d56558f82183ab29c5210a4e1d1ab26c7e3092e5934b28c5692ca1272638f89551391594627985f2ac9f22844c5564da8ba1af2b25c72b0e7214aa241c483094d592627384a4ac8f201c373564583be041c88e513b8ec2451c89d86ccac6309c401752fd88ce4bf2a44d4892c621282ac3c4dd2b0d590e0be813cac83014425e802eac7f0e148e092992c7b0adc14d470d8e761cfc3a2870cac7705dc0ac53a3902a4e8ab1cc5690be558de2458576ac6b0d3c91483568dbf523c36f86ccac67009c0705631a912021c2749630934f269c14d563184f21b32b17c0270aed58b64238569136d58aea3e91d7086944ee138913aa9131b44a448278ac53266c36d5627870a11a421a52018f164802b12c2d908da10d2b11c75d0f2d588614c95ff07e20fa4015961f82ea0562b0ec11902b1586e16b829504b9460ea0a911309ca49248c1860cac33584c0ce86090c1615d4b0bc509005d585614b825cac2715cc2838606ac2313f405f87690a65583e136825cac1b0dfc982536b89ee4dac195560b8eba0b4c18b5609859a1dc4a62c8492989581e9ce873b2b6d58163bf82cf06d61d741a783c7062d580e169946486530ca48985601859e1d743a355ffa2265054afec4e5098147ce3ae850323e5521e1c28432a7bf1da4a4393df06354bee279861d25f557ee0cc860ea89f0de421c944e8d771f9449989310e3e247435d88210741576e1c295da932f1a944cb54418e2251029dbc6ad276d4da64289368a3931a948e451ab8d4a46aa4bac16912e90ea60bd83a8a863059ca18499d8c9e2672956c85125594ac602892b0a257212489555bd81d656f2abac2a52ae950961629424a8df17dca3749378ca224da978c56925e14c2e3f1930aa05b0acc816551782ce545aa93c0f12a4d02c607880b0a78b0a7c9e24de58eba3792afcc16502654fa607593e8a8770aa4a1d534f8c864d3a129c6a904a5573627295ccab870afcae155af88ae56baa02c2bf280954ae15e952aaa7705c4a9d452589ce14926ecc72d1bb153e611594f8a84f05eca1354178802505a6cdc76f1b35518e3ab946286f7113c1bd53bd902a4ef29e1c2bb278526ee0ae89ba8f93203c3e449b5856a26d2afbc8111385576607f95d8a92b1384a4a54cb81fe532aa4ec477293957d627394b0a8432034a10531d89c24c722f3c72f0bcd1b7627086dca31700fc8c555f38f1603741ab4edf83d607bc76f55b788d651921c1c3832b6d57c68ea923f033610ca9a5c64f269557be402920cabdb092c1248088abd713f4314860aabd31c243de87792bcf558437255e5a47a) (ReplayFast.packedGroup 6 0x4e5e4ca897f12aa13cc24b874d272e4c2a4c2c9850ded609e4ca945d26ed60963149138b0471e1c2a9582189c613121a7c2d7069d607e28186610c0d6076404883aa4d71d5c93552658eba4992b36c0a72cd9606e0118158b0330484c0bc09f0355605628197dab0271994af752c58fd24b12c08c66d248960362af863b0c3e441abc0c19927c151a623b887a896b096c1f640a582ae205c334878b01ba11cc8a7823f2f02603414a8291301e4f24a3485c1014a12d43e7835313660faac07c1810112138c2aa580d88e619a448785c52be612e416d93f0af0303743c581092f01602e2a9855701ba19cac04c08d018d55e620595790279569608195a50efa0392c03c759300b1fa442e5803906216943e85801804e0094a44568fa49e125cb4757ff8ad21602bfec847135a15ac986523f8eb658943e6923f24095fee0d19136a67b0b6499e57f98ad6191c95a4d8b9b165372bfbc6470f355fd6279898cafe7471ca4786e6afe310ec5fe571d908e5c72902c851240945c64279170af672004bd953418c524d029bbc7e326ed1b6e3ff86daafdf1d6cb7d56d98e7e5b62927c7e3249d5fb63319694ac2b0e1cb0a53938e9e4e4aa95c2592a55263e3a7939304ca263abf5c75b0f254d9e3a697dc8e2f15a430d936710b21c5c38c89b912fa448a969d2d303321ee499d57e9818a5c3abf3cbf32e062d0abf2c43917795f8e19a971eafc3188463156318ebe58c2befc6272b355f7624b97d8afb703748a9515789de455abecc55f2b455f5e27789a8addb125c2af84ef059a5bb2beac19904714fce08793f2afa744ccbe8c2cd08295ee640997b8af9f18dc63b57cd8c6e31aabe5c62b2249128e24084a2a9ab0884a6a54a98eba1dfca5457c98efa155aa36c55f28d9239e4738246a6db1df49b657c784aa570abe2c6a30e9a21243ba82cd13195e86bd08930a5df4bbc438488faf6a193444746e98ef21ba2be1d3d52cce14142ac57bf8f165efabe0c63725815efe06e8350af7b1aec63c57bba8c6326abdcc4bf0b8d5ede3be9212af6b1dcc3268870af671dcc3298870af5f1dd4bd757b18e621ce43c9430585ea0c143a357af8ee62f72bd6c11b2c851ec635184970f615eae05b84ff0a615ea63b091d5005e127c295573dae7a4782bd3c2d306e9156e3f9855aaf4b140c30357a3859a48c2bcec77d2e354da61bf9368803b0074bce56558cc2140cb2a9716a46310549188858aedf1de4bb757a1923a0e82bcbc75b2f2d5e7eb2086ecaf3b01bc09e579b89721232bccc04d009608da36fc7b30dbd5e5e020803b0a651ba63ab86fb0dd15b563d98d288dd35b5437452238f66488a9b3c9cb138e26e44bc9366ac5358a44b8579583324672bc9d3e50a615dbe3ab976eaf23061c99d578f85b25e3622881970861599642482cb09de5992bc5c62b22714bce3ec92f2af131d3c44f5787a3160fb2bc2cdf525351b9640a86e4ae135254295531b88c6513a6d1c65726351c762319709289e1c746d1570988c6195cb8489d510e14976450925ca76b194497793b4ae731144b9c46bb8e9e1aea1f7c45707dd5e0e315930ea503161494085ecaf0348043a283528d770de421c944f04ca1aeabbec8452ef95dfe3ac9774aefb1a943b6945eaef71d644315779a2a2262a430c62b0fe2115c4305777831a21249c4967f12621c8c2fa57758fe2115c42f577388a2581abb8c1f31dc15dbe37d8792ae1f213c3148e372e1e3bf2bb6c77f109e1d6cb7f49af887a26bc975576b92fe5ac627b96b0aed321dc43c87870ce15d9e4088d28aecb44e40d99136aec71cec18d57618c5251eabafc757228d5d763ae8318aeb70a541f457598f9e4fc4283860eac2f584cb0b8606aeaf0684284860eaeab0a54b1a57538eba0c6ab45c6a52d151b6e3b686daa99353242e042718fe609c41e1549b855a526aacdc4fd2b3558463149610aea30444a18574fa2a24df2b04c6a52c115d3608080e0a23f117c88f574b902e15b40ab865f0b815d2632e9672a7e30e1c9f8574786d61e5a892c199224911563f8876708aa217aba2c7450a0e1424a6f802eae7b1ce4b9e57438cba51828cec50323395d063ac885ca33b198c30551258cbe46724d7d231135d156eb18855a8e4b44cc3929124ae7f181c0df860eae7318ac43087b90f765ce2b9ec56d0cba183ab9dd59b0e724782b9cc1a30c5610cc3a2860cae6f00fc01e83c4ac3b1984a8f55e782e2587213ac7792bcd09c613a82710535453e239914eabcf1becaf39146869b03741a6560588e65812b99c77b0eb24834318899512fe1c7cb99924eae6b51543c857338dde1e42b98c89113295cbe31392c8ae5b193495c572b88a247fab84c84922665c22b94c0dd25095a5e91396970c1945ce427877f22e5223e44792b4ae4f08fc11d809f01c548163bf9204ab43065cad056018efe5802b92c4e50b7d5c8e2e085bf0ade130ab90d4cb04715c7e15a8374ae3b1a9427b968aae3756a495d571983464d62b7bc6652ded5c5e330922cab1f11dcac755af8eca56bab8ac44922355c4e3f892d2ae23117469450f9895a43e2105c18704155c3e99b9170a3c319748f0570d88ee553ab85c81108ee34a2b84c725136d5c1e0cb93acae0b114c8fd57038cca5c060cc95eaadff13f4314933b244e5a5e2b985752d2e1d1ab38c75b2ce1)) (q (ReplayFast.packedGroup 6 0x5aba971c7e925c5625e3be87310f2147b690091ecaf73138c2a956b58dfe5ad2ba3c75d2e8d58fe0ab866908d2589c9e382df2c7e4aacbdc5895809a01442e352e9a5d20322c49c817070e1f42c48c681200d623e19f913c95132a2454680888a7b146429e93e8b11b19a411d557b80a255ea240c4f90902155ac45c69921b162261659156a6cf187c9b358878fc6187c3d8527f855a49fac42c9d7123a2764482871f0e9e0b2c1bc84390fca09949c982f1074261441d186bd09b20abc92f56838ad65a0ab44d68922cd620e4bc87ab25695e3e236978eb1030fa411283ecb0ff1714b1a535781be4c249ab587d83ca3bc2b5dc4f92d7561ee1bc87e1246161e6400865710e15b36105884f0e7a1424b6656d1909e5b4430758778ffe21c2c3ac7c10c0621d2c39d227109e182430685030a0e142433b93f110221f42c38c2972bc14c9e2b49326b0db193c2f85859816e14ca3d1c7a32f69615e3d5879d0f4a1eb48ae56ed859a5bb2c16c6ad0d561c52bd0c9cd0e3e4e4abc4c6a310920b2cbc456f98d461d34277889ead1b0de49c7843b0fc25e829e3c38b05ba10d27b8c4fb30613b6676c81eb1ee10dee0cb837aa713026401747f3909e5a323f8c1990c191fb6105803f007a0f0a2d1c5a30bb1158634490d684171fb42f293890b1a61b42b0820b2df260b43f987f10f6e1ed43d998570c664c54631877b241a34a43ad86712f6e4aec27c95b51a5e0b0c1988557292a61849e397ee8fdb1fc4c2b8c9330ae1fb4b7c87f10f665c5c63847ed841622143f6570f9d9e080c7b147ed8fda5be43f895f7185d1fb69c4858d30da14dcb7c87b30fe21584105982d0b9a18ec90686710ef61fb42ec88490f6e27045b28bd7018a1ddc166832d30b245c499b8ef90d265c3ac37c77b0f2d44a63b79128b0db5c2cb7c51578d46455abebc4f90aa523c6153835d122623c444d800504cd0cae424832aa713082c4429388a97b320c9668c6aa4271dec9095389a7125be43f894bd2e863222a5ec7f119254e26b7c820b305a1fc444289c1297a11ac23b8ab117ae30bc55a8b65048a4e22a5ed6d52df14e2663892cd1911158610588850ac1242e0c6937d0f5e17ba2fac56b031a17d2195c64f031a13dcb58893312fe0cac9c442458c8609122b0c7f118fd0cb6351874d2fae4a5a122c45f031a13dcc378245126625fcc36432b8f5e17d2122c245018a1ddc27b845f059a2124485895d309e0cac196934b05421584a5e586f831a13dc8b188db23b644ccc36c5f50f5e491abb5c8432ed561ae21e8ba6b06b0314b53864f306961a627284c2b09f1a8cc2758378e9a493c30f9836b0cf1cac2a9586584ae0b82c31c52b03a614bac30c08123125212b7cd8572df21fc4654585f82060cdcb8f585d8eba1e42c2dc64319ad6166c2b87f118c53bfe81193bf1dfd615e442820aae975d2c8db84e31a8561563be8552b0a71d6c27c80dd2e125712c28c2f301ea0bc2c27c74f23bd610e25c8552af8b13bcbe256f99106082ab38d7b72ce24aecb7c810723d560f687181f11e01082ec218881041560dea2c97dca783172c9e05749837a14aab76c45f08315aae27e86292b21082e3f6820b194d563e31c9396a2fb193cc2642e58e4e0b924e1d7b9097e4cc49de815523c911be3a2854906ad082e3f687b3041611bcac78b6288df1fb4c218c7d0c42082c8be89c3305a1d2c42186a30f7211bc32e97492ec22f54b768c6088df1fb4c21917d041631f40f086210a6e1decc1685d9190e172c4e08bd5018a5c3c237420b84161fb4648517d84161fb464887ed0f665c5c637446fa6323182105d17d0fda610cc16874b10861a8c3d98c7d04165bac4bf8d292b6211c45ea96b11859082e3d987ed305a1a8cc2188430e96185c8be8c7d09ee1f4c5b1864f2d5661344bf8983272e257446f8d2918c21174c1b8c2d08de2f5406291df26962e8c34f820b2c1960de421843d2d622e8cb828bd4ad630b34b58517db06e45f43f687b3307a2d8ac1bc7ed18dd45f68be87ed259a31ba8bec7b330a260dc8be9852b06f15a43f6863903c2610c30b85e5305a1f4c3d9818d0bde25f44b28d29241a1174338984f190e4e5cc228c61091e60dac29d8510fda18e45d18c2d305a1fb43db87b505a631bc64395b50b964c2c63058518fda31f28bed7110c72610c30b917d13871fb44e18c2cb09f45f45d1584da4a6186c976567facfe17d28abc4970e9a187c8ab49c38f66270a366c4f90efa4a142a986cd292a5fbac25c61326f1612638a8798b08b159cc22584783324cea2c4c569092e18642c458458b9616029c8c8450ee613bc4c6893313b24e4420a51578abe455a4c2c4f30c3215a43a68497108a1a8cc138995261625fc4be871f12aa26344b2924f0a3e14743b685890556137407b81691309610e3f687f1194961064798926ac5358a42cf576baed65aaa4cec803133960fe312924f1a322162c1ec66d2459559608881652ac95a4e2b49692a68b1e0c14b85590aa603649a2582d8fda1fccc168c98a25725e48a8912ab0771dfc8b858398a06183ac1bc0bf2fdd60d64bf895d0a891b6e02480470db560ce25c85c6b0631d6c902582d910a60b2c17c5ab0bb160b63f987f11935578eb35923893631924af189b0b0571c243cc42e585ca147a98cc55f09de4c62c14c77b24d5) (q (ReplayFast.packedGroup 6 0x1ab444b8dad1c320ee44198e1309b63842c72cdc5008e231c01a87bf0f9a35941f8815d021e53a40a2858d31de374c15098f31c2e63d4c7381e131ca093469b81eb1b3163d60ae810f028a16343df87cd0f8a1ab43db808503064ac470994131c1d639e3df87cd0f8a1ab43db808101d24ac4c738896b1cb07841268d9901f2078c44b8d791c2253e4c7258f38b1a1ab435785950b32384cc108e0eb1df0784c778d3702060ceca928d7903c663c68b48d98b1df07840f593d91b3163b616083cf13020f5419b8e031aca34dc10194e8b1d7011c1528896a967011c0228dc507aa3592910cdeb01561cb43db885f296636640bf810931d652ac9108dd91b6e0bbc1cf8a17288163ae70886ab0d5a10041dc84eb31d5632608483f305061efc3e698ed319161061fc984104cd63b61f9817327c563ae34c8e12b1d3072c42f54d381ee3842980c0471b6e534c1289300b1cf3844c72c4cf1c1d36b62658dad09a6638ec6b8e0ea9b31f343db98b307825362c60c73d0e5a63049ea58e182ca04c2c6fd68305c602b2c6ec195239d636670b98d190fa21ac11958cb991a09945ce58c782d6239e07c88e706b962de4418c989a4762dc0f181e51a4549563df87b7106e20e40be98a0834b069402787350e7e11b492a81a58f9a0692c5bcd5d03ee349ac40c03d0d621abc04f811b005d5f960478910a693063431c861726915de616592309ab345448e24c1d9ab2314cbf28c1ca98308b41ab4dad89b2137c70941a5834a58920d3d4c11b5906960d281a7239d2c8e3f18b229b5f08748b44d91920e0bca119d8cf0e6a1cb41198796965f4e4cbbc944e84672cbc38886ef0d56327411994f1174e1d3c55d8abf0f6e1cb442f84370f7e36445fe8daf314249dcc6c583f89d65e5e161982cad071aac35898b0ab5b344c28c8e10965f2cbcc6d538f9b120b9c6c7537588a230c26c8c72d2ee92cbec6786ab04661ab439687b705861c54275885f10ba072c6d042338e7a1aac39698d10466633c64e8ca90e961f746c8843726ea2cbc640983f30c631929bacd91086e32a43558c9d0e962aec55f98cf0466634439a872d08021014c508bfd0f2e36be1ac837306de2e9c5ec826527260b246fd4d91957632a455f86ab193a633c11993ed1b5e100420298a117fa636c1b98d90a50f10049f64db39952356ebf88c309ab34a1c21f843d17d12cbe35586ad058a2cba692c107060e06ec22d93ad2cc5343e6878deb0a2e37ca597c4e90e292c8e3a5983e9453386c5144a73880a5102522cd5b1a4a07ac6b847ed85720a6a119d8db3102351c39f87cd0d561cb43db98cd04660efc64e8ca915762ff46a28119239e1fb46d98265174e02d418e47ed97fa2aec39a873d0f9a1cb4bf8843f186256b45d342339ab211343e687bf1ab2620418398c707d211741b598cd0e7a1f2c35698b708f61fb45978a6316462914539823302ae210c3f0938f06f25cfc58589312d062c526acd8cd3102351c3df87cd0f6e356422d87ed078606dc09c81cd254e62d4c2f98cb07d135669ba8d3b2cd66334c408d4731a21efc39f87cd0d561ab43db84492f2e10d4c6e8375274e020408392a7023205546ac87150bb620e2c6ec2c3292235666ac8bfcaf2f351c3df87cd084656ac1f480752e3d4dd621b8d4731a21cf439f86ab08ce4eb49ba93a52b565e5c5978a63163e2b443f0874b307e2be2c57c173315d620601f8d470f7e1cd439e87cd0d561cb435898db319a0aec13d836b13020fa4c4081572b5a11eac36c4f730d9636e39a872d0f2d636694598ccb19363241f44d919b222e9a92bc6ab0d6200fc15d925704f5635e35686af0b5e1312c6ac109315d620635686b1136a63346a387bf0f9a1aac3db94d931664f0c1e081192bce54ecc4092a6b16f351c3df87cd06d60dc41838981316e0fa2c69c7350e5a1e4a6c8c43f1b21634637798cea6e34dc422d58cf8e6a1cb43c858cd8f7e1f3435686b107d626d49f158cb845e11eaa60d4c11b056326c5783ecb16f1efc39f87cd0e5a0c64c63836b06e20fb423d98b702a208bc95358c78e7e1cb418c836b06e22602c62c39d2861616639e872d30b162f635886af3179630e39687b7038e072443258c1839214aac5fc2b9130161a635686af30d162f60ce9226b17706cc21958b98c663252c5bc7bf0f9a1ab4358829b07d2620423d58b58f7e1f3419d833707d162ce35586b1060262c615d827ab15f086412643a186f21f941658265253624b41d04d8b9b32344c6bc80f302ca362aa53d4a707d153b609094ecae8f1dfcba358adb15a1a7c34e9100b15b408434c901cac7f1ccc39d8792a6e7082cb9b9372a53f059412352078efe4a7a00bd207002e58fa9f6d3ed194a220465353ed91064fb2c55c4f309ee3152c54c1092cc5629e4408c92a533220463f520788d2481c94c82b7070a065c21a98a70e664e32c53d625278e0a6ac52c02d052e130ac51c8310b51571e39595c6ac4f065cb134017832e01dc03a801700324a642349207056e0e14b12843505361ccc39d82d32cc6568420592332d6a57343ca563fa53211a490382b7102e0e1493a81572b42065c6598cb52c4a10d4b1f95ed05be038c11b5143a7e2450ac50c7110e260222c4fc53b217151ee2b6947ab13b203c2b69894b1371df4028804b09f2155ac4cc781101a) (ReplayFast.packedGroup 6 0xa1c006c15f022a00246a781d1039e37ac689800d29ba2324453467f83c200246a785e5033235e4913811503a207140e78deb1b32344c079800d27cd099e0048d4f03c607ac6bc82671a6d0d7e08c91ce86a71cf4396852a861b1cb4a5140cb9c2e0c3470a80091a9e1cb43db80cb06a62192065c73d0e5a0c341af85331c2a1f2c065435383860d4a1afce17061a38540048d4f03820d4e33f8d98861b385c0048d4f038a1a2c6cc426780966202006c2e305de0bac6db96831ba5002600680091bba04b415682a91ba653646db400d9c2200246ee8167001a359408783531a260c34098826701fa63346e9430d8012377435586b1071e0e741cd8db71bd60c3413f4353801a359408780451c2200246ee8167025a00d435586b101ee099c098838f073a36dca6c94b704fe374ca6882e324dd099e08780451c2200246ee8167006a1ab435788b9117e231444e84cb099e383c262858d0289003670880091bba059c01a804d1c060d4c45f922126fe34dc02188971c0e23bc1af8db7073a545c0988d79021a003413393011a26560c17795ad22f237aa980c6b10d5e00ec9c4435f9c22488401a8e03001237740b3937f1a6e010c44b8e0706a622fc026812d0f9a1ac435787b7007e0d7c1c783c102620434088802f1af2026468993012b050d7e004812d29b2374c0218ddd02ce00d435586b1078e09fc6e282e306bd4dfe708922106a622fc701804d001237740b380350d561ac49bf8dd3282636dc01f94ed1af20444098838f07360f1ca5b827f1bd6371470c82e3061a63ac6898e071225504e1a988bf26fe374c70892211c0601340048ddd02ce00d41ce9517026235e4001800d29da225c01d88ef1a260ba4133537f8012377409694d91b6e545c6bc8223316a56fa910c0091bba03a407e80f101ee03ec6e98d371a263664c648097042e371419b80de86a73844479922101fa03c41a98dd31a6e37144c0c2b5066e2602910ce111c0600246ee8167006a1cd4396889d0092011c0218e0f1b8a34dc910808709ca260419b8794a44300d47088e03001237740b3889d008634dc0248e0f0d5a1abc26198d70a9a384c3408e169c07132c26d84cf31c6384a489c08f01ea02b21b0c8e5124a0aae0b39502850f1a5c70a40cb8c0e32ba063c33b2a490026c6d828711de032c6e283531c0e002469b80c71a2602341558d99015a0b8cb4183611b6d0aae0048d37018e344c046828711de032c6e28353008e48847088e07006a0594c6f8db72b060a7c44d88b1122607c41558e029227157c06442abb1de0f446b240c7801234dc160828711de032c6e28353008e488401a86ab0d624f0c0838db7053e0aac18381bb06ea35e41908093038e36640b281e5113622c406342ab8d621aac9e18db70012032c6e2828711de22ec39a873f1bd60e7c9e282e3055602646bc8111026205940ae8d991aca62a41e8835685571cf439696670a5606f40e48d791b320444c704009850e23bc0658dc506a622ec02580091b6e0aac6cc8165122600ec04b91cf021a362c6f58dad873e04c26c5c73d0e5a0c1c0e9852b27a9244e01a80cb1b8a0a1c4778353001236dc14f9221008e0aac6cc81651c0e344c4898deb1b5a0b8c6c5937f260356b48bcc1bf1c2936b66db829f02060b041ba83212601002602582c1050e381c35586b1007e52ac13d93c3071e0b8c689800929b605746bc94ed1ac90aae14388ef019637146db82ab1a260d861b08deb12270bbc9e243619a260a1c47780cb1b8a0d4c70381b1039635e470a95ad2ab10aae0e398c1055637aa1a9ce110d561ac407e80f101ee03ec6e98d371a2636640e393c3318237ac6db82ab85c64f12065d2211c220adc4c080cb01fa03c46e983371a6d032e06583d51aca057415b8981064252cc01a889b113a244c46598ed1b5a374a065c2b713020c841e78e0307aa359435586b106a62334465891711660d846e983371a6e080cc0480cb1a2614dc29d93c31c1e36dcc3482ab1c310d8615b898106421aac35882a71b6e09ec171836086a70f3c70183d51aca0adc4c087350e7e63b4a748dd306a6081c0f681f9054e0abc70b8d991af236dc70c810129f200fc70791792826384a143c0350e6a1cfc4638287056e0f541e798ed296626046b292211c06374ca74835302ba043c10381ed03f2051470b8d991af2163408094f91c22383c07e9413112e384c15793fb1c31488626586ab0d5a384426d94d11c2620cc1dc4dad81fa0d8a223c21704990a1e6e287bf0e6a63941e88e03050e6362146c22326110a1e1e88e0311f21aac356828700ca05940b48d991c26504410d950d1c1e008c1468e19106613ac1dc428daaea1b5c69b828d020250aa143c3d11c0623e401a86ab0d62639c91094d31c3236b4c75828704a236dc01f94ab057a09ec1d884471bd650f469b80ef01d662caa1ec04d0d5a1abca768d79081e30ac36b8e0f0a9a16e42644287a87a0a2c1438d370dae0c8411880e50a9a383aa69d8e707a2380c0ba804d008e23e416298f31b6e0944a1e82871a6e0c8411880df012e54d468984cb29a6225ac79c2c50d561ac401f80890996384444b80f701fa62ce68993c31ba5488635586b1053e0a841528db71ba63864c5993c32442344ac73c175009a0204c73829f054236dc92b8dd2b1cf03a404080470d56))))) (q (q (q (ReplayFast.packedGroup 6 0xc5e5ec825188c62f0a0d3c74d28b5018e031825101d20024247873d0e7e1f34355872d0d621edc23e81c1036a073c0e68d711b4a21946c78433062e4f0c6ce852b01e21454693867f1876330c20781a70b2a365218bc06308fa06d412881c1039a1f2c39e81cf0c1a36240778d27085a04e418b94b731a50c5e39687b710ca369439f83171b064e3c5d8447d80c6094423e81af10fa094445c88ec88fb018c12887cb0f9a04ac21688ed0f961f3409580630392630c47987cd0e7e071c21987cb0e7a0724306842d0d561ac46908981278611f24c0c009085a072469f857f038e34ccc61803b0f9a1ac435787b722d634ac1cf8a5517ca3024607802f087a187405a80b7175123ce07887cb0e7a1834004848f0e5a14ac6578e2a91db349c0788d9c91731ac403186ab2786094402f80610f961f34216812b035e22e243ecd8901fa367223ed4d71a5910b601d86b10d5e344a1afc57d29cd018e03180f701ea37540758d39130209446ce80e90f7e1f341af8daf07e10d7e03180f701ea63346ea42698c822b52031c2511a1209a4031821f0859018e13480631a2a1efc39a873d0f961ab4357835f0b82138c26185591a3e094468487bf0e6a0874c688d1086bf347c3df87cd0f8a1ab43db92b11a2e138c3408d1a84d309444768d0880c7341400487bf0f9612ac23e82691a06043c1af86310b32171c43e88f300c63404102853f1c05018e2cc800908fa017c03180e925be14dc2578951119e0512479c87d0b3218c4004847d0f7e1f2c3e687b71a0e5b440fd8e030c6a2dea43ec5990c62002423e84ab04a234243df873503c2380c6a78d01043a21f4320823286bf09446848d1f06be340410f88ed9a2e03f468588ed02fe6332476c2511a1203a4126442d9a020d7e0788d1684d3345c1288d09038a1a4c68e4251a99e37ac07d805f01d20024247873f0f9a1aac35686b10f6e00ec9e18db71b1636e40258097130237cc8e78dc7021a09a435b8e3304a223cc6bd843311da0d7c708842d078a354470288c1073e103c0f389291682544c1188ddf284a38e2479c6b10d564f0c6dc8009091e1cf43968dc11aa24f141719749018123b607d8deb00121ac435593c31b7209a435b8e33058636dc025803b012e473c07487cb0f9a04ac09b81cf011213aca5245958586025c01d87bf0f961ab4357833b01be361c11a956b22de05f42e0425181f600243588deb0d564f0c6dc8db71302371c128804b0076025c8e7810d091e362c02f806101d223b447988bf085a50b46b3442d9be600ec6d6426981f61ac46f586ab278636e46db89811b8e0944025803b012e473c0868009091e362c6f9805f0e7e1f342ca842d04d223b447988bf189e359c6d6c35f1b5a3542627c05f00c203a4a16426984a2018407486ab0f6e53f413482e3087e10e406092cf189d16566f58e15058203ec35886ab278636e46db89811b8e0944025803b012e473c086805f00c203a43e587cd067638449d3952501be361c6b3812b05c6078411a919104d238bc27188ed1c4e23142ca81429c2b03ec6f58db71302371c004848f1b1637cc35886ab278636e402f80611bbe0e64a7e88ef12460fd2709c25100c2542a701c05f00c6380a708c22f0676037a701ce030285383e23e84ae9c07232c4a284ae9bd703e407d8dd49bbb073c09540c78206031a6e9c2c523b10d7e026835e9b8b0d5c1ea823699c7338c7104db781f653ba6c3c7350e7a532c06f8d6f846a154a6aece3d1ade38926a0c2ad286122e66c189811b0e0944086809701fe35043e587cd1aba04ac0dd942d1b1e22e46d64d99858a46426bcc2172bcd002600486af0d5655b4c67432385420bac19189109acb05749f94d4f9a2a14fc68f4d378326637245ac8fd1169338e71b85971ad1282621e88588cff215c6c742678e6a1cb4bcb8796819705ccaa5400d915e02b2004c0091a9e032c709800d038a1a746cc400d8012353c006811902e219fc0658287007a3854c5e8a08801b35940658e13001a38540048d4f0cfe0a1c1338ce31bb90a1e3df87cb009a01442e140cb9a6e366433f80cb0b56359400682869a6f19fc06585ab1aca003470a80091a9e1cf43e581ad0c1a338e39e872d0f6e36da504c03d0e5a473c09e985907de32ba464cce319ce184c67a467f8012353c33f95e71aca003470a88c904ce374a464c0cb1af252bc70788c91b8a1edc0048d4f0cfe579c9f194cd0d5a509470c86d71aca012c0368a091a6e07acc784d798012353c33f95e71aca003470a8e131af2489c0d68ddd8d2236626e9c73d0e5a1edc295885d195d23260048d4f0cfe579c6b280cb009e099c6bc817d119135e60048d4f0cfe579c6b2800d1c2a1cf439687b71af236646dbc1c10386374a6bcc0091a9e19fcaf38d65001a3774709400d8012353c0dc800c84cf00246a7803d0d621abcc5e819d001b07146bc8d9904ce0032464d5e70f7e1cd433988c9079e21da464c7bf0f6e52e404382b9106e178233fc0cb0012353c01e873d0f961cfc39687b70cfe01340b881192a3208c48e780a9016e073c0e68e150c1a36da33fcd65119219fc6bc4ddd8d223852464c0cb0012353c01e87bf0f9a046c0ca822d24ea473a33fc67f0012353c39e872d0f6e23240e281c1038638546e9c5331b6f21946574d1380964d82464cd9903c2) (ReplayFast.packedGroup 6 0x1f6427087f9108a1a8c24b874d304e4bcc35c858913721bbc1cb941514b5289e32b8b1b14be2c44c1382650b2a289a531c65709c2165432a862b0c3e220c01f80411636289c52f849704ca414252bc33507d929562be90ee94a72ca4514c88309c11926324879a944b11445594a2385b24eb41c291f905322054af99114944304444ba4a19910622045944a158d4646f2508c2eb2065242e9158727121528363a892fa93ff07fc0fb8f6693fb3b4c0fd8e9e93eb145cac149f39fb60e7c7f849819f4a4ec47ae490f837e44da479d4a10bdd23a640295b089c3270455d44c382d63cb2237c4ad23710d763a9977884d318c4b39835d011209a457c846f04d213841ae808909865fb4578864915d91966351889512024a6a261c4e108de0374134835d011218c48a781990c6e2bc2237c35d01121964487863106ba022400c84e108e626040ab88f308de46dc26186ad282a23a445c9536935f06648e649818cb20d7404486410c7a2b5232cc35d011218c4b398af904d31384239835d01120064318967304d2055c32c846f0bc623a426191b7121e2b9c31a8b14921f18dc3208ad891eb1f8c96c48f3902e0fac1f387cf053223b626185c68cb309a431884e101ba453c2398157047e19641ae8089007e0104b3988ed1b3e1ef447988f5121e564431b8a96921f18c406e914f08e6055c0d9823e91eb00fc0208ad1163e28a4531849704ca187c0d9905091e71cc40d9980500d519661ae808900760104bf7865891db205c0ab85e30b821ee43e7916d0816470232cc35d0112138413486310cb123a6a0a829910660f9a32cc46f102e055c23980190efe1d6c2f190290986171c3e791c10ca720cc3c8446f902e055c2e097230f9e4e8a134c35d011200ec02086312ce611bc13486592fde194a32cc63d15a1194e31e865884d318c4b398269158516469c984392f0909a6585803b00825fbc134446f89c20d74044863108de1644b4a8657008218c4b39865316162c243de887f160d194e31896730cb2195c020865315c61ef443f8ae08b2318c4b39859111da2c2a2c8c6312ce618f43198b1488df13841ae80890c6259cc23788e90b2218f4476c63715f91646318967306ba0224270846f11d2211400c84c5302a164456a8aff160613bc24b874d1c362894476968b13164bcc8978b071b3e295a476c2c705965ae453645918c6259cc1ae808909c211bc47484730ca62b7424b8adf003213140208e1b144623b42c888f30bbe2b8438a86f121d923ce01f80411b3e294c132886b209123b624b804110d64332474c019098a18c45858633162a605432cc63b15cd11be23980190c621e1488982992bfe11bc90044e186ba0224318967309c2196450a88e911da18f44fc48edaf16220450648e98c8227ca32cc35d0cb2022245cc81704160df43f9487d8c4a26ba33fc497225d196632286312ce62aea32bc7ef2c61195622b86568b2b116432a44e186ba0224318967309c2165232bc20b06fa5cda270c35d011218dc2704655859e1d9ca6f44e18c6259cc2704595962a19144ff44e18c7228421aec6312ce6012c02884e106ba2bac8a985030aba2c64239863914290d7602886312ce61384027835d142a11cc487863b161d1576027804b0e8a1ce41ab44e18c6213842ae859508e652043208ad70c92066456d45958b2a27f432989f48b2b195c32c8ad68abb0144027804d0c62205c2e387cf0ada0fc4239855d0ca2196456d455d93ea193450144e180a2013c02586310f16454c281855d06ae11cc322863714050d76028804d0c62193c32a8b19161e205c8d740d5a8ee04f2029c0d50eb603547c8875709c23e5c0238f6d06ba03543ab918b1ed6014c728851714422b1c17486b71ede1e3c7cf435d8eba0352029c0d50eba16547bf80431d62014c7cb80ff29c20354399872b008e3db46b68d6b27aa148c7cd86951ece08741088f871eae10c4c2f840f1ede19fc50c405380a621f4728405386ba0b8c02980431d62011c7b683371ede000c02c82e91ed6523c1c783b107763dd4a188f0c90fb1654029435d80a603540218eb106ba394407f8097062621f4060435d80863ac40238f6d066e3dbc190800100b22442029c0471eda010c75883371ede0c8400080591efe19fc02989111ca1014e1ae8f67008e3db40218eb1066e3dbc33f832101aa014c02a805700b621f49ea831103823dac786839f11e121f63ad80d486bb011c7b680431d620cdc7b7835d0cff03540218eb1008e3db417182e705d63dac728918b0ec24f521aec0431d62011c7b683471f0e0cdc7b783210002015402b805906ba245c4748911048e39440f38f57037a3e5c34a8f9a8b2b074c0e38f971f361a547b344e19f1a128e27084a281ab010c75880471eda3e446b68d6b0cfe020443e8343069203542ca874690fb22e40218eb10cfe040c03f8081008e3db47c88d6d1ad6546cc52829b0dc621f245cc0431d6219fc081807f008e3db47c8873b04b60a6c43ec6e10f2919fe0238f6d1f2235b40218eb10cfe21f445c86e11a6922e67c880471eda19fc6b680431d6221f46b5951b04b6153c14d82b505721e5243ec0e3004e009405080a3231e5aa4261467f80863ac40238f6d1f2235b46b58343066e0d24a8d87472a221e4a2cad511282a4a8a23ed43b11ea545a216c1fd29e5)) (q (ReplayFast.packedGroup 6 0x1ee43d983a895bb211c9b547b18fc61ec256dc45f2eed2b66115979295af20046d14ad58ffe5df2386c7330e192b4640a962095971df4ad4498f8fca263a563c7312e8909d63ab82749587082ca334075802613ac16192788017145c24c88a7015e0004005807495771664559c6e125611666105950e819308140ae810f0b320324a634aad96ca2d2421e8b368f131e245b3864318e51e26322864116ad167e23a8789270515162b5859f0a8a25744b84a9f87e20fa4092961e952f004c0d194712c552a261ac929a95033f5477e81f71f3129b63f48a6c94f31fa44324a6d88a22192533c1e51d5d28d653386171469299e57986211625298e39587310aad297e55f8883155e2204c038ab694971ecc3dc85c29487395c80e8517202928fe40485c294770144026856d2b7128de0f881ed1d6128d63098af6945f1a5c349901e945b2654a2e924e94575edc95d875b09f21df435786ad0f7e0024ab5848f0aa6155cbf7948506a6538419d8d290c5219ca513c33f2b49286e00997b725760b0c3be84f9250a154cb8d810309ca45bc3db87cb0f7e60b42eb928b0b81282e1ee87d093f315442a587468787082c1e149eb996a09324f2c20b292125160ba95072805244e00991a3240522ce17589128d83190431a8b82895f040c98480e109f20cfa1b0c16706c2466a064c8b3128a032400584ae876f1f441db94050d820ee43bc9870857b0af41da9477284d277e0be813d0416509c27385df27f620acabf84850751264e20193dc9077202c41d482380261f0441a8355058a4cca3ebc3e727160faa3d7c0f32ab11e7e0d981b10242083c0659483013e040497e80e1227206aa2c5c2db01b602a22c1c58b0f3e160a3c0c767062a0c6c12b827c8d73004c0449251058620da32bc7570e12573a32ac3eb136a0fb2134c013009a335203dd0d91d06145c86840798fbe186c976963880ef4d2c968965a80eb00e428b84d5262100ee395873b0639004e0098d9f007501ae3f0843b2f4501063a2852e807700ec009c013110a2ab201fc45d2475004e0098ab28077004c01d8ab2807b513c1328d588077004c03b807524da57bcb85806b2bee1d7422d824d1c61006689886ff10162a9c1e788368027004c32a8a4a8027004c00c403180621a6434e8f1880633cf434f8f1a803300c400c807700ea00fc020807900f6178c01e803b073e40ec81b857d151100f61c7807700f2102a01dc07700f6178c0188075007a01e47968aad0ba22a22018c01900ee00f401f807b07320e6c00985e300623c9a009c01328e900660099475003200ec1ce801300ee00fc03d85e3144e208c821403b8032004c03b803d00f6178c798803190462ab200cc01328ea0e3c009865700ee00ec01f804100f22a7c2058e6f210e40d41328a1b0eb259e429790890a2e29e2009c45700f6004c32b807900321c5422c82691a761e6200cc6b90f02114432b923b08ee299c00c92cd23c209a40188a2e80331ae491d84771022114400984370f5e5c5c00c47af94ce1ae491d845d265618c433889930f5e1f5a4c9c03b00825fba3d7c7af14be282c5838b1115960de40c6856b0c2a23ca3d7ca9714f20b3427986150f5e5f444c989350f3e47423d7c7af06f246340c689e493275f4491e92c10f5613cc4c98615245627e23ebc65704d228fc5218a2b145a28dc51d8a350d461f5c1bc899280331ae491d84770f021144134801923c228bc533865700632a7c4f58a97150200c44ef824480331d6403a86b90f022044134801900f61304376879708b25c7a52dc777018a0cb2009c4510d725c2c22c8013002b1fa43159740802709a469d807700ea093400a801303565b0c42d986f0d71294e3f2937a93271ff4bfe46b98d722aea394d36723665baa32cc74f0cb11ae676a884504d201dc03a803b008201e403d8657145e2a7c3ba86a30d72286c164874f0e5229e453197ef15122a5c540890789ee46ecb75472980ee01d403c807b15121d6432b8a9f0d72286c1348a2f059234ec3ba884522ae49a454046b99106452455645138fd2217a287c43f0ea21a8c1328513225e143c9ad89cd120a1ae44c6450f8a1e146c6c887288a2710fc3a8898b1326252444a890713960bcc289935a8d73144417946258ef25ad22cac61b0fbe1d44976899489c3125c3128a28872f3c7c7a0869b1e8509a6270859509c20e5c1348a2514f109a635c861f0d72138432b8a9f092e0e5c03b8075007e010403c807b04d2367c525826520a2609c3158a9694534d6c68c912e944b1d9496249858fc62612270ced509c1286640386ff10690e5e1cb84e110a628621cbca53072e16562ca8a1a872f13841cb888316510e5e1cb8a7914c62a5c3b284e1072e29b455687f914521f943a786a30076010451282cb06f218b429984ed09f2211403b807500f201ec5448a810ad21dcca2f4a25872e29b45568a29144a01e403b838f0816099403a807b14b62a22512ca2514cd28a65148acb2b5e297a531c765007601045314a6d8cae2a7a531c4fd0c4e14ca52dc077007a00fc03d85e30ba23c9c821839b2075289e57a8077007a00fc020807b207e3c842be85e320850e5e52983970d7301dc03a807900f62a221cbc07900ee01d403d82690cae298c32a8a27152e2a7c03c807700ea01ec134899512fa25944bf871f0ad2) (q (ReplayFast.packedGroup 6 0x2ae6110923893b71e0caf084bb01ba11cc1ab82db05ae36e401781512745243623093b290c70aec1df428391020a0a194c7eb106d0a0e7248ba10506218c55c428385062e84431863713b62dcc3ba8871100232845e98625095630bc6448c7f002e184cc1a8b6485072e84431863713b62dcc1418ab919410a0e4ed82832f6a1e943b984f71742243442282cd1c920ca43a4889e85073c845d088630c6e276c5b9890d19ba1de437f913120520a0c5ee97af237e0d64aa397eb19b232ac5898cc89e43218c4ed86371e423cb43ba887110023222796cba110c62ae47244f219742218c31b89db16e648cc6504e4990c618dc4ed8b7319412e86724886390b6220c49a875910ba082c431980708a211647988c2c90b73c847968f3d10b64e345d0863713b62dcc63d4f3d9e4251d4796cba11e4f220c63e4f2197424a62728c8070c4a1bfc25588350b92166a5e9cc89246631c25d0c881174218dc4ed888316e617945e9862f10ce2aac65b93ec97a72e8431b888328ea457c7284ba1910218dc4ed888316e6243449a85e510ce3c847968bd31e4e116422b8f3120522fdca278ba09e632fe4a278ba29e4f18bc3ad8ca1271a4fb25e9c5e517a618bc3ad886717ae328479893ec97a710dc42d97751e4e2f4c4de8bf69e630b343ba83289e5b220431b89db11062dcc6158c2f185a216c9c64f27a71a2f544de8bf89e4322044ed85e51cae1d6c31b888316e61144652938d1941395e228862e9ca362dc589862d18c1392643393ec996f1d6c9c64b738eda61da55cd02917ad2aae6509475193d2a962518cb72dde16f22f9c61b09ee01e42f9871b2bc929fe3188a7f265618c453f88110c6a18e4916946916e529fe31b8a7f19452a7615996a294ff29fc31b863518e529fe31b86330c6229fa547c09b01812a1e3ac938c832b06549464a7f991629de40a87832d5e478c14b89c31a6a141499849c3902a1e0cb5789c28d7b13e4a42810323ba155a2c3c62d017650a22c1c8472fe9147e5528aab1cae161c28f8ab10b0618b4a3a875914ee2a540198039006a2a1cbba81d303a2072c5248e490fce1a7434592f08b07147c558862b0b0d147e2c385830a3e18a453b451f8a3e3c9c54e4583952a160c35e8a8e8b0f160c5478587152a601c55886bd9e4260a454e8e51131625e49668a7f2dd62a1a2c3c583151e1af4440973b1571160e2c385831caf395c53b861125c62ac43108a869caf184431186bdb00e2ac22c1ca9d006e160c53b851f1562601c35e9377150d1af653b898b12f226b43158a948a3f1d3472889911102255c55c851f1cae201479645838b061af49718ab08d7b00d435e4583806a160c55886bd8fba39444c8896927822a1a2c1c037007200d43138a95150e18cc2b585cb0fc6160c4b389630e3e25e435e87190bd9161e7938ab10b0e60a455c4f2d952a5c5c53f4587950e18f43af88030b96159c2c3896312d64554256870923ee29fa2c3c039006a160c2c386110fce527c22b8a489e4f60a4790c8811571147e3a8851e9ca300dc01c874b1ca13c66365932c9dab0474b214e83908615a498692529233268c48c451f806600e4279861d0a3d39bea2c912e925b0e8c49682f29caf00cc01c96689ca31f7435e4e4f8cc2491271ecc1f08762faa0c7c11503f2063a71cc803095a1dbc32384f70ad648942a040138026495269bc0131a6d069600981a49c67004cad54e31802662f2717c0133141389e00996cc9c4b004caf64e1b802655ea70cc0132285385e009962a9c2b004cc394e1180264c824e1c0131385029600980a49c1f004c9a24e05802648fa701c013301d37ce009936c9bd7004cbcf4ddf80265ea26eac01328fd371e00993689b83004cb2b4db980264fc26dbc0132c2d36be00997589b5b004cb4b4da380264ab26cfc0132ed9367600996fe9b2b004cb674d9180265c526c7c0132db1362e00996409b13004c89d4d87802659126c1c013242935ee00996189ae3004caf8438380260e0a6b6c01324a135ae009911a9acf004ca3e419d802606726acc0132895354600991d69a9f004ca374d3b80264eda69cc013279134d600992aa9a67004c88e4d2d80264aba695c013254d349e00991d29a43004c93b4d1b802649e24d9c0131365346600991169a2f004c8d44d1580264792689c01323a9344600991ce9a17004c8864d09802645da683c01322dd00be009802e8113004c04449b18eea26c2681c1ad1a05341628b8e4e9a0706c49734d018f8620e266ac06f0499330e3ee924a989f2024c01471790861c5a61dc7e32e653026423932693d705fc4f5450f9086143a035c37900d52f961bf9372975310ecc3d4b298e9a5af258fc7df22f90b9638d82e49637184cac749b1900226c258ac8472d612c4e30993968e871f7cc26470d8e861c32588c8512679094623282508b230b2c2c843a188720e82504c75314112c3e0808dae96171ac4c494b098cbe5d2a2c4c7e30b1126763b7899c960f1d34b474b038e9a593257fc11129d52bf62668e0e8b1714142c54a2388ce288a57cc6af1ee12bd62b7979a95e303acc044571871215c21ffc20b07fd2bb6105934295d7082c99c4ae784165132571c20b28a10efe10583be878b082c1e243c184160f023fac20b0fe9014e022805295c31974c4e4adf841650123dac7b50f6e) (ReplayFast.packedGroup 6 0x3d8476681f71f5126ae4d590cf14ce49c299cc70701114cce7ec81e31f350eae1d5931ea66318a4b36532b8c42184c6495327871e523a992c50309f218ba04cc099018112d61708387096901063998040a64740d41be9786a643072429653118bf618ba986c4ff01514c26396873d0a6543b687683c0a603264c14050eda1da0ef2688c7cd0f96344297fc2d11a154bee97d97e118ad4bee30f862318fd4be61cd94c2a5e7060410a824c9d530114754491589ce24524d5d0cf1ea90c2618489aaa5db021ca0f52e385863a5a8cdd4af23354b66012827ca5af4b9ca0392d1878e0fb2185c2f906161d1a962cae319694ace398934ca55f1cacbb1430f89c6131a17dc2fb061d49ce05180e699f71a8c3528cfaa4334a2421c8ba486230c44abe50ad8e625ab2795d04121821adc856453f8a7e56f278bc1d703b202e422d4f15a4e631c2789c9f31e263c541cc8f169e4b3c947958f2f073a4102183c1d7060e0762792cf2b07360e64792508982d64862795d0391e560e7c8444f4f804a3d3a93bd569280e49da754c0491d513e76013966e9ed310a43e84e479f163e7435b8f689303391c4c04f4f805206aa688c12b1a213aee75d81eb1e9d4ab60f98e9ca3ab15642aa8501098926064c091d51d66080c7a352ab83c607b40f78fc8a54f060ca9b528d8172022293cc0a7005d39be737827f24ef1ac43e851d7873a0502802c8ef04d53f7e8028fde9fbb013c15a808893e727cc1cd839d1fb94476344869b21053a56345911c9cab395474a44c3a352130a7a9cf5303da3f128b6c4d509393a5e025916c9cab39540f281e31d25395678281f71d2d391e8ea91d703e207b474e4e459c8e395407b80f11c89395672a80eb1d99391e07980fb01da391a843c80b210d03fe02580ff011149be6158c211b363092138c3ed23161bf4138499d98e232844ce8c929e1f1e14b574f0986fa0f0a781c1651e113a5674a8f0f03d63c0a1a8c2db25660d4287ec4cf21f949b60f58f509d53010c754400d801a55220a2c10f02893c360f981eb1e193c260b4815d1ec505b60af816d1e11111e0b98101088d49563ad921ea28f1fac8a349bb808a00d444688c50bb616344dd525393764ee4a0552518bce213442593eca49f1434ab0524b91022d9291fc63930b51b063608b74a47721344278672a4670f8c91695e695fb1cb439e852e916f14eca9388b715f948b6a48820b1415488634986871e890ebe10583af0fa148561819666a4071d1c302966ca40305dc70d4441927611026d1c3851b4539262b48e48a3f3204c2e151f789e659ea8f2cec71f4607dc7ad51d79e9a3e940f58eb8a3ab47540fe81e703f23a7a8eac98103ca078c7524a0b8b4a282a4ffc9fd13fe078c0f48eb093fb47544ff89fca3ab3acc7a382051f5d474e8b4824d030220e28e7d807039651d2064c53f0191002e26a800aa29b184c8a651bf8c2a4dba8dec76f28a51b9e2b592ff2ff112de9de84b7052e022437382c507d146ce10586ad102a50228d6c2cf0d561d8c3a3461b8c365b048d692ea819303ac06442fd85fa46be12b8278a35305a40b6816f1e29466e39e87350aad463e31785772c6e073c242852ea31b0bdc184951aa2fb008c0a880de9fc3394c1748fe0a2f3095419c804f09d21b0c8c583051a2654b24bad43928e5165e2cb810f12e9423e0c085da93ff07944ff504d8052008c1704df584ca4a6c6fa93769e6b4134847839d1e6943763c5980a936f1a9440185cb0ace25b625689b712da46e2867c13f24e2078c0f58ec0a023404428d8e549f731a7c7a04f119f723c441ce8fb0a097437482586b7219d45de3aa803ca2df3f3c34f8faaa2db040c044516b8d3a1a7c82a5155a2aa3fd434c8ff2a2ab1a7c34e9098926f1ffc49b5153809a013c1f3514d8c720634b7e937ca287013c15c8088a27716941f6507784ca288a737c25904fd00f61bc8439007939b69b384971cdd39963f187e71835284683b8a1105ce0bbc7364a119422399288ec69f0d3a440a73dc2e91cf533b685c840f1f992df61328fda96f72dec322863f0c7233b25bdcb7b170618cc5be4b7b8c7a18dc5bd511b90125c9441a4e5f807200dc0198e5ea01f403c85f868b1ff9403e343869f200533963a792f894bb297436d8a64999f190c31f8cce96df2dbc5ba863b16f92dbe32286410c7a2dba665cce51995401680786b72009369e6d3869d0d3e435a5b8c6410c6e19145b851179eae07ac7614ee3a1a6439435b904e977f275c5b94b41977e11945a04a2b895a3b8a50dca1b14565e7288ac77d29254436a0b918b206943b61c0827aa19b30244be50878416100441b5049859a118420c50478f164532713c5071c4d40ee3318dd4a06f11ac553503586fa10041e150339e660e748234fdb8ad213cc24b9377304e288c4c8868112ae1472511c49725ae4dda4cfc78505b2119c14c93ad144658d404f8356801f1b5c37b899f129623dc258800f05153e7e05a82d503293e463de8c9c942b0de450a49db8532276a7c6c451293d3dd62748f71890a12927b6c7590ef61e427b5c11131893cf607594da938715b432d89c29e6304540fb81909c2f068c70b4f2d809e09546bd4f218d561fac3e84e49850618dc9914cd9850618dcb984cab945a4c949854bdd86fa0efa5e9c17d2ab92e862d5821b2bcd)))) (q (q (ReplayFast.packedGroup 6 0x325463986390b2a4aec63245f3886e2d9c6188ca9192a4604229818d17fa0de42f94cc1910231c25ddccf919822eec60b84e119e5350e00b8d42a30332a464a918128522e9aa28c7590f2d2df63aa8b7c99ef212467b8bbb198233cc3b79888a89b1d6c3848e2f017639caa25d41b0f29456e3ad915aa71f18849c7543d99f233f43f19124a52314b43cb51b599861d2c58a89cc880f101c04451258ad24a44b7550ad89724f5a78bd26918e5350e40485d5086e3c5c6a1875908ae1164c0387e92f963a0430881bf039618b41d5926920ee319c63b8c2317de2e6463d8c5718f20de41658ce50eaa5c7283bc84520ee309c5ce8c8f18b6323463582cb0eda455a83bc6370ad22024c5585ed12fe22444ae828308ba21a49d980c320ee32ac94b8c6ca0ef307c5ca978918b9350e78b8d431b2f41dc94c4d43901217542b6865f2d5644940cc8a3b2e7e074c48a8e270f7a116c8568d972262350c8da50779102324c83b943b19b20a0c631889125765bac638543b88ba055ca2450778c6e30bc55b845b17f61d741bc87e71d02328435287ff2c5a30244ea897d121a5bac5eb80a518e13c5e40485d50b92320478b845708b2601cbe58bfd174e18443168c950fce31941d5856920ee327278bcca919023c5c2b6865f2d565cfc4878c650e725ec463995470dde60dc92c4f17990232a43108c310bae20242ea84370b923254a1d812d08b63c5c3ae87eb105a3a0492c8cfb0f2652a43a58cc30efa2f644e68b1518e504b62b487df0c4210dc2298ba725d6272c4b28585025a09c278bcc950bce320421b845b1daa1e646188bfd06f232a455f87131c5e389478b929518e6061c2f9543b992a32a4640862f257631cc8c087430e9660ac92c42719012055c200908704e25122997c74b0e853126b9d81bf2e791c3e89a890c8757179c3f58757075653ec387403d8e9e00f25d6cbaf175a60dc5cf4c37989230da56ac56915a925ee3b987550596513c9c892350f4a25ea487c90f22710eae32b87eb0f7a0eac997542d8e3e44baa15d88516e5336e3108cdb182e2eec5148cf299b718842b4858112c625944bc89cb2dd6330c66d54298ea61d0a9dbc4f9067e5aea950c2bb07553b36950833e9ce739cc2984af18cea075c9db8ecd2b3922beac188af15e149c60259270a84b13e4c3149bf860e5a121b3c04b25c2483c1b3845b070a26fa920d2411ddd507e0c09238a6e3175c2ea86b906ce1eec10593709ce713ec73954138ada5cfa80ec68720394f062b684fd2e7d0cf6198833d0e8d3b4676893c11f3607ac78052419f0a07ac920540783fe3b229e9d8630c5d34ae0268153045e34aa3a0c72f0e8214ba956cc5b18ca315c60f9117831a39226d5d2cd27a527f64ff89fd222e07bc9564d97a316114c1e348f3831a23ca487c90f0c5d35debab8dae9ae735dc6d58d730402365aa02c2e308b54fce2b69140a7e336e41f553e79fa6079c86d400b81ee002a54fc7cf153d277eafa89dea7c7597cb3044c382ca130a724c6131c9127fe0c389fea7bb211cb6d4ccf8c8a333a9cbc77d297528be33e8a2e9ce3088cc0c40a1814239c28cdd19b272d05160ae8144a54f20cc953416d82ca05b29ebc77d2fad4f260b998d495eb140457a4913a2a6244a9e2c74d2d2523c601b88f0a7870214abc4d8388e6360a56ec77715b9242e31c890a9c170aa4c204dad909e36b26cec84f1b3937ae4098dea9ae31d146b84d7f9c1635fc0f38da89f8f3e147e381fb21c535de9e181e903ea35da9e1ce0d03ce36029e0c1ef03e63aba9ded83d204923b633a88eca47f1b045b8923e8d832dc43604a0b8ae234ac50553b996d618dc5b64317862e094422f8c30a76f16848a08674875b20b4a1f83ad1da94ec633485550b5e08e2387c7eb0e1e20da9d3c809274e20dc3878f7527614ece11b85ab04794ec6a4a85c6a74f20243dc91210b8d09c6239837d04e240d29cbc73d0e6a15629c7c61319f143ae87591818c6a190464a50ebaf9a31ca798c0931e612f7e309862117bd424e156908886330c6485698669d133a248838e910a2e43ba738c3432301394e247800906960d14b294319a15a0c6439d85529487394c521451b9ce2146428d90929d1343ac74485151d1943ae28c851b21d54046a47931f07d1394e729901086cf0da41b38088a7170aec999525f806a497a999d0ed05013eb67d6933303d207bc7aa4fad9f5a3d940fd9024a5134a249eb4ecb94ce1a4c4d547619d961d84b21802b09494e2627585daa1671eec1f64e7fa166145c73f48f38ad223ca66eccdd09ee33d29bfc1830bb54dee11492f69ca7146428a8e528d8f46bc36387469ed321cc7b452d996862cdc9b6843f16c91d8e3b192d8a6e7180cb17536f890a15da3b0c7eb0ec2573c08e9427106d4db65ac8b5d16ca1d0c5ab536b98fe4d1e30b8c76a4db13f49a34ebd89f2571238bc7df0e2d348e3db87cd0f9634b2522cd2314893aae0ec81d7017e116a533ca671d5607949364eab9d7a078c7555369aa7220da7decf791dca07dc7de4adb8ad62b6a9b0c33b241d4d3608386b8a697152cc47534596b22d942ca8b5ca6872fac62e8c1f165e2e52765c20b076620da75dc7e908ae3b52753cecb1d7607940f18ea6a67b0afc98f532382025bca938c1030d71433e20093229d9b1ce40838a8e94cf) (ReplayFast.packedGroup 6 0x3994138848f04ba344c29744178d822e0c5c38b3b28522dd220ac8512b6a5edc212943e86df005c096436da30231ca138ccdb287a337a096c5f30bae20240968d292bde2ae41388459109a57bc3f485a90ef619ac3ac91e110124b3469485ab0b42175c2ea841506da0dbc19e80892a6a0084512850a882b4a8432b8377300e18443ac877b109a1fa4b368ebb1a524d8422e84370b92433c9b48a250dde5bbc20a8417186a30fc5a7855f14cd1056c0386110fd257bc3188d2908ba186c20a8a671caa3a9c4798579163e23d42af8cd0963f2eac5ff8b2f1979105659c8569082a24d444896eb25822da220ad7d1082a0b2c59a461b8c36299c7538c37163e30cc61d8c40963f211cb53855f09ee25fc61c8b91309e2f12138c12d101234a42f985d72bde16ac3bd866b08ba478442685d5086e2c7c1b987a91fba29ac138837731460fb258fc12d2bde168458f4271956e27bc9a48a9a825b04b422c812d300e18ac138461b96962d34c1b8b5084e3186c096980704e217cc40485d50eb210dc22b8a2503a64e341d596ef257e397c5a28937926e31da5a2c5c90d7220645a94b3996d62dfc59c917716892d4e3a48b9d16ba2a646478c8d17e6191456cc46328551d2631b874908c63364956474996aa4c2c5af46b99846309c31b945a8c3704b413888090baa172421b8457190228941d5861b16ce2e9c5fe8c9518ca0b2c1bc818d2d0d186e5a98c4d187a5b9c628427184e211640964271825a5f2c2f9812d04e2186c61198070396175c40485d50fd249c43ac881908ae28940df81d3271a0eacb7793b3257e397c22e8b9915162fbc63d8c792f9e50aa30dc1570be604b4c0381cb0bae20242ea87e924e206fc51283ab0eb24e341388611047219a483b4271825a116409697cb190217cc0968271300e072c2eb88090baa1fa4938884b086e2a1c0ab8a25037e0eac9d893b3047218c42d085a926d20ddc3778bad05961ae422e8415247a186a35cccf719ad186e4ca96eb195909c640487e906b2175c2ea8a6b17261ae41b78bc70592115c5c98c47086e2fa451283ab187a37d4628412d8be6175c2ea8271189204b4138845b1172220463f8c2f19262d9478b911684e304b42f985d70baa09c456c8c8084e3320421b8b67157e32546548c310c721ea40c6861b174d04b62f985d70baa1d2409682712531350e1b6836f011109c62ea85d70be61d24096827118931ea43b0c881156d09c62ea85d70be61d24096845b041617542eb8749101222042f38c93156e50ec66c86b9269a39246318109030e09c40eb944d0ec214a23a4c8090cbe28ec3d48748825b32042f985d70baa1724096427183a209c2096cabf192a32a4096845b0f530dc41b980888e9315b46a1845a8be71d242f9884d101234a4af7841f0b4250fc3cc441796b231dc633818d082e48f4c3647498be61d243bd94508e9317cc4268809086e1ea462487490ef634a4af78e2708ba16843c9943f06ee31fc6118b59269231da624cc490be5389eaf785a10eba2c7e571845a8e9317ccaf785a70c4a16ac31888091a5211743bd9547259a1ea44268819086e4cac28f8e270fbe2c7c3cb87490eba21649b6845b138e082c4bc91510b52242c1bb835d17392c7e6138b49184230a43a58b1e9c4f4cac5b28c9318e2326c6178ab511e609141bc8bd717f611d4a244d439c4e504a3d4c7c90be717cc00a87a916534a6464047a98be600543d44987a26a2dca3d4cb290be615b46a188090baa10dc9258987121e1ea4740c88115d62fec6318c71089a2e9473683ab19351ea64408845185e31c46318f170ee61ea45eb877f2a8e326cc1b91570dde0b2ca548ba48f53157c2778645018a4d3c4af89590f525f4a4c3cb291a8617cc9258987288a17ca4c3c645110230bc78b84372782510c2d381870c4a32845b989d52266412420c8bd7058e60ea350ccc719be2ef430f86430abe1d54350898712aa4d9cad18f9119f92ca62f98437195218843ef8b290be651142f98d4315b133ce39887390f2d2b6621b8b67195218843ef924115b22ca64878c6518e61d442af8859139a25545948e812fb12b663ae93c1304a18a4a2184fd22e616ac56c8cf2a48322e422d4cf388f60c5c92045f39a8617cc67992ef08a24a62977c5f308a2350c2f98cf3314e350c2f9920719e54a5e3b687ff25dd481e92586370b9222049038cc10efa4aec631930b2a8e326a903c6370ee65bac4bf889112ba0a0c2328bd7240e1dfc061929718c64e3e3ad879699e7320421b845119e632527c8c48f0f7933ce9c78b670c7217246548cf30fbe1d0c892874b1d03123c7c845f39a8617cc9dc929928b21d647408437126f2d646118c7b0eda24da9dccd430be64ee4a2994598eb23a045ae8c27191e19142318b7313aa44cc22b845917e6513c5ce54539a8617cc9dc88090baa18dc2e4945328b2289422c83ab28b606342318e48a8b7307c9858c28a8b31d649348b56a8a75bac448828328b2514c18b545996921184a298b3ea773629c9dc8cc12576220478b8cd918c54d169a28b54a7735bac448828311023c5e5b28b8588c630ba2f9cc811a8617cc3ac94591e2d2df65b6930b17092d1e732863927722d1c59d8b7d1709516621b8b6718623254b4d8983246a447c5ec94538efe51422f9cd43086e17cc679cb671952)) (q (ReplayFast.packedGroup 6 0x30fe61f92ab1eae07d47a64829905e20a43e84cc1a55e570265ec6990d06407a634c1fb04023d72626c6991ec1312634c8fa89883485418180252bbd30fe0f381e31f0d30e60f281e31d4530de798935f279530d6427850325fe23b2570cae1191618ec6394c33820e0c2c5474c0b9f063d4a5ffcbff1f8a07947764bff83ce07c475f4be996862d9421d8b48801b02340064bc79e1a3a6a5e2cef11f0e07ac8064bbb907a20e43f59454975b12a425380872a112eae7c481eb1de52e4e181938a97230ac4a0c4b7196e2410c73d9074970f3ebc0fc8f66969f523c8d795f28faf1184923469590161f5a346c695169e1a3434890069707134c8784b7f841650225bec38707d92dc65b88e6b05de40c25b8c2eb05ce39825b5c1ed03e23ab25b4c7df0fba1f846054b5383d63b725a8c7470136619234acb4f21ae1a548044b4fa1be436434d900a969b1a846574b4b8d4621241bc964f225d2d1e31e98b8942b212450a4b4599024c646394a0b941631d42e88c8696772fcc4d68bea96730df4200938510165e1a505c5cf0b9631f2501ca0314152cd68bf9248963f0b5cc1d44078812101a522ca4531592bc671788349417282c341868b20412b86320863d18d1297e168802e948b1a4c34b868f2035280e33e8a029477213c9054a0ba2121a748124a0597e610fc5ce4a038d1e1a5c81149f7935a27c64488282937f202c94e49bb8e22513249bcf3721220e74827490f9da6080c7b348ed8eba479a42dc69521c50eae3be83ab25751d864418c90817b02f403147498d16407235cc7792aa66122133c7350e5a099c3c846a18012123c05f93088c3711cc1f345f38ef6588a2bccf9b2d663f62096c12d16c910967a78f9d024249e220ad32b26d50d9e7a48eb503d63e821b0c4eb0f2909c62738528825b22145b140638eb64a4200ec12d003a018c1388ae10c560d9a138c01d025a0c34404812d0f96018cc4a86310096013400e86ab0b92072c0df862d148a09c44f88a0313ee4c2c5024271825a018c00e81bf039653c4038806d2f3217cc239837480c704b400e80630c5638c2031c01d025a0c3409687350f961f343e2872d0f6e07440df81d304e2175c40485d52bde16ac0318d2c84e307440e5801d037e18b40e98271025a1f2ca7888090d561f143db84571cde114439a87cd0e5a175c2ea85c904661ae420a92711a5a1e448cd85ab141620cc5b88dbf1a3e355c6f18da91afe0d8220ac2330d561ab421b85c928b21d2449b427183a606fc0e581d1025a1cd439687b70bae20242ea80630f961f343e287b7276634ac696401d8baa04b439e85d71012007420a83ad282616ac138836794be38c2138c7350f961f343e2872d0f6e07440e581bf03a6018c52289ef1a59018e9388796803b15e409687cb04e2113440486ab0f8a1edc2248e6f0012175c2ea842506ce0134025804f00a201b451a801d00c65bcc6de8dcb1a7e36946b48e211aaa0a7c0af81eb099a26ea1b3c2710af204b422688090f6e11242ea85d71c66186caf792cd0c6216acc6d9271283e29141b3461b84e204b47198579084a11243e586ad0d5e1edc2eb88090baa186c938941f269a466c0eb949111d9186e09682332532481cc534579825a363c138c4250af204b4c6d941f04e21686715869f1b4915e63e485a10b4e04b411984250ec2078409680090f6e175c40485d50b1a34dc2bc927104e234fc7158d7d116e38822f9c7350e5a1e4c4198d468b43202409687cb312a078400487b70bae1754212857924e24d341388d3f1c563474aa68e408af304b46cb8232884b175409694b10e7a1cb49e944158cbe504a1d6c65d2bdd0eaead3855686df0a5c01742718bae20242ea8a35195e1ea422d820b269a1d6ca0d944d0f2104b61388451025909c6404812d04e215b442885f3089a51140d1890f082a507c1b7865d07565674398873915e20eb43c843ab84e204b4a22890f06de068c20a865d165216ac226856d0be620242ea84250756012c081920f26c24dc21d5c3ab283e2bac2e48a670d3e3a043509259174e31cc5fe8e6d18c910960968271034610541b7865d082f492c5b3436f825a068c2b6885114760dbca0944158ada214432f91e914760dbe6a887310e7250fc3c84271825a40dc138436d8ad24a021b3cb65166e1d4c96c42718be60dbc096941f089a21442eb88090baa10dc1c2827106ce395c657841506da15e420b84250c8a4ef22bcce9730be264a212d3450c6e2d721b6c415025a0dbc1388367195e395c2f9941f249619141b64415825a113422485f30baa20241b7827106ce0eac95f96ef195e395c1c2941f10a2175c2e48c8117762d1c5be836d082a105e2d598a307d510569de92e3252632721b6c385089a2144404842306da16acc5183ed30be26aa1b6d0251fb23eb40f29233137e3c021b3c8512f3a168420a42718be60dbc096941f0892175c2ea867506ce09c41b68b7125324cac20b93bd2495105e211932b2496409478081e51fb10db6226843706da3202138c12d070a17cc4048e57274a06fc3ad938d04e249d421a93c71b4620c4a53427188ba09c494c8611314e3304b96889110b509c6096842110a207440df857103a6395c30885f3089217542eb836f06ce0e14a0f844d086e320433a88090b92105c4fe804d0b4a0f84790875b257e) (q (ReplayFast.packedGroup 6 0x1abc53581c915fa0714004848f0d420f04a6c8dd91a8a29445308a17087a343a350cb2d06bf1abc0098009091e1cfc3e6872d1802601435893090d42071c0e081af08660d7a358c28700a201345628ac119c50d7e3e686af00e21ac4355827b078a01340098009181a4a240f08df91a960d7c6b04c01802606cc3e681cb0e5a1edc42f81c90f961abc3df88390e6a1cf43cb8afd0c5e183c9ed92748d5f1abc00998db00ea633a599cc0f1802125c60c4aef9c6e1a6471547c58f7e1f1457746af8f7e1edc357883895df087c10d8d228d5f636c00987b702121efc0bf8af08b432bbc00440b78396004e5998d4731b61efc3db8b33106e368427590cd016e004c004848f06a61cb43db885f0b4102de3e683c1077e05f492b4013b1b61efc3db8b33106e4334396885f1b420024247873d0d5e52142978013288205dc05b81bd1a211abec6d8b331b42354cc6d87bf0f6e2ccc41b8da109d64334396885f0f9a350c9a698bf0d5e176ca488e328d5f1ac4357862f033a07522d0ce31195e1682866cb330f7e1edc41b8da1003a636c59984eb0bb6354e0bb98cc96a300749bf4b339b422cb641998ce960319c4238866e95df15ec2bf8d52958b00243558ac515de125c5804b0586222d422f0d5530bc11b5e36b8b0496572cac442888116592cae5998883165523c617488f0a18301cc038982ca07f1dec81f47038e06341a859cb630ba22d624fcc77b0eb6152c99b89f89eb333ccbe4454b8a963d6283bc88316c53d663be95a70f2d143e91d850e9d8b1d5c8c54ea18cea4fcc33b49f98e8e27e4939450f8ce6482433b4325864a143a1b3c3671d423b140fb8f589d4307940f18ea09d773aec1f55075adaa5d02624cc4922dd4126012801b00460b546f94ff18f1a1e3c0534ed99db23fc2821d6bf10b93ade7a581eb1d6d40fe3cc94230f2d12868e392e504f200b42505033873a23c2818cee11eee07dc7dd50218eb65b8a80ec4dd09b643f280dc6712b6619d2805c77b0efa19d2719c81707d91d8ea4a96fa862b376418a8e3301be1d8c89e50079c66523a25fc4bf23f10d161a289f8904720242df8f050b82014488d88229fff58fcbae4ff797ae22045ec4781a2be1e02289c8090fd2144c7f6c01d10713f96c528f069f8f20241aa85c29bdf1ccc6f74f898efa571c3cb4f5b8e962ea212dc25b2dc93c1e37087ec8627059c18948bf9ffe3e247ad416d82da22fa189c1611e0d0bfe17f83130e8d04ae1c6812a9e3700bc69a98329a7316fc0288d389e0b1ecc3dc85c094ab3d1452a91089c53440479f857d21d116b62d68e289e071a047f648bf9e0622fc0b18f048987130c8d48ff502ce05ac78d4f39806a00e479c4fc58bae17540444fa98dfa451a24fc49f0a591c1638293389f4311ccb904d57852a355c69a4f898d0a1a047fe4593a44648322c7c58f0b250bce132874f05e53a5e3378e96881701c4037840b22a511be401846e9f073c9c6404f61910632527add0bf0d36400a7a9d0cd25713d2668c96b89e8f31cc2568ca29c970e747254f4188d23752798c4eb1d013c7624484c8983715ac2b48c74911f47ac3c844bb9606306a1b7c6a50ee2160a04ec8150dca027425d836e8f4f0b2427b8847111e1e9c3d591272f69223e27b8847256a223c4bf87a523bd3c5e3a991de9e1f1a8c7784707824a58da203c20b080d0a4e14987072c8d101e203883893b7205478789da9def20044018ca29de749ac64e4ef190920de43f393ce90ff21fc6164eeda2fe131a702c7df0fc22fba4a6c94d0de9157635191b4834b069423698310aba38126fdc74f04ca5edc95d86ef06b237ec9c94ebf89ee46ecbfc4a0d8fc2283275dd63d07e13ad628485070aba00ba6eac1a929023752758c2d92f4d3ab674d852a8d731ae43cb470f88c21c3c4de47d7921a44d43eb4ea3a066423211ec23d07a208e212ec2dd0716097272dce5b0a2e40fa74dc7310e721e4274bcccb218d39fe73f90c09d2b1f0c41b4e818f721f0441b4e7bb12e5f22735d63f249930fe7d181fb1eb52e1e5c38c3f201939866348fa5040e3d1a72bd15327e134be3ac8d2e8647023419148bf82da3c0c78d489d8066227444b88bf1c0e4eeca6d838f2809335612b8ade87ef0e6c1fb400f854a003a57ec009091e2bf2609cff71e3a0e747f2412982524dca606c06d19a9301e60385d10b96304a603cc070b9e3032720cc89184a10ec5f84df5acb24d5a605cc0b1f5640240fc8f62997b32f46fa4d979b2e2bdc0fc8eb0915342047e990bf1d1a3d04454909c98931a746244e33a35a0b3ca564e27855a244265ece95197937d674a90230d0e406a6f1c2bf266536fe12b98b09b7b0004001819097ff2ffc8048bff1f5607f47674da9a866109c16f812b005d22ce4598fd69b4b408c0f390e09b2f07f457b48b3a1063a3c7a190c5214222a657f88a91165342668495849b1f025ca718295005d35feba093ec9aaf0b6c9864d558092010c77b4b87987e2e1a57bcef11f9207dc7c34acf9fb23e6c0fc8fc695832b0457b8ac10c3e2b3a52bd2c31016295a6a8c6ff0fd935062a995d70aa934de1c392c29a5b1d6ca254d2b8d1e622a68fc80b16fd347640590b3107133de1be83c0958318843118ac096d72dacb874cdb867a11ea66bc39b1a81334666881e730f933467e481f11d85) (ReplayFast.packedGroup 6 0x28b459050cd95462a6c5468a2d14f91e363c6830a831f103c0c7400b8afa002a860cb7f06fa44ea849c69f1ec5412639c85f925b940ee3c3965530ea607a56dc64b15b540d69458d7c9e2f210c78b4ff1870a4c127edd08725ce4e1c38894469e9305f454e90349d4357ac3148ea0914b07441e141a983523d2237dc6fb114a523cac64ce599ca3e964418c6099cb1fa462c8801108a202c7b58c1f28ea601c543843708ae1164308862b18be2fac5ca8c5718b61a941bc87e70ace18f47a988a118aa33943be926b18b92d3e228915e813b1b94028809c869b2d3ca4782bb0699089e11394489217185c4854f6b88a251d26e4d3371b92039a7b4c46920753c661be9387210e498c9c44eed85960de421c914c9dab1de437d97f29da7118c32892969bf318cc2b591f10b96184c0a0858487030e046fc431b8f521d74169844d2c160c6c15f928c94bf0b5452f4ecdb0d630c2759c4eb1d365ee2741c77d0ab13986a0b8a9d27092e1e405820b1afa2ce23e6c77d23a903ae5c387cd01d5390e25682669c6f2a741f64e31992a165463244bb8976300a715c43b17e51e9e3b987a695931d745644e219a2a610c0174c3d8ffe4ed23dbc7b7187938663e283c09c1f4384869857d1e6d37e613683be92f710e44bd4df39e323c826ecc44915d9372e0c687df06f210ec42c8079138e1c9cba74945928a20e26e4c0a30e8d09d63f7881504e91b4624786d086cb0ab41b283fa868b06348b3400980120d122a5c0090a9536fe00490489b4300247f8450f8012143a4fcc00913f116b600485ac85ff002417f4d2f801234ba619c009186530d60048c34905300244144d978012550266dc00919b50ebe00483ae9a3f002468f4b1f80122c7a1d5c00907550c2e004830a9477002451d48ed801223b25bfc00916fd2c160048b04884b00242124d8f80124eda19ec009067935f60049542861300241844d7780124d2a363c0090d8d35a600493309ac30024962431180120c4217dc00905f53576004922c9aa70024901435180120d424bac00912e9352e004918c9a8f00248bc4a8f80122a3a6a2c0091da925160048944895f00242574a278012289a588c0091621244e00489129a7f0024c18430580120c121dbc009076d348e00494029173002445c4d11801238623f9c0090fe5343e00493c29a030024ad24c4f8012313a671c0092cd933460048df2996300248e54c6980124812053c009014d31460049436988f00248b84c3f8012580260cc00923e5303e00495b4959700245654aeb80122baa04dc00901350cfe004833e981b0024a974c01801250325e3c0092a352ece0049538875300241d445bb801216ea5a6c00928712b0e0048ac2969700249c04ae380122b8a596c0092731048e004812295fb00245d945238012148a579c009287d2bbe004913c823b002408e4acd8012468a2d4c0090b512b26004917a958b00248c2474780121d1a3e8c0090fa1101e404840695830b3496d4abb98fe5cb46384a6180121df4399874514c12ae6399873b0f212a7e013802d0a0e342a530c54b0aad26764ce8c8894a300244268f68946b11945ea4a2386fa0fb250bcbc7266921de907800902063b32432cc3f03d207bc7a540eb970e03ac73092ab1e991f360fa8e6083fb1f340fe820103ea082475941fd8f9a33447d781fd1da51f363e68865280e3e92432c1e903e63ae23e6ccd120191f2e2a983190f062a723e2c7bb1a011efe27292488f6f31445918c468e93444477643f782ce0fda39fc04b1b1d1cf60c38d968e6b1f945a5472d8c264492373c7cf1aed165e309859681d707a4634400d81d6003236bc67d0e9102f61b980bc850f103414340b78baa02da358c7c1153d0a4e3c2829285eb0bd46df46af8fc64f1225bc783096d1ab60f690888d57202c96b46a1823e463a323c04f1c1d16863ef8e828b2f1f8c7ed45458c8e1512299c8032c510d7e2728aba86a70ab4c63430d81f2424a143c38f2431099e32386e6846713442cb40b79e0a446a037c7e31445003e269800e80270aa47b540098026099c039806f0bc6099c1af80b70012123c39e872d0f6e0a1c18688653186070c0d885330b42489c119861515e50c361338287016e0d7c004848f0d6228d498481af244d099e05b830d04ce02dc7188009091e0d4c65742678d42099cc6746a1816e2bba143c28700264304028804f009a02dc3568e431b96388467186d684670144026801321820a1c5628d5d009e1ab45668ac9046617346e4423380261aac3568cb0816f02dc119872d0f6e63a205bc233002602dc860806f0f7e1cd43968b2b10ea21dc55c8792846702dc009806f00e6178c6d040b7816e004c35587350f7e21d4119800927da62dc316888318fa125c63040b786be07240e298db03661f1408480b704990d7ec6d98cf002660fc6d04267802613ac9a8982c816f004c042826680271a8405b872d300a004c3e687cb035a02dc913835f0d5e0144025804d00e6004c004908f146a1cfa3e5c0b706be1abc036807300261efc3e581dd211e4bccc4a47cd816e0024247835306be1abc03680510036012c0268073002606bc0609227169a423c39fcd7d1c4235a469f8e2b0b1a07dc45b46a186be00743578073211e004a1aec43d06b902de39687b7016e217c05b873f0f9a004c0d9843331b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2abc4418abe803f2adc3ac801f00e5006e2858ab700a214dc025804d0eb22894a3a8f6b300e006c010801f037e072c31587990efe1bbc23d82390c624332285c50b00a1013e027804d1445142e3bd8537156e00863ac87970037179c036801b004201c45129807229218ac1ba850b067901460288a848aab0b241b740518aaa298c02580511cf61bbc38497c90a062b4a595c881157d2b4ec4d90cc94c71554028804b150a39ec531989b2f921bbc2818b2b1b26007c0398ad29b272adc61ac885155d2cae02580512f92140cc4d8a631cf6219c59586ef003e4332039c07100e6626438a8f6c8aab014402586310aaa2a1200fd775003e00848af930f0fde1164316948897d3202c511c4011445292633a91e30ce528ee2b6884f10123c824e1c1db2f5a077a114d3d5043a08a40ea42e18042009c015802d05c23d224b0c6891e05256635287fb1de1229645283be91271f9cb6447d78ef6311a355c75d109e36fc61a46418c821decb7b8a492512434c9a08c630d5631c43208be92e8e2f5c166934f08be258444993550be51e1e9a7845f12b244cc92346ab8c824a245249341156e2fec3ae884f0a06198451d8dbf304630fcaf79115186a31fc1689561194a06640ce8d7b15ea17445f480df037239042ec8cb50c7e1aaa320d2891492434c4278db30c82140c3ae8787147636fc61f837905a249f455b8bd712be2fa423d86451b26061c3eb88010ffe39044e18ca09b272fa432287751492434c1bc8849226e3904400987918fe1f5c4eb87e70ace172c4b789b915ae364c77a8e0892bf140c0cc86631a1519069448a4921a65d1c93e8a492512434c9a090d912be06646388db30ee621245eb82cd0c8231fc8ab97bb161119066d98c710c821dcc72097b313b22574be2946d1936518c78a495f97d229246d98645170a4a249a08c7121be1d7486c84ef27da5d1c9c68bd7194203143ff895ea1bf157c86cca4918c5434e5248c2e9deb4564b794e3d8cc65c02524c787087622046ad8a490cc257bc52dc885185929263c3843b18461e1c21d88811ab630845248e3d110a30b4c1483ad18524c647204a49a6824a223c3cbfb17c61e1c524876917e62fec33095ef21a529265248bfd0ef62fb4944875d0ed22fcc4278bfb086e296c5f586292e06566cb0891fb2fce37245f8931d178203145f788850c422fe477a8625095a2fda52dcbfb14b6434e4428bf894b72fb45248bfd0ed22fcc5fd884317c660a4af78bf50c6219945f489c117820b3452d50998b321f427bbcbb3107129264408bfa8ed32f8c5fd87690f0f2204bf84769a5122fec3b48f7717d22f8c5f68a49149a22145fc98290f0e09145fa4f7797f62204b858bfc8ed32fbc5fd86170bca2f8c9448881110a2ff45fc9245154e6044c14863117d22fd40c68b130ed22faa65fc30f283a20d23c3cbc106d617ca3b4c4f908ba18c49668787109a1da405f8747058e2fc45f9937912fa260c4b29235197e1e84c22848f2df52986425862d24aa303c50d949514c1371e2b484f3262d2e1e10081fb1eed156e10593031b46583422483ff2b4221445c3840108924b9c4288d1f023e4e1440583ff04160e149818dc70e660b7c6be855b07da12147d48a9c955b10dc8fd8aac9f2f07640ee8f73820a09321a8cdc906a203827b3cf7f03c6400a7a4c84b0eb233425a8cb4d0b4a58ea365c80b28ea1d64384929d0d962d4495e45a9841620144268aa72bde10041be9087270e1c4457e85a907da3d242ed4e738d863dd41d74e4daa6200748ac4d6b876a523a6aece9b30a932c64f281d496a705f4a9193131ab92b160be95e7023252448ca85a516fd26862f1801d0bb522ae0af93cc8f6b0464af383d9079a1ed42d287d08d831d746df452d858a341a24fcb531ee5090e3498f968167127c2269433032e14b46588d6b21a6127c22694330a5a35ac65890d92916090c05946aba1420e6c7a144418d364282137c6890d0a4262121c0bf089a47f49e481df0c5a065c3b488512de24fb43c88afd197902ce2268d6b23fa127ca1981970ed214b465886ab017e0b4c4d0826f21b21b0431681b30486434c05f8769089a127ca198197004a47f442884af1c8a1434171840d1c9a4f8c99a90df01663b7c455839b08811aae2268d6b093e14b465882d32866065c3b490d9134209bc8fe80bf0d561b060ef8e73010a48e2355c243089a127ca1981971ad614b465890d903661aac65896f10cea1b0478f8ff9201e3d9c1cd81408d571da4226849f2866065c01281b305a642c42968ac51ad632c48784243889a35ac24f852d196200941699433032e42c43b48ac504861aac878d0f121a632f2878d2a71d35437e8fe844d0a5a1da4b7893ed24ce0dcc69046ab889a35ac24f852d19620b4ca19819721b247f44d0825504de096415d86ab21bd43a634f909ca1bf090c658844d2c0e38cc33a85d9197943662269433032e42c40d681b92c86280c869d6f10ce914b639c844d093e50cc0cb885105a62684137802d1ad602fc994852d036659243bd8c0f219f19d465e50b1871a066c982449f9fe202fc22682d327be35c48e1819b033e127c017504185a65ae2795c99512fa2594c13839f0b11396e72d90409cff39fc79586b71cb521ae43590b0964334840a78fc696331d4457dcb6910b12b4e5698afb1632) (ReplayFast.packedGroup 6 0x38cc1f894c908f65ce4805414b862e37845b3414597ee2fcc5a18bfd17d62fbc61e8bc0828305cc91c403180621d9c3c84135a30e2a7418e413186fa082caf395631af9029e1378ff51fe61a047fc403186f6452422c876705c6214cbbd845527364b2c8af862b0f760fac0538085196613ac38084e5049a1e5c8aa92a9026227942618141081a57dc8b08ff104be061c0188939088500c649288bd00620fdc1cd8135110612ec60b414188b24e6cbbd89e510961d9c1f58085049a452422a8cb30c560b8c2128c4925524554429803107362bfc460893b088904c695491552e8e1eec3d982e30caa0fb40398a4b0052093c54e813d22c200c47a7839b18920504603847d03c63f8a053c4592ef618ac8af845522920b3c4f59307077232f405395f7089e0f3c52440a7a292115416789eb260e11648af82c507d635641dc82692c4632f4954884b0ece0dac680939b0f721eccbbd862b0c224b2cb9a86ef05c6214c0a581d5030e3d3c7ce80a715be00bc18e810d058e04c425f86730062282c1fe834529860e7c8b58fe2826332f4318807302da406c338803108ba16340a288cd118e24ec45d813302620e54221841d126a22449bc878c82970ee405a82f9037a3104b0a814b2b02406c33883cf1bd50b3e1f582d1059d0fae22a845900fe0dcc05c878085a311649cd87bb0f665dec315915f08aa45243b395f722c23fc418d83c7057e06cc1f6871502ee292465e42cf8ece212c167845927361ee4bbd862b22be4b2c22a914907d6588c3d482d1039e06f40a5c3710f52310438a9615151a052cac043eb8ece212c167874709da1164bbd862b0c224b2c8af97352736115437787972e8e1ea416880ab1882073c79183eb0f0e2a2c6df47878f0e1e3662d8c8d306e31aa3c3c6390ad217b44bf895d0f0e31545e48a7b18ba091460f4787960e2f449a78c6c87d72d545af8b5d160e2d62168c7bb0f660c746dc92d0859f11649cd87d30f761ee43d9977b0c5618443b392cb22be5cd422a914910961d1416982cf05aa0b4466a80df2c460dc43c687a90e2a397c6dc83ed07d6485c23d870d091a3aa42c9802f0ce204dc8fc85710b92467c0c385930c620ff46df8dc1184e316c5f98bcf18d60de43c34dc18ad24de44be89650b02530c789869f1e4936fe6118c79179631dc1228c669b7305cc2128cb087fb2d545af8b5d18762d62139c3fd04e62f726dbc81716fd306e31597948ec30b3c1b585c588e6411a1bdd70b229211643b3977b08aa4e6c965915f0c561ecc3dc87bb06f6306c30896050b8a1bc63b08c948b8b17147d28c648b8b17146538c81193a15a42e888f526161bc453f45c582ae36e422e8db70b8a47042e48cb32992170c3349217314a1e443bc8eba9b7333647934db78c6e36e461184611795306e1bd84592ef618ac8af92cb08aa5c2c8a49605141636dc60d8ce51b7e31d46458bcd184a118466c4ce599ca31926dfc6331b7e329c6409315193936fe4d6897d0c6620046dc8bef18f228546114db991064c2c64c4db798ee32546418c5b100221142e58567184e32345f98379310d11be4b7846e9b5f11246934dad8c4a201c37f820b143220dc2d3958922b2102470d4da982ae4e8a6d1d60f1509367e23492429b3b2bbc07182310aa5366626d84df21ed365621c870e9697287c5a546ab823a5b7a00dc01b0d55257e00d895e8ab7006c2ad4b2180362c82059c01b016506a600d81a89b27006c7b44a5f8036297a6c8c01b1c410c6e00d831a953f006c54f44078036101a6abc01b1aad1c1600d87049b13006c7e24d8380363c6a6bdc01b1b512bc600d8af0884b006c2124d438036350a4ddc01b13751ea600d87a88dcf006c37344b7803612da6b8c01b1c2d35b600d8dd2952f006c54b4d678036548203ac01b00e9356600d8d9894e7006c5394d4f803638ba69dc01b1c49344600d8d109a6b006c70a4d2780363842052c01b0149348600d8e0299a3006c6684d1b8036377a68cc01b1b81345e00d8db8958f006c5634d15803636da689c01b1b5d342e00d8dac98b3006c6d14c4d8036367a61ac01b1b392f9600d8d949757006c6c84b2b8036362256ec01b1b052b4e00d8d7a957f006c6b8438380360e0a55bc01b1ad90c7e00d831e955f006c6b3419d80360672554c01b17c92a8e00d8d589537006c6a74a9380364762546c01b1a752a1600d8d3494fb006c6934a6b80363482531c01b1a3526ce00d89b2949f006c68c4a338036345a511c01b1a29287e00d8d1293df006c685496180364642017c01b005d022600d80888ac3447483f450b8eb6311cb1b874688834474840426f84de110484e440b8816438434d90da88171a142b043459756404a039c0730d3a3132039d0931f2501c6a5a85f109e63162036cfef12c23faa028c2031ead013e0f78ec8809b1dec3a3404bb00e06fca3a401f8e9a371a00dc01b2ece2cac00d804b009a2adc3ac9775081651d4c0281cb037e08dc4c089ee8037006c00f8c34804318741a2401f803e00844e08a328043006c00f989900a22aa422e80212bee29aa010c77b24d62a8c3a5876f0d4a201442182cd004217cc3ae83590f221bbc0278a7d26822a6c30b8add1d7e27bc3e48a92809f60dc5464021864249ac551806d00e2287c1ba87990dde2cbc0278a4e803f2cac00dc01b003e)) (q (ReplayFast.packedGroup 6 0x23e41ea828b1b85019e033806502b633fc35486a70d4a51cc29a91950b1a16946f68b7f0966253c47e828b05c10986033806502b633fc35386a502020a24a398535232a16342d28ded16fe12cc4a788fd04c20b866e183d51bae52440b38d488513019c032815b0d521a9c352802b004605548be811901c20c846a4853702ce375c1ea83d91b860a2447f8951096237b4271852d1a11098635486a5051508d619b95be834f2bdc0d2c1a503fe07ec75241a59d7208147a641898fd22512097c7850532444c6d48357097a035c68b412ba36650548898da913b61224afe40ab803216a2020c45f09ee193c0c6832b0f561e743d287ad2cfd007e359801f025e010453085e50d66007c0978041015613e464086130eb604ac31893d7292a487cbf79863039236cc807412b96ce36cc618818d26f222444e78cc3195102ae27c875b10a231a436686730756214460782df05ba2a143ad9495097216e490f97ef005e073c0de812a8083007c0978c810c261d6c3598189008202cc05581a52df6123c2b486b31cca2ff40d385810b9633bc5148bb6834f259c4b2871f139644bc2c48cc31779069600f812f008202cc3ad84f918d202ec0a9c77d0eb6223c95d40ab90a2303c16e82df032e1df43ad8669150a4f5c6c89495071a054c90f8ddd2fdd0106359801f025e06940c48db309f202ac33493970082362495d82c32f6d02ae359801f1902184c09781a5031236cc3ad8e6501562ff46548c3119161d2c42c83790c66272c38b89651dee611489886250dfe123c8ad81a730c202fcb8f40ab8d66007c6408613025e062427c85e521ba5254bf780bf17fa02ac6d986b31cca32a45d38c310e96216416589cd120a0bca020c77d09f21d6c2ac93d724a22f1ca4a8041243e618c0e488be834b4fb40c4c77d09f21d6c42580310c5a303cbd5980730a649542c3949527ae5f246ce822b046a451417080a1094a32cc1f3412f9902184c00f812f031218b4c0381a52e562ff42f28c73194e43ac618843906f211620d2c031174d062600f8c810c2606243598e6519521d2c42c81a504c202cc6d942618b122e320d2d35b17f9062e0cb81a48313271c4bc96eb18e504be64086130ad21acc732801f0a1a179491f84ff07ee11146028ae916ea2b9466f818d031606243a58c4301662ebc21f935b04ca113c51489cd1396271c24a8491120a24744bc85ed0e4e0bcc94d9851015e0abc453889b111604bc130444587ee320430985e5247e007c22292b887ef2d9c00f862d300e00c4640861309fe061c2f28675247e06345d3851d26ea0fda28ec6b32b16467c140910920ba17441328bf889ff179433a923f19021acc00f84ff0b1e00c431691f51e9e09fc28e905c8b1f179491f9379088b22444e785e5247e2ff422285899b6602cc654935b174d13fe2f28675247e320400f8fd90c5a16240598db309fd16262f2923f0cea3f6431686b309fe10dc60e943304fe3ec428ecbfd04ca2e9a27fc5e5247e111222cc6a325723d4c4bf897d0e3e24749c9881d14a51116654932f18e5098e4238906834f1d8c37240918eca18b453640799a7e2be416c93ad0efe119c27f819b2eaa00ba00fcc8108b2007c22682d318ca18642798385260a061cb28897f0eba272200fcc3108b2069c00f87e50bca165c35a8079138e024465c8031198e5b4c21d8858812301e44e3896312a6069c2cb86b7003e098c35a803706f2116417187e50d6613cc2e08c810ad218649d48589088a160428e80f7073e137c2c788971c0e536c05680912d0d163e0188b3080f3320400f81a70b2e116403c87e50c3205b203cc03106f21f943518847197215a445087f722a21adc35a825f0d66179466396d30876372c42c8b6d139625942c080790e4e13dc20d8cad0bd2611465c8cc72da632ec3348aa50c5e43ba03cc379108e15a445085e52da610ec42c89cb1b961fdc4bc86ef224601e42c78cbb0bea225436a864a8beb32ec0c386310b922db416685f517b5192e66293950c6a32b22fad69902ae453c06b8d388be30044a7245c18c3a10ec58c459798ca1d342cb8c8088b3116463244c384ca12fe3a6859682db05b43438b128977099430c867f160626440c3895712d21aba22ccc810e9a007c5d382650b2d115632585f487ef0764a4883f6834f32040d38c64889f5e849ad41a78ad2007c3f284f30c3228b447a8681034d11162b48619092e16240b48580803f30442228c030d66399430c930b0d0e007a222c68318222c4c6014443848208ec08080e2883b3dacafb8f8287fb13e458843f7acee26aa1f8c7591a5e1e5a1f5c62b20750ee65b1846318590e562b386a5100625b21bdc7b327dd0d160138023016a2a8a168c7e325aa1602167c3cf17b909be9bc85f109e6315a134d67503b505b65898683003d047608e8c0103a905168e88282806311643b3914906f600c43bd877d028a4abcadd8799057e5dec8af86b90c56072486741458efa1de43bf877b22921164bbd84552596457c315923f0cea05b4a4896d7028232f48078177236209a40a28f1f25f2405a0a2cfb907360512134d0e91ff105b63be877b08b25dec315867527361eec3d983710ef21dfc8a4876702da176465e81c927b204d41f6416d8f721ecc3be87790efe05b42e085c70536138cc52416d902e1dfc3bd87b90f76) (q (ReplayFast.packedGroup 6 0x1a9c351803909ae223424e857b1bfa07140e78d8d01e6343207dc6a50d46209415884df0de900de1ea8dd700ca37dc02e86a50d4600dc70088250562137c37a89a312560fea076c6a70d4615f424e403787aa375c1f283df19fe1aa435180ed02d60f941ef8cff0f7205740b080fb1ba203b41ea8dd700ca37dc02e804909a237c407e810d1bd21214a008bdd1b62524401b8d49073a526a0aec0fb1ba203b41ea8dd700ca37dc02e86a70d4a16342da8ded00921344259894f129624a48ba838f2922352401a95dd1be103ee07d815502ae37c40b285b50ade37b40ae80f101ee34c439f8d0c82cb03ec07683d51bae0f941ef8cff0d521a8c6db81650fa103ee07683d51bae0f941ef8cff0d521a8c07d816b8fa22dfc0b2c599292236c46a4839d04d623bc49182aa81f70f941ef8cff0f72049407d815d02c337b42728ab281f70f9467f8df101f603c46c68d31042e25d20aec0651bee134402480ed07aa375c02e8cff0d521a8c0868de91a8e2f746d89491006e352444b839d200904360328df709a2012402e86a70d4a1a8c01c94f500d2249c4a8893d096612742e6857d07f235241c7949081db0ae41ea8dd707be01946fb8cff02c20aa415681251b62374412a8339021a03fc816827b02e21c2c076410d80ca37dc2d98dff0d0237c207fc305158e58da076c08900cf37c4084869b1b19019667f817700ca019c0768dc307aa375c67b816105620aa415687b9024a16947008db11ba213ac8a183c7291e09546a385df06d21afc7d489a681db019c67f82a3053e0a940768dd71b62380440b85a50b5e0f3462784eb076d03b615182a51bae4fec700406780ca352401a817700ba1aa435280671b86011c14588f701fe3634086815d1a6203b4a07888c82bb043407f8d8d0d521a940338dc3051623dc47c804700ca352401a86a72a7e35d40888889011e34340ae82311bfe1a246f8415daa7e36346a4803500ba58ec01581d90a4a37a46f880fb09aa2232086c6a90d4a019c6e1828b11fe2544353810c81ff1aa435280671b860a2c47f89510d4e03fc086c58d0b5616bc6ff8ded2aaa37c207fc6a90d4a019c6e1828b11f222ec02380651a9200d40bb8cff0d4e032c6ba81111112022c049808f1a623434080821701be0724b1d8dfd02ba00ac1c4857f1bd2139cb3e85df01fe394c4c9406780ca35241ea83df07ca375c67b80671b1a0434aaf80cb1aea044401a8cff0d521a9c0b287b912ea085c0098d311b62010c049948f04aa0accab4888705c60c7c4518f3d1a19059602e8cff0d4a1a8c2ec908f10322bcc26583fb1c022534493410d80ce36341ea8dd707be01946a4803500ba1a9c352858d02ae16bc6f68049021a37a426684b31296223407496f2821b16940bb8cff09ce04347008af32add043601a8177021a05944a780e91252022415582b31b6105962d78ded0092017408684d32aed019e1f08de700ca0f5467b8dd71a92019c0b78de909ce05ac2d58dff03ea4a7c47088e5129624941558db1021a05920b5c17704c205ac2ef416f82ee019c1ea8dd707c2379c0328d49006a0844130908902de206402494971bd909860f081e7274235d20b7c06700ba05bc90d84d91c0108460328d49006a01742d585af1bfe37b40fa8049099a019c90d416f89d6450c2ef80e902d720648444165af8e38020b0ccff05460ac41548dc31c0236c41ef83e52131057e34f8df082bb01749ff4149a7fe35d2086c6a70d4a16342d78ded09a612ca057c2a1054a374403a8e0080cb524408680651bae017467f86a90d4a0e3c0578dc3051623dc49083f910322b140ab85d8815f01945ee810d015e36345d08dff023207146fe8cff035a35d41f083e504aa379c5bf8ad3040207042d285771a1a35e424484851a6237b429f8de8821b01946eb817719fe0a7415182b10552370c7008db107ca524427583af011216948ac40afa92201946eb805d19fe0e3c1fa8ac5124a0784472824700cf03ec6f8406599fe1ed41e883d502ae5244a0b85d880bb1aa4352806500ba36340b2816b02be35246eb8d5f07aa52446e193f70d521a8c057405d80be019435486a500ba37dc0b4816302de35246af8dd7035a0f546ba8dc3051623e47038066815f0e3c1da826080cf07140e08dfd1a1a023c05785191be1017602e805700ca1aa435386a500ce357c0ae8d49021a370c14588f9035a0a22086c10d00ce357c0b08dd702ba352402f805d00ae33fc35486a70d460f5c1e782b71bce07140d681c11bfa35d468681f9022a023c44380111146232c46b94db2a6602bc0a4819105c637a4286861d0b1a18646b584e713be2de45bb8ac327f61282086c0671abe05846eb815d1a92017402b86a90d4e04346e182b71a7606b40e084e71aea34346f48df1022a023cb63955a821b05746a4805d00ae019435486a70d4a0a2c47c88fb116204346988211051335d408a8889011e0704686410d82ba35240868093035a35d2130c26b1b6104360f0805f00ba015c35486a72a5222246f38115042635d2033c05f00ca1aa4352806703c2083c10c82171aea379c6988093021a370c14588b52a51043603382171a62086c6ff81e107aa375c0b38d49038a07046fe8d0d0a7a37c2033c05d00ae019435486a70d4a09846988067021a048408c8d751a92024c0b388891bae) (ReplayFast.packedGroup 6 0x11162c5802e887b0e1cbad440b946a329a0d2c1a5040e08241008e9c87f308241038eae87ef3b041028f5487af438c1028eee879b17ec805938e876f0e0c86343af834634621c1cf450736428a0f7d3351e1a3a4c0f78a1686d31d6c27384eb1d590d6e3ad852e809b2134026434588164024c48900c826b1d74ba38134846744047148f9521e608cc79f43398582576a18ec75d0639003e29d800e86571e443ae98a8864f1ea4ae04315993a3254640930b18c90c16740860e85c301f43088caf017626ec3ad941b0f210b56915923d26f90b3e165843d0c7206348b2890b083622443d089cf14110afe27d8d16857760a45fc42b9abce4e840ea42b7900238e43498e42855717dc4f742a7929224749c9882114a50a962ec8a02854721e43369768854351543cc429f84162ecc67b429da47619cc3018d1e8527117401e428f8c3e5f72145c0e50efa2bba144d18705aa345c1f6426b84d6436c34190d684d71a6434390e084c315cc246425189de2124166934f0eee26a2112c7bb1d29078e0f186991d9d002e0b4800a8423205c8604161884205820afc55102bd05261c38148825f11cc097412b86fa04aa0bac453068905be1128b5282d713446cc4165a5660c520b0c42b1af5057e0818d7682bb1b1c1404149902a12da0a1c09f095d04560438d0e821f043c34b86931ff9043e800869f217904360ea931103bd03ee312829a81f333f400f8cf881ef1d6c29540f3859a11849c840ed84a22d042308b3c816302c47bf8fc303f242aa058cb871f76081c7a540af866e483a047c8091fd902361c183c28117391c614406983ae0ecc0ed40678266468494f4065980206aa02ec1f7115d00e64188d22806f0cd44da8a9d00520b3cb2140338576298a004c00902be3632004c0391bd201a46fb84e71be200dc6af804500ba1aa43538181011a35d408a80091a1a00cc07b808f1112221c45180651a620404044829d112e133caac924f1bd9019601b8d5f022a07dc0324009801207046a44009807237a40348df7039237f4273808d00122454b77932d293e18346574009806a00e46f480691bee07246fe84e71ace0a74082808d1aea06046f880371abe011402e86a50d46149c29080090116423c2f1806727e6169c40c8a7911924ca41498705291a2ec45ef8e011ba20d6cac3408b9be219ec6ff4009807237a4293810509ce02bc01b8d5f008a01743548115006a1a9c2f880931a62022c67f925327fa07840fc8dff2e9a037c0048de6815f1634847408d836637c43498dfc80d31a646f8406581e200e46f480371abe011402e86a90d4e222403288c70a6e14ec0a18ded0b1a4c72032c6a90d4e4ba201ccdf100ca352401c86a70d4613548b6849b0afe145c6fe8d0d03921a7c6c640678bb620242f140659be21a8c353803901f6126c28b85151a1a073c6fe403981f601946c68941118a24f401c80371abe02bc0768d4900ce0234079406781da352401c893d00ce37dc01b8d5f008a0174034829d0162374415682af054e375c7008db110660ed4a5f40b1806e357c022805d127a00e4034829d00ce37dc0768d4902fa01946c680af128223144a586a70d4a37c40588d310206386c6f68539096237fc29b95cb01e722ac6ba40b180ce37dc0768d4902fa24fc4538941129600e40588ded021a041c4fa8d0c81631a9c35280b081db00e449e80651b1a02bc4a088c5006e53a46af40b18a7612c2057c0371abe011402e81e303d607b46ba8d311bce031c6e880f900d20ab41508dd7079e370a033c0651b1a24f446180371abe019c6a4810f0afa57e2046c0f3036a3432033c94100ca36340338d7500ca36340dc86911bf9019e46280371abe01740f193cc80cb250401c80ed00ca37dc2be80671a91019607d893f114e24f44a08039006e357c022805d0d521a9c6f8806501d20424080810500d237446988d0d015e0ab415380b1011a370c6eb8db105c6221c6b5810f1a9101966f8818101f625044a58039006e357c0868ded0a7237fc03296f2821b24f44a380371abe011402e86a509c6386c14e806901fa37447ee82bb1b86384c6d840fb89aa37c2076c93d118600dc6af80ed28163522076c9410072019e01b8d5f008a1aa435381c1035a34346ba808f022a221a032c0371abe011435486a7042a087c6ba8d31022a024c443403780ca37dc01b8dc301f605d40768de9021a0a7415282a11c0237440338a92821b01946fb810d09b637c2086c6a90d4a00dc6e1828b0d4603ec08688ff134623f46a4803501da37a40ba804700ca37dc02e889901d235b4700881f0de9043607d80371b861aa435286a302325244a13838f1b620a7c9fc40ed81f600dc6e180ed1a920464086829f284e36c2076c0651bee135c07d83d11bce00dc6e1805d0d521a942be80ed128e24f447e88c305160a3c1508321064e37446988103051a052207dc0371b8601946fb86a90d4a375c151828b11f2250c0ae8d4901f637a426b80ec81f7375c01b8dc305461aa4352828b11f223bc0ae8d4902c236c467b80651bee23fc4d180fb1c0213a436195c3005a12920b0c6a90d460e74135415d80ca37dc6eb86a90d4a00dc6e182a3051623fc4d180fb1c0233fc0868de9292213a45ee8e73057e1b0c4059572821b1aa435280371b860a2c47c894311ee011c0328df700ba)))) (q (q (ReplayFast.packedGroup 6 0xa9c40c877b03d60b5463b851500621fbc8af8b9d258e10dc2288c5b184e1d5442483791382553c13a8bcf08ba323cbe886a51262094444994bc85ab0a9c40c97430bb20b5415397430ef61d64096838f006218acb9c83eb2e8241d4bbd930f0f7211741f8843707520bc45c78c25184230a4132931920b2307c34b914103623f8a178c03105e231b464289c10ffa159c5e88ef1018a34f2178c6a30d762e6c4e087fd0ace3bc45c442d5806218acb9c8b9920ea4c3c611845d2f7907ae40c85d114165d0c63b404d825a0a9c40c804d0ba2282c20e94610cce00c46118c6717320de4165843909ee1a3c16a404d825a211c15387db0062013420e8b9918460de4165843926fa24c449a889108aa46fc63a8c572b6618b422e930f2f790136153877b0eb200c440c838f009a32d44e096630f2d01363098569054e1dec018812d0c721f6c1c788112bee2704aa7887507e207ac316804d05e20db42c284f312c62f248958c1e809b1dec4088875138257dc2b487590bca212ca4783a90fde6004c32804d09da17b44be89650b02123c972933d07da1f442d9870685e304b431c82a70ef6184c40888752a9e0fc40f5862d08ba57dc2f287db10320bc41c9839b11e6307c98592f10da230a2178c77b0eb20d64178884b084a60bc7db8edb03ca3fd21acd19f0396597484542f186ce06fc4f98ed90d3e0e7c81c41eb8ad21d64018884710320e3cbbd930f07520bc48cf982f1356061c0db85ef182607ac4be849f10360e741c98dbb18110bc63ed909f1c6a416440d8391073a4972153c2a711060e3cb9c8c95169e007a153c03111062d9c4418ba7186210e41bc82cb1902453464a862b261e1d6464e82a704ca1d3c35d890305e2052c1ac9210832f11c422881972f1a10bc39d87c323dd14566488f610a2a57dc61345158a2a323437888110a325c4459745198dde3db228ac031173912ce21c87730c9a513c25992350e9e277443887f9193112ce3b984b289ff1fa44058caa803f007c64e426f831a1944390923d04dd13ee4058d7c89d3392c73144e58a36426c84a44d5a8f2515c74044d398c2324464f8c7d185a3b4c5b144d188a230b2267cc2d133e327a266c80b07a240d44e28d96897b200c72144b990163dda25bc43d159a244c16d802e89670b2c27b8845289e1c9491a89d50f4511563fe856b0e461152258c7fd0fb60de456d44af97c601045f644ad80622e8c16482cb17aa5e3c616449ba93a31ba093c7cf070e049c68a41ff902e1fca0d3cc91185a010463740518e7a069c0288ec283f707ec0ff8eae80c3538c19993e506d6126a02fc05f00c20fea24dcc0f27a9115e2d28db682df05bc09643a584160e943e8444ba2121a64883444188823fba1d4d457257e1e4a08dc11b07510f3645c8130877f1a8c24b84f30e9a0b2c2b488490cfe099439a898b304e21b444a437f8fc605b218dd12f0a220bca16fc0d91b050ae675a860e85571424017416fa7ce407a01bc16f006e37bc8cb837f0866112c2348a45197a0f3498841eb9e1607ac74c416f806e05bc1bf8799055655c41e042ab82fa55ba0b7c037270e37bc8cb837f08661e64388982b10a220cc576813b063605bc59c4037895a126c01b837f08ae112c42882b9086650cc399873b0e8a0b7c7588ab924d6041c17a83bf10520aac0ed42b9895a126c01b8197027606d415c84af0e221c2418d8b38895f421c24d4211a20e1a7c812403790122aa4105837f10a24e1c2d68625006e1004108449babee126a155c2ab0d4112b6afb837f0782112c943449d8372291207ac0f506c5126e22593ec892b2144668849185be00ba246c40902762bb2244cb47190618dc64544598cde2c0455344578582218a20bcd4f0f3104be0978da922260b5c16d83891b150eb63d49622825b115c5b2812d075a02445ae8e4f108102465ac841716b6172c096845716ca02445aa88810c662d9c985982916bd105e1d6812d08ae2d944408b670cce57ba1d6c12d01222d545ac8b57082e60a45af872926322d741d68b5a882f115c20b412d825a115e22c84572f062d7222bc48d16c612245b3845901222d642b4915f0ef610dc22b845116862d244e082752a9e2cfc5b0845d12b112362448b6730521162244c4590d9641da22cc09116aa2d645af84891686115c2468b5d08b22d9c31b930b28ea42ca246c48910c22d0a244cb5f00622cdc0488b5516b219fc1328e6d132212fc5ab896916ba4464315913916b511665af8031166e02445aa8b5908b2264433f977f168511660488b5516b2255c4b4936722322d5c9668b5a8123116424495f716ce22040488b64891311648fa812c88b32d642448b5b0b96159c22c877b109a2d242468a2516c61ff440889c12a9e483459f845d09221254338946314c11256313972f2e264c3c21b8b431e1e2d7a248d26d0c622d6c5b0849116ae19c48948627261e2d7a248c75b075618b46c2448d891211643ad8b4916b22d9409686212bde2a9cc14926d08ba2d7c026874b058e2ea45a18dad138216a2244c4590ef62d245ac848916ca04b496691e128c260a45ab8b5d0c622d7cb7586a30e9625fc3a18b15155a2cfa244c80f0eb65f7c6948b5d259a11745ab96eb130648d4316803107de2cdca278b4288b32d9c440888316ca28945b1444f8ace2c9c25685cb2449) (ReplayFast.packedGroup 6 0xea6132874f0fca0e8c496891f0a2250b21cfc1e10222064497a88d8865b09943a787e51202246c079d29b30a2294c1d1816724fd03be132874f0fca1a8c21c82cb06f221143b996f9065a157cb3284ef12f603cc91b891f0cb2531444a854114a60e8c077842d131600d40b388b117224e4a1c8d8070c5a0d621b6c6fd0dd6523c8e34359806251d438487bd137e0074ac484e709410b7e5a78c30854b0a9416ac6cb032d0a960c48197071e3274640801f192a5f2c60d8c8b18e64c645128c6483130e3c0cb8189025909fe1528b2e83131fa4018884b0eb23dac8e7980728ea012c316862b03a2074c33986752016202400e808f0a9649ac0c49479227e260457a847b0ae25a642224197806201341c7884b1746065c318827f0c5a18ac63e8c61192226544bf871f0cfe32643af87ef05aa329c1cf8cd9058e12b4165845d20161d1c1dc867509a2522c280948885ab013413f8c7d0c5a31840188ba30c5632440cb8631132a25fc38f867f19320b54096835922bd0b56026827f18fa18b46308031174618ac64881970c6226544bf871f0cfe32643aa838f095a19b463793dd193e203476a42a584ca1d3c3f282cb08720de449989310e3e241448e912f2536614452983a309b20ab492f427f84fe2044018804d174627049878bd519321d643bd8d292bee5dec164845d185a10dc597944f0dde24cc3c98905151109fe018804d1746329c13f8c9f054a04b49878c990eb21de4bbd843709a20b2c98d846312662cbc48286ef1c5a4a6a152c04d194e0a946168031174610e463e84ad261e32646bf87b905aa31bc60d8dfb19220efc63042d5806201345d1874f0d4612b43b982631cda3244c238c6084ff013463e804d194e09fc1528c2d06f221140cb86310fce0b5464897cb1836321c505839518dd0b563f3804d00622e8c0cb8631194e1ffc13f82a5185a36545ea8379095a1a9442285690c2623ac7a9839f18de4c3cc2942a5881a0ea213fc04d194e065c3188031174609fcb9c84511f1a324463e8c9904ca609c9648c6084ff04b461683b9130e4c6a0cbc04d04fe065c16a82df054a329c63e812d0c5a18ac0e581b318c232442698cd908ba596420542df809a0b546538c7d032e04b40188ba30da60b7c316862b18c2324466c8eed06d90b7e16a82a58722065c096804d05aa329c322827f233e31f4ac5803117460e3c64c828104ca0a9482e86130c3e3244a3d8c6085ab09fc16a81cb0b250b56987819704fe467cac5812d006201345d1838f19320a041329461054b321c505863f20b5065e026827f0492092c1d482d5193e065c5ea91130e0650520cbc04d054a32440cb8ca707520b5464f803117460b7c1c78d9508c21fdc4008ed5190e29dc2598c6e87530134b958c2c85ab01340cb8ca70ffe1a941528c9118fa184c2b487e700620b7c42384ad17460de46ca8f5311d62f549f59729073d065e02682a51922211c0188ba3293a065c6378c2d06f231f4b75897d130648d4a27845d2842327c4499461190d09fe026803104fe0a9464882df095a2e8c63e82d50c5a31843aa899512fe260c91a839f194e52740cb8c6f185a4f74a27969d193d0e7e0268c7d18c200c45d1871f0cfe32643f7875f0eaa0e3c1c98c9f1daa1b7c37443938d4a1db42c1438390263b5216ac04d04fe0a946488c7d0c2600c416f8847095a2e8c16a8e3f070631bc27b96eb112251846538773113e1d3c64c83918fde35fa1c1c04d04fe0a946488c7d05aa0e0c4259255250a4f5c85680d9292a280c3f785a31a210e0e018949d194e0a94648861305be38fc2568ba318c21d544ca8cd912fe21a42c142df8c6e18d424d8ca685ab31f43098c870c660bc2152d7cb183606643158c8718de0e0c31d82f084ff013413f862b05aa0a94a3d82de854b09fc31582a4870757ac16fcc610c3e31f216ac04d04fe04b431582df18fa0bc4a3d930f05a90bc62ec8a0b22110b7e321863f18de44e464342d5809a318413f9739185a18acb09812d00622e8c64c84a70cfe125c4c590ef202a45440fa944e84ff04b4018804d17460e3c648863905be1a5c1ac82f1185a31f416a87ef1932099425d8c610c5a431c82e827f050251e4a1980832d020e0a16ac04d025a32441ac8c7d00622e8c96782d518c10db6267840a85e3013401882f117450d66026803117461344178ceed18f90b7e026812d19220b7c3098c7c85bf013431c8031174640943168c7d18c23bb426882d58976457c64c41eb8c72191464a404d83d65c2c026403f807e513a0f5c88303d50a9e2e886132ffd07ae0f5838f192a0b5463282a703d632541c7801e854f0e3c01882a71916205c1788ba703d6325430a804d2e5630c41bc87ef0df6328c3fd82df21d631cc7a98c8085bf1fec3aa81eb192a13cc40b804d02ae10e41bc88470fb6212c33480a517b21554b04893311d6061ca27856508ba1f44585824107120b7a178c6a30d4a327476a8ca2854f0134b958c3106f207ac64a80310fb60e3c3fe82f118ca5ff435186a5054d0bc60f58c95071e0b563168274854f327465188151da909d6987801e83d701343ed881900625f2c60d81992e7218ac4418c31174e322c639884906f20b2c2e787fd25a631943aa81eb0eee1dbc5ec9183194507ae2778c8b190217642b3861f1c6a517a026c04d025a)) (q (ReplayFast.packedGroup 6 0x103442993ed08f6052c40580c517fa2ea43a58c9d0fd61c2432b883704be0fccb4640c59016213c10588b9206a5122035c0ef110a0c84408877b2e164834694971723c204b422e80c501ea1d440358ae30bee02ac5058c6f0bb238d412840ab84165c2c055406b881a214c320985700d503164088d2908ba4834318970b025a1dec8f0971701de213c4428321081a214c27e875b13f2044c08b80c53052282c63785d92fd10316429840d0c825e4416696ed126648d44ae89d119862fd46368ba90eee031449787190d3e150a08bc641025a213c3dc86030bee28cc22d8ee91f8203140fb8c6f206a3df2089c811241a5c2c427832113f204b43bd91e12e2e2b8c2fb81131b5a282c63785d9018a3bf2089c75b0b52327c3a48a0b18de321c2ec90f881eb2044694845d2e160b341908c61305203d4088c20b015501ae3a8825100d62fb207acbeb1eb63172077c8851102214c30886230c42215c07a875d18fa32043bd970b2e7657bc0778a3324da315a077c85311022214311862110ae03d463e8c81154e1174b85812d0c2240ec3bd98290d2e19f40c39875125e2b8c0778c6c81eb31f43088c81109e0c84206970b20765cecaf7812d18ae31d4633875b13f203149c685a90e9231ec22d8a2a81df215c34b867d0c42188c3a580ef01ea26f45f740f5ae1604b4308903b0ef61d7449a88dd18ae319c27e9163030e28ca00cc8111a524834b9d903b2e161f743a587bb0f9e0e1c1e48d35003220dc65f819d0c0a1bbca35826081df22041668bfd1752012e3108c80807f123c396403d832e004440287e900620b54025803d007e03bc96683eb05460a4c5ce40ef832e0b5401e803f0fd24b1c01881110c562e7462d8c771cda31aa01fc015191900f602582d5032e1fa400892c7006200f45cf8c7918ba0b2c30f8eed0eaa04b4a4e88e918da2f4431a92b912fe260c1b79235007e325a01ec04b06f221240cb87e900224b1c40280310d4603bcc5580f5059610e43a78265007a471422e876b112903d65ca8b990e522e5a077c5e50096065c3f48011258e201401892cd248a0a8c318845d007a2e5427f8b9880970b540cb87e900224b1c40280310226012c5cf8b9517321ca46558b970c62491204ac4d51cdd012e0cb87e900224b1c0259773183d012e16a80112ee630a42618c228023065c00a8197144a025416a804b002204b40cb804d01de2a6454a8c8d0c8a3dac5438c2715b2323a077c011025a012c328809505aa065c7b5980728ea184421b826f1846045c614409585aa012c0cb8031173e04cc5ce98070c5a094a02fc75f06da55847d4404b802204b4018838f174e04cc64a8c81003e3bb416f4011802203bc0258c950c565c04be58c1b18ca322c639980d1901012e07780110062012c5ce862b2e025f2c60d8b9517362e5cc068b98809703d407781e1032e0624be58809022218b462d804b0eaa2a5421c8379032e1fa4018804d071e2a1c1c88095191e632c02f404baf9603d42068011032e43ac3ac91cf0096055c93082390a2662346d58a6a831303bc0cb8189002a320a0c4c0f501de0de44248197071e200431e81110c5a18ac6728c770ace172cc43839101290446c03819680bf017c8e240ef8222179407a8379032e601c543862d03221f9412982cb03121d3c87598ab01de315c56a8c5e81df0efc0778c6684a7065c0188b95173218dc27f4191832e601c316838f0722317431b80948313065c3ac926128ea10dcc03862d0096473c08880f506f200443f4874f04ca202c7d3803d238a2b74230897917962f2431b89948223065c1c78391003d03d607a972b186103d61c7819702220e4407a4111822618dc0cb81890222308c08bc265032e609c08b4111832e062413281110839062601881908023065c0188011031206467b58b8e8313065c318818905aa004407a82652e5604cc61398070c5a308cc138c1e826700540cb4117944a307a089c1971ed6005461341118fd2609c9638f6b183d03d6b958c288023065c51282d50c62065c0188011173e2e54c03862b173213fc5ce401186f20a9416a86310022317404ac197300e2a1c3158c9718f2323435287ff181225f44ca401188720b2c1bc8189054a0784318804d0fca099400886d30ffe147c6ca805f1202246c52983a302ce0cb202fc7ff1b2a1db4132874f0fca1a8c21c82cb06f221144c49151112a228436d841b08fe045c2f580950322235446c89251116245c129828501ea240c4a4891d2726294c1d186f302ce017c8d240f585e603d494d401183120a940cb8011150e317a008c2650fca1a8c21c82cb06f2211402680110eea0c6c4378111123e23ac52983a30226059c196890312924e4c9bb82b1026650bc1fd432d84ca1d3c94d985124fd0446132874f0e3e2414088939281e709943a787e5126624c4482891d01e50c6e132874f08720b2c597944f12661c7c4828111a25e4a6cc288493055e0d8c48c86f680231d3c351843905962114008944f12661c7c482831b131900463a786a308720b2c1bc884503c20134230832d22a2225420d84f509e613c41d481110322235449280110b22263c156839e80230de421c82cb22a2106c0f08111032223544928265009a00441d082b1073f059c1fd401183c204440c888d511f6235c01a82af1c3a0e7c12980550021) (q (ReplayFast.packedGroup 6 0x7a60088cc883b300443fa4175870e5cfcbab8ad30bfe344a0b8c38d005d04c60ec817f1f2d04a626e84df17050476110916880c300440f080eb00c2075443d8d7327da2b140ea8171270e0472030c01103fa0784a7180612cb203fc0758d7302525d1c9444097a9c60a549f295d9012e36440ac4129abb2025ca7183ff026205546db856f150a1cfc1a7406183fa07846b9806081ff03fc09481f504023e8a094cffb03d23eea08fc1550ada183cb0d82b881ff03fc855411da34e075207fcfc303ce400a05cc011017201ac9f640b988a62b8c07f86b1102201ac43c96a10ef62134136820b07fe35f48c983b5023a0c0c05c8311023e54142cf411d8eba082c08e81df03aa17dc671411d84ee48e4126810119824acc90b8557025219c42fb81dc81ff114c1ff80ff247217ca07fc84d04162b8c3bd96a108ea114c408826d07fe047c08e875d01fe05d455185731f3a1214134828503a9047e008877b109a1d7404d8b05017e122c53e82930c5e00bc08f8f9680d7100413a806a8527122c2ba82aa84eb09d41dd8fda850b0044350862f0e822dfa13ac40108a62f720edc3872d49046e0ed81df0252046a139c4f726b627344e398831e2d09be34982538d32430a0d3d25500f25d1c00889c127da004412989c124aa1d6c8148749034e332c337826f270e116c94490c50d1e3a5a137c77f0eb609bc416879084df1dfc3ad826f0ca61d6cbd5880b106e26ec0bb852b057e295a137c75b2421098e0088b2884a700444e093ed0efe40a492a875b0f2214ac294879724ce0b0c4dd92a301763624590422b80223b3465441bb845653020c5c011191101e60c58078834f1dfc3ad8c3509fa2c7c130819c82db0a545be41538022191431f8cee8227044c0a98e6905ce39720a9c2ef05d640ba089d03d20e60ba473b40ab80224fb2048cb4d2c7500f63ad877d007901360dd8cd30c66333201ed2bb0d7a054a018c9c1015500460088031007a013202fc9f12dd50136bbf8b8a8023004401e977f17dd00460088a2500bd004602f95af04e6017c008862d2b5e0134441811304ea4c3c8fa8bf117ea1f2496689c10e9e04b42578bc08023017cad7801080bf017c3ac97750023004401e8bf280bf069c02f825302da3364433972b2dea0244441840a82db3dac02fc2532efe069c0b6880b103215a4be0897f0eaa00c401e8be304c60b2c5fa839300be2fda0b6c03d02d9069ebbf81a704a609bc408977f0d9630ec01e8bf484df044c1378c87009a5dfc5f8426f84a609bc142804d0eaa1854279856913825184bbf86310bda25fc2aa8bc084df094c1378285aefe09ce01e8bf884df15a430a84f314fe17b44be8965006201343ec82a72efe2fdc1c194c284c72fe42b497c112fa25944bf899b12aa18dc43386150fc6125c25f969f05ca26145438a5c84a700f4bbf8bea80db01b422086850ac1044ebbf8253144a004401e8bf30c66163401e8bef17f218b40088bf30c260bc4089862d00222704b8596710ce1094e008803d2efe2fcc3198bef0ace172c0188b8b0b1a2fac59d930b12fa2fd44b2896f0ebe1fbc42e885f2a3a10dc22881cb17c60b2c1ac8bf90bb21ff43ec859d110604fc6fc81a703c2302c8fb8b6b0ef60fc2128c7550aa906ee31d863519d1045e23789d6802b18ec401844e802300540dd803d022e18ac00887592e860fbc9878bf117da2fac5f7931917e906ee27e86270eca4b2c82181bb204108e67a38c8a834f00f45fe419782ee13ea0c8c65b27a106262fb829e82db220c5fc41338a061e2c68541178c56601c1f58011802221845fc811391062ff207ad3c7092210d2077c82d1819031631d89b680d7114c67b403f910a0b34206806b007e2134408877b2e164834694812d0c62117407a8c910c2e063406280ef059e10dc42a820b17460ffc0d3875d04e64a546718089049a1e442758c4881eb00fc4088d2908ba4834318970b025a01ac166832110a660a405580ef17e638ac64687e106f21d2c20a923081df103442980c508761da2062c617256d00fe0358881059a0c842068853007e4fb4096847b029632540f58617256e10dc6ad90870dfe398201fc06b018a12244408c8b192a185c42993ed081a32043ef85cb01de36cc00f8e310e1200fa077cc9510a64fb41909087270e3f6c3849159086e114c92c831502a6157463940c580d60b34206885327da220464a832119021f7c06280ef210e00fc6d9801f1c6249ac3be90ea81df1f7c30b885327da220419087090dfe496467d8ca30e9605b43b8826318ca59c463940c5992a18bc65b803f0e12007c1be8401114a2a7493d403f9902202c84397b7003e31cc94e87bd0b9200fa035c85300d603149f6819901de2c248e686ff1d3503be035888119160c8442993ed018a03d45fe83790fc21034320880b01de0b344218c810b96159c08b87b902264a7450c925919f63bdc9a98cc2822f322c64085cb308e5e046328c7315c21ddc8ab8395193a57a46514113a2b256246458c810ace214c9f680f517fa0de43f0840d0c82202c42187b90226353c2ed8e1b106e554c27395972cc61ef477b934124b21ec463241138f9e1ee4405840524c620dc22e86ff1dee457207ac80b041622e41be8401210e4e1c7d387110dfe4564044813b07864a2c71b40c580d603bc44082cd0642) (ReplayFast.packedGroup 6 0x432485786b706b10356160840105020ee415290450392396a01dc0b710621e640848ab709ce5d7c2f380c910565c2c00785c924ce49843bf95d1248601d406a80f10c22072c0e4803b04be54ac3e88565027a04748538f19088104f692c806f11023202078c0b70f320664b858075001e490c0848ab709ce06041608e1b1d3601743f8860b0f9e086c10f80f1038e0e7c03d811d110249645a28c8a823b0fc416a40f18bca077418183c508820e7c85e90b71f823df477480f102790356665866f050a3a240e381af016a083c22140c9816e1e643ad8109156e499c27380c8816f20cc9fd800f2b6602aa007c181001e02acab780878ef61e643c8923927b648ba007c2b707a60474c578087016e003c7bf86871ef10326990964a816f0f4cc57811d016e29aa007c0d500ba021c0c083d3049a04744198819056e2c3c3cc8e9b156e3a0c26584e3079e032477590bf219642e400790628193332ca9e81c90d0e3b9473c90b501923cba06ac18107a611dc126408787a6072c0e3801d0302093408e883310562c3c1f7808709ce09c46908e9b241a54f406a43ef94d60f4e41983d2856f0adc1f7840101550fbe1f7811d030251a412643ef84960adc200919e856f4a9c15b83d382121e6215bc181049a62bc08e92a7086e11741e983cf23fe11dc23980ab103229ac05b84e30dd61114220843711020fcc21683b507de09b416a8aab054e26c4208849c841f111c10d81730496353c74d8e830432083c55c843126c6078440c8157210e12ec1dc84450eba22049c6818b04da0b3455582a70b960ada25dd3631a9e3a6c7418ccb217e3bac25d81c9050a39f4286875b196e14bc9f491dd313d12ee3498e9689670b5443f8c30895f04240808f88893b211431e8893177d06b60d6849c895b274c7f28b20891b479461c8eb688ff456423f43d787ae3e12108ca2f042111462b38c76872b082c5d983cf1b4506d63ad848d10a2347c20092e715ce06d4a198be5157e0e549b7852a836b214468f819f037206d44dd845104e25b121ffc37324c90f3642783ff079911b63109346857711b43ea82ba894f068c142442d885a2fca250c3d11da1127e0578103066e0ad453b94fe8937606c070449385d211f2248c02501460bec13c43f78382071c67b41fb8af207ec1fb448b804e4a92242c465275a0bc223fd58906e9101e042807d0bae101a177c6370c7a0bba23cc4650ea6215c3d3416b82e63472094d01d025205ac88244719bde47ac55c4037889200da236c7e10fba2f9a217c8b915c619da0d0c1a10ada2b4c3038127052a0b5c39c987e863b1f44a4c931f0d9d0b3eb0684491a0600da15ec7eb0e1220ea0aac02b0046055472b4213abde332a102cf951a0a3e2a02ed15900b9063e1c2842e828f1dec1d6405d8bb20174553908f035a5bcc02e8147040a063c1208f192921081627184eb1cf5063e0c7908f09d60714b79866f1d023a6cac94147831e07145e981c1035a5bcc10f908f09c613ac2948075028e35740e1cccb1d11063e8478bd303861ef42f382bd270a045206acccb1d1201d6188888118c901760e18bd32de6088410e81c50382063c03a820501aa1764ac48d2100d6084c10e8221315e0dd4190805d1d3654f209ec53b186d0176294838319963f647488f9b1e023a2402e40d5ab125bcc0c782050442087406a8179038207140448d2106ea09c4236813d077200a456983831d2d035603a817903822f4c1b88ab9063a02ac3de80d4840b063c03a96f3044211e43bd95ef25da61741ba418f82f204fa0b1c617059d051e30485d91e62423a09fc4170bc1013e102804e812713ac0c180888117022c52287110e2634ea045c08b027e202440c858d03c220f441a8a4b1e0a4484522821f042a08843cc81631366132c6958147118e233c46989770ba61a647148fd11df6070c049818f217911be41786aa8117055c045845b8f9202aa045cf991032022c34e8f64811720247cc808b1e164a74237949508b6135c7c5446f901216340f08a4b0b7e170c7c78835042a087c7ba8f551d5e3e5445b8f8a811720240bc81ad0496070c7aa88231efa08847c2840f253a2bc46a787bb1496448441e842f057a022a22dc8090b1a3e6494e94951f1615f43418f9b042a28847aa4455889234621d2c8651ece3f0a034c19900d1046e42796dd02360ecc1d2860303ad11462948b2b1ee102a616d80a885c3125c37c401180220b8207cc01101f10436008810c888b00446d944418022190221cc011264910b60088768883b0044599441580222e12205c01115750fee008899c87e700447fb43f1802249f21f7c0111c810fae008889c877f00449fa43b980224a221dac01108290ea60088f148747004466e43a180223aaa1cfc01125f50a1e0088286872b00443504393802234921c8c01118390e360088a7287070044657436f80222e021b6c01118950d8e0088a0e86b3004464d434f80222ac2196c01116610c6e0088cfc862b00445d243118022318a179c01115690bc60088bd685df004467542e7802233d2172c01119490b7e0088ca085ab004461742cd802231c215fc01118a50ae60088ca88557004467c42a78022324a152c01108b50a8e0088c14852700445fd4285802218ba13bc011177109d60088cf084db004463f42698022339a100c01119c1))))) (q (q (q (ReplayFast.packedGroup 6 0xa948314029808e0c8402c97e505c60bac174906320560a941c783b107764184ba88f288047011c0298e7102063eca002c0050046011c34f906a8047011c00280c71fd1002e4f18461221e284a002c05307c2014c00280dd004652740054023953a0544014400b8046001406e809100162f747848165000a014c10b900d01b6436a048c3d500a5002e02983d5000a037402982170046002c04880cf2122413c80690db01b642ac1cc842c81b7074442d40cf80a604640ab8029019e09c406d846114de15ac53840db947a15ac51c40cf86da011c024832d162e29945868a75148e2c943f083790ad61dc440189968123001406e802302ca0c0a009cfcd212e3cec009905280530a5c5118646800b008c048800b00a600141ea83e52a3e00a4af380cf1e12083414c80db01fe0b8c0a58fc92122413c23e8f36841b014caf3821b04aa2c5c532820d14e909560228047009209546158a6f14e21db42b5853284ab118c7e48937031a296210dc36d008e01244f4836313f6280450989e7140e0de43f0856b10021db44cb40ff8046014c01495e707aa033c7848091054a0ee407f812c841b063478840cf8016008c067810394d22a640c6812c81b704048be9472819f014c01483e52a3e0f7c011809100923f247e68d810a9e0d7c06783370295033e3ca95c11d8900a602980290a9e0f541f28155093e29dc0678d9101b61fb43cc40ed80aa015c83c909121c23a1482790e505d220941b240cf80a600a42d783d507ca547c1ef8023012250d412a843d02de0d1404bc0530b6a16bc92880a70b7636dc4f280ed072e3d7c1ce869b20b500a602983d507ca05540a78097093e02440248fcd21aa41f47458029286a095480c905303ce0ba418c89e08053012402983d507ca055486a80911f9a127ca8f8023144600a454280db029500a6024805307aa425c7118a771b6e524479d801320a62a743c59006804702449d68053075e0f842238053075e08bca71820d084221440488047009241a4733854f0a922f1c011807f00fa040c067905f07a2011c7d9804920d2107c029800520c2086c01481191e520974249902a84bb214417d8dd904f1086e428919502b236442da85bb04ba2bac3628ff10501008e023906b1fd2014c117804920d2037c011853504350ebe206809100a6011c1e683af20ca3ecc11a8fe8879b040410b80df004e008c1c280f4875f02449e3820d075e0f3478383d3203e3fbc2a4854f15921e548ad8757143a4f5453d84a32316396428b8fe087a7024410693c7075e0f34783854f086e10340058053225a4d64a4783d515320bcc52683d3046a3c4450681d1039a34b453d43d3a09e551455043cd90a2040c6a5971e875f0244206805300923f3486a83af046a40621d7c101042e1c34146c385086908d602a805703ce466490e8246841b024406385dd10a2014c023804913da01849d694e303aa32c4a9d8d9707c216d483440c7888e014a048c00b00a6030c0c38223012211740228a9913da0bcc10688db23b65b04545409180a6088c00581210f3e39c4048854f0a6a031c0df8a02818f027c0908223291636449d0807d25fa0a32048c053001604847388047009241a41ea80911446522c12a9053036e012484b8f3b1bb20e7452640918092014c111804720d208d483e85530f161e0caec8a9d0f963a2c82982e91439002e0638d710122002c89b80530446031caab8148865716bc15bc21b20d5052653489ed08c62af2048c00b00a65d94063804921aa16bc1a2400b818e140c0298045008e012400583d507ca0f7cb0e8d710122088c06e80d301b24f840a6919d13de15940a48255114a52441818271161a2c9452387710a6509c60228047009209c45208a390eda14ca138c045008e01242308775185614cc537416594d228c42308abc8123031c6b8805300160f94b0e884f2bce0594af58a9f30721ee42ba80911afa1cfc042932d04e20ada076c0ed14c90c0e00180591e6e424449b9430856f052c7078a8a84e3140c14a858b13dd059602983e507aa213c9d08235010601f4aea828d052a06745698573037e06f45bf81652022284450e426580aa015c02d8e591fde3d7c4788fe68017011c024906920d6031c281805300b20994af386b11e52183c30397612a7e06f4ab0906d1cce002c8334265818e011c024906920d6140c0298223042e034c06c814d153e3fa44f781490d36608483640c784ca031c1d7426580a608bc02383e1018e0f342209062818f011c029822f018e0f8483583e30a06213cb9f87b912ea02447f4821b8d3641b2063c503226e014c1e880c7008e0f740ff83e113ca4184794905f0006011ca098cd720c5007e00f8c94842335bcbe4420f9e663dfc7518d64838f11c40818dee82bf0a4c18a826506b104f60968199054d03c60af887681ab1b5c10840c996f602dc2818d40816f333c5b7400f816e060400792390f3100ee62c9464801f02dc007803b0baa26cc3cc403b88b6003eb8580ab01920e7c064970b00ea02dc3cc8109156e00ec395832b2e0e1d7441884e72ebe5c2c00788810456496466189cb12ca322c88c8c80801f5c2c15c800f016e1e640848ab700761cac19597070eba20c4273975f1572179c064882b01aa100412f83b9054a03c40e48285214e0d6473f886b0bee53541e587d081e3) (ReplayFast.packedGroup 6 0x29e3db82be81470c7493b409f8f8e142a04bc0851641024643b835080db1d6c1d54067902e452a02dd3e50919016640083790e39015e7b2868f1ec5015602b80551dd607c485540579ff63b1c104900280ab07d4bb8404b84a642f2022c04527c501264e186290219011ea4a91890a5d011676f839b03dd01060be8e1a805f06f4b7d82848053087c9df401380820bc2005c00b00262a9c15c401380162a9c0258013154e0fcc005812d02960e149cf8ba70592179c0118bfd26b62734014802f00ea011433a81a3152e4cea022c77d1bf63bca017c95d120a0b249a78c730efa49ac64e8325253500a65538385273e2e9c2f3802317fa04b46b88c9503d609cc6398a1b1c623202009c00b154e179cba38ba70efe0c84096881924d632740098c310596008c5fe837901e6106c9be8187192a313464084e100e9008e105800680271dfc9358aa7275a4ebc0d1801e8017220444182e5025a118c440846510ce0b541f984850efe5d1c1c2926b06b24ebc0d1819f03360a9c005829526025a62005c02f15f209b458d8310800f202ca24938708ae40d2002c6991165000e7bf90ab03da400a000c053000a008c0148001019e4efc99b83e107be10d4003800300c227b2003c7371c1a35cc00589e88007008c0298029000a00041f080e7004a039403f829b28424efc067816f07be4cdc21a89a5008a001c2e480490d360d1480c85b50dc6025c8d984908003011400385c90046001401480af27ca014c1908349068e0f9414a800102aa000cba68a85005e16f4243801300aa214497e8aeb036e401c13280a70b9201b434d83971d1a011c82b405580520154b3981488027000400380530046000c1a38029000a5d349d6811f02de040c34d8fae80070114011834700a60f94000815507be001401480af004e027c07a811f000657343cc40038092040c7e6400180460a64148805307ca0d1c1908045000a00a405793e50006000402c80492bce015c013809f099241f479d8e8b212e389ca18801305c60e3c80840578052008c14c8007000a0124070974d0102131c87a869b203101560118299068e00a4002804921aa015426384c9010258ca02ac023000a01241a390d51c1a014c1a48045000e172401480af27ca16d46db8055004e028cae6900701d901560028029000e1724ba68344808b024401140078052008c0028053008a0f841ef83d507ca015ca4880070b5e0c3c56889a4800f00a402980491c463cec84b800716a21f42003c049000a00a49f28e8b0046001c001800100aa016c02c9431073a414ca4783c705c61acc36490f5015a439c28b88ac80af014c02294910046014c1ea90a1000a00a49f28e8f015e420c1f080450006000402a805901863d0ca18839d20b6523c1718911015a0c8470380cf277e3bfc4718fd71b4a4a7a023c05500ae016c1749032808b082c0148023000a014c02483e107be0f541f28047008a269414c8f1d061e38ec5bf40478416388c87d8acd08ae58ea022c5af1c7616ea014c04501a2008c19b832100a6085c02a805700920f540a68291005240647f78ff92402341c8118047204d00a60298023008a0cdc148814d01a2019c0638053045e008c022833707aa0a540a880d706920d0c190822303c201247118fcd21aa41f401485231696346c8c582350026073467640c780a6008c022833707aa0c840f0805500ae016402480c71d16425c83e824711ce239417182e9124a414c99383f4818f014c02280d100460534148833700cf341c3cc4047904a49fa022c053045e0784011800500aa0164024804707aa055c02290d521225404370908910424392022c053008e0014111804500923f34518823508c251a455e404780a6085c0028049203208bc8068045845e011402480c314622a0c0ab9501152250840b28abd1baa20042a28a98804700140298023008e085c9df4047808e3fa40338053000a008c06389a4819f088c97b40c7808e3fa40298049065641a2033c05300aa015c0f0824711c6381c0ab8047000a008ca658e67009241a4000931d20ce556c8354023808e0124834800500ce4c748338053004608bc83282171fd2088c7d981e11b9a031c06d96e900aa015c02d805905e62a0c5488a4d046a091c55e8801019d036e023804920d24c7483390651f6607846e6805500ae016c02c87c30fee58941798a83152229a45268247019f104c20787e111c223944688dbd2fee168424c40c780ce011c0298023045e085c7f482231f660014b5b80c704160e3c023804920d24c74833906503c2373c02980552aca29a4794840f20c604ac1ec941707760c3ca0e906120561b3c8368b1d20e1031e011805304465adc1c78047045e419410b8fe91f66078402a956514d23ca4207906306fa0ecc1f4406780a6055c011402980ae01649ea82e311cd008e0638029008e3fa40119065000a4f94733800300aa015c0678fb303ce08d41b18247081e2384471906311a2381c6de87af0c3a1654837806703a23ca2067c023008e00149f28e670642014c000805925be39c4970807d20be4e8448881a105d606fc8314029808e3fa40119065009241a4029840d046a3ecc0908535056d008e23380470676417c00293e51cce0c8402490691b9e014c000802300523ecc96f83d1010201f483092492742389c6db82e305d6)) (q (ReplayFast.packedGroup 6 0x10ec0684029ae8e0ee200cc087025200a40d880570bf6180c00c8ae30882012a043c019025200a42fd8a4480af068c014d5f70ef6553c09486610cba021c00c805701fe20f437f941d10e620e410584410e222eecc1488190162024c04d8029010e04a4332812d0032051c306813119e61a4c34781411f9e3e4c0fb8ef8828f04b40e581c5039204d40b981470622378c0af8e5a826b3ef434c8fbf1ef607dc7734131825a04c4306409b810e04a443980190cba015c07f8839041620f404986610dfe50745dd88190cca04b41cf8029013617e4098ccf3028248e454081790d3208ca04dc1290cc203fcc14808710e6006441c820b107a1104049839f0cba1bfc3898711016218340e581c9013604d40b5814681371bbc22e9343163227344cd926f007e27045c48bd1165e2f02014c9c10051024e22081290cca00643bd884d0126026a07fc0ff022327040e840ff862204a4330865d03d209b40c582cd2632518c1ac40b1825221cc4e0808700320d5409485f70f721984332865d109a29140968a0b12ea00a41cf8a8080af04a432e80870cca00643bd884d0eb61f5c27e80ff0c5230d499d8a330f721f041aa805712ea5eac25a4087abee270400c8087270e21343bd81290cca2044aa783c90222110409486610cca00643bd884d0162026a088d3d92c461e64152846f105217dc09840b18052024e0588092810f1decaa783cf1382204409486610cca0064043805701ca04446b0408782521984332877b02fe4f648b4958b010e02046b0903f0f7e1bb207fc6610cca1dec426875b189a372204dc0190ef6213402b9387206e11045229049012707bc954407380e6299c62481f703c5015e0948665025a006404981a1130221cc02b85f70bf207b44c0877b109a11d457183db08821f4424681d9054a0c2417f82fb0eae3ffc12d976f0fd9024e426809b0ae607c407f80931b2d07c604d85070ae604a4332812d0ef621340f68ae3088212340f7c2a50612588a04dc1290cca04b400c877b109a06844c0887303da026c02b85f715c5026e220848d054a1d7404d8d1707da32d46598de512c207bc2fc8eca83df28cc3a385f72b02297a04dc509013656620f6c46b130107460e8888517a907a6136818b059a0b7c17283110ff6039a0e8c03f03d503fe09486650cba04b400c80fe834304a4332812d0cba0064426809301fe365c088c5f7148903fe5058bfe812707643ab820b0252199432e95e700321dec4268a450f2e17e43148c33273a075418482a4809f013c0d040198126484c04987d70ef647842ec8805154e57bc426882d003210842138a9b0fa100663bd91e10bb2604c8ac96f3012621346a7817d13821bfc37787d7058e044422086290742061cc3a8af306ee006407f89491332074416a884905260b7c449818a83a3393cc14877b23c2074493740ff954e1174c1489311396106416a8621198630a200cd81302221104553845d003224c420c8c228033393c3bd91e11292266400c820104d2366c0f44019b05200640e88c4481271dec8f085d9154e456407689c10125016e0968441054a016c0ea40ed8dfe44c49c687990eba5f8a049c77b23c245642ec8e4f30260394c1496ef025a5bcc4028aa72bde213418780af0126554c09f96230f324dfc0bb817d105a03b457980ff022211041c382a5033a123207fca51083e39541b38ea7091a0e6c57594c281db61d42fb8eca81271dec8f085d930264564b7988052bde562442683750eba1e440768d4f012620b40be81ed1592142430080ff15e507b61448d530e8e17e4183405793561a5c4d5868f00ae3b3c0fb8faa83d7296c16a41e783160b7c1668b270621074600c803f17a107360e682a51b0d0736184830b03bd06961528d3281e3075c18396668097012c137868f217502c639880f119e5014609680eb016201420acd1dd0aa64f5ca9640b1a64602c4096826b040e07e47e986991fad02c608080b102f20932058c87b020204b40ac81a5039637d405881cd1f0e1a1c7c041cd825a0c5c207877f2e8e12cc935910d0771069609681a504862b3a0d2c87b02025bcc8b480ab251e0d5406541599eae1a1c7a8412990224832092c12d13fa03ac23d80ab068e2fa2065c63116f65e9405b402b87a221ec05583d110f605cc7b9800f02b204941c480cb0802179c414817302b20e2401595e702820934223808101d2572473580b70982000409481a5273e052c83c8fc921ca3cdc74290e119820abc0b483ea834b58fc21a814b02930a941dc90aa809f05240278ea503e63d72028c1a500a106de0968b7b0ce606860b28bc4833f3624a91417581560b4c22695b682e30a8c13a939304ed05be5d388810629059651b890e82ab44e41c14151850a0e0c7d640eb81d608ec096414d87ae0fe478082031f35052602781f504123a7a095c6390555049e0d18ff08243068c42786291d42293c607411f87022a1206dc1a31756036a03cc75b07fa01e208cc7d50fc22fe2081c7e1057503fe1c5817081eb281415140ef9ede3ed40fb8ed6815b063405640ed904e03ba073c63b089d036e9d6855a812f175c04b40d78efa3aca036c4f900d90346220842c809f081c02740cf8f9e05d2063c1a308a9030e09386e681270b1404940af8a0e0982000c0011aa902b68b284190e365a22010c7510041) (q (ReplayFast.packedGroup 6 0xd601a85d880b71f446008576806b4fec0c180690f320b0474d8ab9001e20ac41885e72ace1ef48ac937f1c3602e40648285015e016c01a96630802045404a82a52d3206740ea4035a7f6060c0348ab91d36179c47687992ace4dfc064828500ea0b048ac8e1b0c4a02e403882630f7a20c430885c90802110401a8bb30aca02d41ac87e3092e16044b3895d03cd00d69fd80690f322ae48ac80b91d36559c9bf80c9050a100422085e729521ef40388263058201d4418882b0c22003c2e48087014603f405a8567006903f608e83591fbe1a7c8254087a7f6060c03487991572456405c8e9b2ace4dfc0648285088252a43de80710582386c057805b00ea184400785c90aca17f42fb8087060202d408e83591dc61a2c7ef40b584c61d4492c87df2dc22bea02dc799157202e40c182c11c3601c42f3883110563a6c00781bd039e074c087805b0eba52a405a94cb1a2e1f442fb823d032e336c028405baba602e42f3883127aa598cae8805b0f9e0f2c5d9835680b7179c418800f078a03f40cb805a81931d6c1ad9267017e5742034c18303c617649fd8e9b020607a403a8ab91056179cab38071020e4dfc04084e3017201a408d860b01923a2208dc06903d2003c08d850f022a1cac0e64069801e01a40cc811503ad041eab385e727f63a6c0818ab90306176c03881e900ea0204271810711da4374b3141078cde070a081d3fb1572041c2ec80b90205043e74d8ab911da4f5473d40b9808a068c05c4103801e03542ec93fb020e0b0403885e7030602241b48e9b080204540e683930efa043c220866e81cf039c0c540fd8efe5d1c23993d51b8902e619c828c810f4dfc2f3800f03aa100408a407180422a9a01acc25031600fc5e640218032213422e846b08ee11d409680352bde00c43188671010e01d41c180212bde18c4018982900320b546138be3184a30a4081879b1e56308a010c07500a606340388983246a0084032c29315820bc2010c4f300960082029c2a7007e2f3a01ac477025a11d4235801900a600d40f5814d110a062c14984b105e100d600c846b08ee11d4029803510221dec426820b16fe02e41da848b03d601940a685d9025a18e40c680fd1faa3f5c9d582850ce2413460740b996fe082c3ae84530172338c1da8ac32756053407e888505a9053644282a681fb17640968639031a3f5c7ea867100da0a1201ac03500a70b945ea803f185900d62e78885031500aeac5812d01661164af78b7b008600d48b48105020200ac02981cb036650cc20095ef04f228440b74053a10a3a4478081fb029a06c48638323079e41ba021c10901e900d622c95ef025a2064029824d01d2040401a95e7038a06b40fd403596f605648848f45214642148838f01006a05a415684db00864692029c4592bde2dec40c815b02e605e4029815922123d148519085220e00d407e84db250505660e581b30392001600288a881eb011406595ef16f6093404291692b1602ccaf18eb1107a1f143c780f502a3072cc5d40f58efe49ac42880f500ea2a3c2548e8881eb2be4ab681a68197032c81b8672819732f4022c0cb00890396125800f03dd035e50282a6813f0d6464e8c8d190a2da43244045808a1df4059885124d60684af78a1b01ae01d45bd809f01ca0a1474440e58efa4f54be18f88813f1df4251862502b10116065812d008a2a9c33c91591dea06dca918177093607f2022c0cb2b124564022819f02ee576c0f1404581963bd401b915908b202cc42880910336108cb218045050a34ca022c0cb025a116477a915910a2024496f842327c600dc0cd9643085610a410995ef0166027c23f955326fe0fcc022829317fa2e2c07a847917d9027e3ad88510efe027c5798790812304b40a889fd0eb603941a58347012106de07592df036d085e744807483df353c11241d98efa49aa065c0b32e0e11a4b13838508fe45649318d4f2c7d02ce169844d07fe05d4858875d10a207bc6cf838525fa40dc05993050516085c1c184a70436032cb7982231b121c4c1b88e8103b1088e096850f2c763b42065c75d07fe0d5411180cb0a1e06b41db8a5517dd086e3ae817505a611341ff8d9f070a4c1442892fd051607bc05990372c0629ac20292610435088e41e8d4f0e22053c04b84ad251e151c476421b825a0e0c253824d0cea128210bc8510eba05d4405838503de02cc6cf844d041a5bbc5d68bbb054245849ec8a44841b37cc3de4209866a4f64a0f81411a39081e3f5981c828b15a431b86130289080e2e4808a825f04bc00b811c8403270417841f98c2e07e4c14865718622ff45d3948f0fc20de43a982cb02c64d6c898835d025a2734651845d27ba0d3463941f98bca270400f41f7831626b415341f18316172c136401385aa0b3400982a680eb0c4403a8c1f03e200fc5e441f183e227046324075abee01d20fac77d2a8d07ce0cc8b0883e3219c03a41ef859e05d20f6c7970f321d5ca2b41e98eb614c20f1d5530bb50766579879883435544235867282d708b4113414788020df403583812d22354493d4131965a11ea095c80b070a4eb4a7f83ec82533a6c18240ff88ae548a068c01d290d02c63ad94850f31026e3a287332e121c32049c12d06de04aa043d2bb181e01b427c803d196e0be48ee835a807b1d6c9c6803c80af3b740068e748097) (ReplayFast.packedGroup 6 0x3274147826280f3004c03d81e101562214440807900261dfc21f82e3071e0c8461881f906f20b2c64a8ea1030e4cfc93580f3193901eeba3807080ef01dc76881bf13f901de0d881cb03f501c60098881174d01a669d8adc80cb004c06d847b282d006e0cc86630035015600980aa80a706fc2fd81b300a9013640587090fd626fc51d804b806a20da018c75d0efa4a549308d4f064d00860ab820b0802421c0478709028e2ce200cd1dd30c5004e3bd80130b1a0082009c03104da013400980310032014c09680b305e60a9c1a782d505ca60a402589c106b20b3412282f080a700c4032404d8062014c02680658ef619ac0c5405380620064153404d825a004c40c81750062213431c818b05aa0634c258983246a014c16686672aae1b04b39845d009a0192029c013103205d401882d5025a080431c818d3096260c46f91630d3e01da009c77b2e1a00c43bd8315273a04b40188019054e18e4136877b05aa0634c258983246a004c010c0212a9d004e00c89c1259a0b3416a82cb054e063400982f108be447c1768908809b21342298395023e2b8a018d5f700620444025d5ef0cce01c2018c04d00620134c14807b00e21f240968aa708ba57bc318801908da2704029804b184630845f18c2917861a8c3a58b1304e65dacc1a874300ea2e3c16384ab086e0ffc04b8d4f2425012e02580ac80a70064029806880f740dc026406f806e340c5f2404dabee01344428c6e80d30064613405b87720a94846404d809a1f2400c804d28c2406c23a81d0809b07acb858019110a0134338812d190e0064236805b02322fe421d8379241a21ec3fb845d015a11448ae405b825a321c2ec801908da1dec426820b1922282c0b1818d097a44245d18fd7193e0a143ae880d1ad1015e9f1937b074900ce220900e801b17642f3800d1435009e23d82a502da09ec784400d8bb24aec038867303b201a2001c0350efa000c00685030cc65c04bc081992f721f0400d85db211e05f40bb823b2faa0364114895f1e820a940ed8f08801b17643be800d2a8e1764006877d004e1d741b0908f05c6000c0208383050a01d402281e100e200d4b778033064203749c1845d00ae125c84a907b06a6405202bc057063500ce038811d103201ac07c8033092e015e66c82748067425483d830d2029009e00685d9000601041c1828500ea01140f091592b1201c440c8035004e04740fa96ef06b2125c84a907b21a20c3480a821d04423482013c00d0bb2000c02095890efa009caa3831507060a1403a96ef00660d6424b8e8720f60ba4828403384f6462c16b97be804f00342ec80030082456406082db0b8900362ec800300824564ac48071001a00cc1b580270182480428290dc80671764006847f05f2000c7cf875d0082202c142877d24c2179c3c885db211e1d1c416817d0a0203c468b805a804f01048ac807106d6030404c80270a0a00ccbf1913130424372019c0dd048208dca0890dc801b17640018041050a01148ac9589001a0dd402b87bd0cae139c48a967d2ac22f4c01980272fb606940b580f080af176400191592b1200341ba806f006a015c197861a80af015c2ec800322b25624006837500de000caf9918b032a176402096ef01ba0e0c1428075008a4564ac48071103200d4272807b040a023404a8a431c8a1ab41538359055212fa04ac2151a41023606e8035048208dc02e941103ba43741528501011901be06e91592b1205dc9008d4f1cf5015e2ec91592b12000c0068375066206548ac97e3226256241ba833101ba0104142877d00ae176c84787cd02fa06ec0784057a2b256241ba80dd0e22138c73d400d80820114038877d0eba0dac08e9267050a01bcb77836b1f3e0e0c8ac9589006a176c847815b02fa05dc0ef80f108a60c0407c8057045a549400686ff0f9900360c981df05ee0c041b58f9f0eba0b8c29b809d0bce3344127800c80af434479a841c801b078440c8695045a549402b80951c1613a41ce800d1d310256177905c810f00b4a8a80fa80df1ef432b870926ba139c0198301138501063be926b09f24aec3ad95890efa01049eb92852f7247b405f8046808356248ac806f09f24aec3ad804503c200d404394110a9a52540208e1b01ee0d6ca12802f172602fc1de82372cd60ee419e8d4d1ac636d48eb8dda810f56248ac806f09f201c43be80350c4a084486e869480df13e490093d704625f22001c5d900e2000c03a92bb03b201a4339804880d313e43ad877d109e18a4513925509025922024d2511595000e2ec8ef5025a562403880350a1a01a43ab87bd0cae139c48a967d17a6176c0bb806f00060a141c186731f3a3eb2001c0350bb2562403487570cae14343de891517a601bc27385db02ee4cb4038812d02a63bd43be884f0e8e347c427812d08820bf40ae8c3f05f611ec024800280df1df44288045183237648d7874680d314342ec8071025a054c2e496ef06b2125c3a6806f00d2306406d839f0316057c2b382d080df14342ec8071025a054c77a80350b92125c03485030c3e0b5424b884f010e01c442482b90316159c400806f310e097c1bb8379114a0a4a043c12d00e2405416a8087057230fc231847b21a1021e038812d02a643bc3f182b903160c544008567308a1cd44b1829312d60a7456b8fca80d30a141c1867321dd)))) (q (q (ReplayFast.packedGroup 6 0x4c640402380262ed2002c75b0efe350c3cb4001801e001402a880b0002066454f86e70052008cac4803502521c446a7806902ee5f541f680e3004a3542011c02300a900a602a9159004726bc8db81f31d365734898400180aa003c00280010046456403e8081002e008400e82850176403c1dc8373255e0eb2011c00500aa008c2ea85d71b1229ac6a7822524f60ad43cc4023801e00140008055004606f401481771a9e0a142ed875b017e01ec09f40299f4203aa011c055008a202c007800500021844014818302ee0a1465b802b08e600cc01187090651008e02a806b000218440114033996e202c2f3966b0f3260ac0318f7516fe008a015c75b1016179c11f972706f60f9c69b877f2e8e028448940299a9e3a6c019400f800a000402a8249049607246a7809500523a6cafd802b001e03948e08033850a176c3ad84e70a5d00ae00081cb00aa0014124824b1a9e025474d95fb038a18449738067137e0a1465b80228053001402a82490496353c04a80291d3657ea014c00100aa0014124824b1a9e0a143ad81c503964b9c4058219012a07243088e9b01da14bc36e85c72abe26fc011c013003e22041d4808e800b004c00080550072008c0e581c5036607240288029000a042404b80f5013900160098001004606cc0968055039607140e4803900a200a491f80052b16184440c87991bde60ac07786ef0e221bfcba9802b001e5bcc99990ed01d22844a4383b900b60c4c1b2402b802604b402a883f026a00ac1fd8881045500160098055004600040e581c50366072401c8051005248fc9919361161e0012014c0131a3211ec40592e70efe5d1c10481ed19e65a6430789ef0f7202a406691d2804700e4096800100aa32f40118029009e01446b892e1037e06e496f87991bde60ac807807f07fe20cc8768440805300040118629007204b430880550bce00a403b89fd201e06e425385fd053e1102014c001004618a465e803900aa179c9f293610f321c4c37f882d104e20cc01480db094e35140ea8e4d025500a6009847b068e0fb4067837d0065008e0008285007204b402a85e70eb6008c02780510286484497b4023800232f401c80550bce008c80781bf1c9a0242011c013197a01540008039247e00ec41987090e2604b4308804300ba008c01440438026117405980cb00de035c00f828311222204205403b80261d6c65e85c9025a18442f38e9b0f321e4443b877f00ee27f44ff804f02ca015c0de81b904c611ec29792e70166123c00980d7013231cc15c8e050e5900e6009812d000201542f380430eb618a491f8065197a00ec3cc8ab90f2221dc3bf803903fa11ec06880ca8073004c55c8799197a05dc2f38187037e548c07f9313201e17542d287a900720ee411293651e42007c22e8098807705dc09687111a9e20b457e81231342176c05d803b00c2605c0858da103550196009875b039607140d98141039237bc3cb97530efe521c0a5847b25ce0522021c001008606cc0a0817319e60a14032860e808700041428cbd02ee04b400080550bce0194bab80431ae2028c0fe80611c9a0382051ccbd037e03fc0194043997a179c0bb806500722bf409481bf2a464c4c021900e8133004c06b8e4904c5010e14284a70ada2dfc220400181aa004c02a809910120004ac580430f3233ccc15925b247e028c0c0882d063e26ec89f82168147112c349868f220502660098001016e010c02a80990186013477a96130f32112c679956d01ee0e7a04cc013000202dc77a83b508950176009880b08f61a541bd86ff106d010e009800100aa202c02e809901aa010c084814127b2474c1bd809d841211ea04cc0550002035404bc1090282507c411405d8026015400080c3009a1e24131805d24b651ec2418075073e43bc24b925906b10176009805515a6026400087892c26132402e839f0242025a04cc2972261025e00980010f1201544058ad3004a48a409685e70eb63a84bb084fd20422c7c3dc8cdb035e052c81a8bc4811f004c0f8818b054e0b3415c880104cd000606a801300aa000404783692e020784124824b01ca003c8478d3b1376268493d858d02ae005c01082b31fba4e9cbd897eb29ee387c0e083b921d6083a047c00100aa280c12489bb107a1e643ad89b324ce3a6c99495d080bb004c31290ff047222041d440018026023c1c1805501aa09241258d4f012a000422580671995000602a80d50492092c6a78417011e039400780011b120ad493d400180260354007838300ea015440c82130bb60174883910b2146098c26584e309ce488479c85630562059c00082e121dd0256740800f2b29023e02a81990c161cc439c926701aa33cc74d82c31a7501eeae8879080cb213c3dc87c10ada35f2011c02308922eac0da402380260784013923f0045009e009837d041618a40ff867715a62c7c23d80651e5a5b2a011c01303c219d401380230296494403d40238026009c0f086751c1a008a013c5e70026078423d97050efe19d4200880b06fa1d6c1058d1f19c6023c0b683ed024a0d041a3829107ee1d1c6ab8a1f1dea04e457382bd004d023e0f0820b099901ee68f9449282e1004405875b041607843bf9705087a12dc21289130ade02844ba81fc80f301ec03c8075011b004c311935b139a25543a980ab110231ccbec848f0f7a) (ReplayFast.packedGroup 6 0x46e44b8805510d2266c65b86d905bd00ce3be80770aae02b40698eb12c4d000e004858d00c2008403a84f90efa010c31e8801054e0a0c2b589730b3612ac9eb85570422087c6d3800304d900860048043016a002415380430012001c2c680610c7a20044d6856b12fe25f44b7859b0956015431282df004202ccb8382f104a20c52010c2930efa02b416a8761050e2854935809e800f0154003803308ba008478c40338012001c019802100c100ce004800700421df41538043050625cc44886370bce082c0c581f7100215ac728807505be1d6c95d97b709f2303c93086bd05861bbc38482f5011246ac04d80dd038d001e00380370012010c0968415054e0b540c68e4904d900ae02d8000800f0334003824b0492353c02a40078012001c015820b006605fc0c0805506aa179c25c4007841601542f380068067093491c84af020249a47ac805d0e5e16dc2d88b7e80570004030805500b6101c1258d4e804f565401a8e808037202c3f58709009626fa004c00905260154136801b1172000c9c3401b84da006c03a805500120a4c0218001059a36b416f87ff1172039a00dc00905262eac02a85e50086006c0cc813d082a009c27e86290eb6213c3be92bb304a0034b38809501c21a3200dc26d00120a4c5d582d50c52015402193f3189a57ac0c581f105e259c43188dad10022434166811705bd00664278037018e36bcb8c8449038a0622004c05500320e3c2f28043108a206400d844105aa09b400487e70056062c400863d0ace365402c8097027a3132015c2d505e6010cb559825025a020420a931b246a09fc4ee835916e6518c16f400980ea0064171838f00360a94220800905aa010c136802b0ada03441ac867f1cda262c16691512f024c6c096402b84da1f9c1cf807506f2010c422818b03e2200431e85671b2a26e402c87b1012e256c09683592b3e5fb40f3401b8032030c1c2826d00ea01341ac867f1cda264416689692ff644640c5401980aa00ac00c831500360004318865f0316006c166838f00862114820826d08820b543f3870f06f2025c062902905bd00ae1c78019008604b43228315024e110416a870f2e8e025a00cc0430ffe015418a82df0eba4e32007c00f0032053c0c84019801e021400c8075005605fc0b9802d005e1c24103402fa92a3dc451f402da4aa0724bf7402b803201d40078cbd004b19a4096875b1012179c036929d148a152c2dc9495005e01ca00cc00f1012010c23680a901760dfc94e802a801f020c04280470122003c14280191a76017404780bb2212172c0284019808e003c1428a44801f02144278503001e5e0433187b90f9e1f0441a86ff25626152007c04700ea00644df800f0eba0094016840503461ccc021883d0f8a1bbc06d8432805b035403d802900ea010c377809d164600fc01940258eba140c03e8083010a1df41058409027620e43e18807078609ec0168025098a037c2ab400f8a06213c3be87470092003c20487c501b1003e00c804700ea02444df884f0a061df43a3804900a6003c02184372cd61e4c37780d6801f213c023877d00fa006403a8091137e021425485030e8e01240298a8f001e349c42785030efa1d1c0d18aaf0bee0b74023807d003202440248053151e020c03180b7084e202c20280a7021a32c409b83ed010e1252053c4051016109c041817302f20fb4043816080c7068c0c7400f80f6018c053966b214a044c0074053909e01f43be8aef025a306404d80bf00c6029c22090a91dc2014c8188fbb02e607947fd40bf909e140c3be8309109e140c3be8def0e8d026e204813b08a60ef2024c9bf0106095c13d827d08a6102409d8e18808f006403e877d0eb613e4023884f1c7a18a4b718c47015e2c1432b809a808f4aec00c80490106038c0ec84f90eb601f4042877d06ea02fcbf78047094a4f5c2ab8211010e08c40728405030903960bd83e681c71d6c3be805d0d9a4a149288d012a8d012604180850efa34ec02e86cd0092551a070c75b0c525b8c0d78c3481b304ec1e140a1a23200aa00cc1d9010a179c06a86ff003201d420287c50dde010c05080d901b710dc06b40d980ea010c5228439187e036405580d681b30b64253843281431f14021817901ae10dc1e0801f0142349c16c815081af01ac59180ba80331d6c62883fd257613e46c780ab067e3af400c80471b0a072495440d5880a20f2068c5e70e121fac32b87571012083441b8259074e53ec13c40cf824e02ca002c77f0eb6499c002406180c20002066d08700a9032e71e984709fa18a43ad8b34818718a40d480ae818318440aa401989f2006475e40b593ee0a9a011c097110200fc02b400f973e125c0114001801e000465e4013802602d205dc01304c5027e009809e8173004c09740938026024a05bc013026102be0098120803f004c00f40ad80260472055c013045502a60098c94814f004c0a540a380261222050c0130889027600980a68133004c875409780260fca04ac01319b5024600983be811f004c5bd408180261e2203dc013072101de00990dc80d7004c92c4069802619da033c013194501960098bd880c7004c23d4061802619ba02ec0130ce5016e009867480af004c61840518026322a027c01318e5010e00982b88077004c5fe403980262e9a019c01317c100ae0098c9c8053)) (q (ReplayFast.packedGroup 5 0x26003800900ea000c006888100aa02ec0058c192ff6006401c80510076172c2b3843f03b2004a005c003000e02ec02a8881001e002403a800d0a06213c02b803f00ca30fc01c80ab00164bac0c389cb226e259400d80a100a1003e00397ed000e364c01180028017000c44080bb00ae00e4055887d08ba002a004c77d0eb618a4004400d8efa184431180750eb6002662392bb24aa59c419982d7090206740994007800611b402a800700c20264015800d00ea0a1400780a90052080c004400f9102000a006c00700062204030800f001a0192007c77f000a49ac203801e801b00ac0308003007e005c02b400780061df444080bb0152001c935801f00d6101c037837f00ae01d401f800500c9001e0018881015202ec05180510b96002403a8007001e0104006400980061f7c1bf92f11f2201aa003c031000a00f2001c055000600240128007002207c400085c9050a03040454011800e009400185c9001200440308383050a022a008c0250cd20072003c02500061724008800703e100463ad80012f6e49843898d3b1979001e00185c910124a74012858d0042001c00486310cd2055c0089495005e292c38888348023202494e875b008600b437786ff00662dcc8e489d913aa0d5438f91db071a02f4008840b02e100ce02182e707460514134402d907a100c20280051d361e6405880c90f520dd2012c5e700061724004802b00665edc50d806d0e1201740129495005900ce004802b0efa0074935807501820a9c1ac837f04d900760f880038012000c049802b006601542f3801d14360e0c1429108803b01542f38033000e0a4c00482a7000600ac049812d143601d41c18035003a0124068826d050a431c7958358806b0a9c021818b008a10544fb403380120a9c001802b0126017401985a700aa1df42f3926b00da09b41ac930b00e900ce001800900561df4003803300fe4a5418a805524d6057c140905522d61a4c7f19059021204140e58b708067000c004805d0066000c004805d054e00ac3be812d00aa49ac1ac826d004a2c6c03a403380120a9c001802b0efa04b48b4824d02e601549358fc706b252541368b1b005a01d2001c0070012000c0108033006a011c01b40498bae00c2023ca77002e010c153829305aa0b7c31b83790d4a1ffc5b989d7181209b201bc003031500d601980030cd2062a019c0030042002402182a7059a017c13640218012001c02182a703160a4c31b80170172008416a82df059a0de435287ff04da0ed47a94021802e0294056400380121634030802100ea4aecbdb84f90586000c01984ab04da00242c680612f6e1bbc021863d1002) (q (ReplayFast.packedGroup 2 0x2c034856d085d00160048001001601a409680031102015400380af00ae00fc04b8079000a101c01d400b80060024440804f000218c402a80070332197c02880bb0b96159c00586292282032c01386250dde46f4033400b8176000c44080090002001c32f8051009e015403a80152632019c03587572719) (ReplayFast.packedGroup 1 0xc0048881001604b40028075000200ec03c808d012e01c401f80cf00ad000600380090002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34466 : (runProg 6 (evenMask 217) (s34466,get4 s34466 0) p34466).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 45] [48] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6437 := (m.poolC false [18, 46] [48] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h32 h48 h64 h78 h91 h96 h104 h106 h112 h120
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34466 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R u57 Z3011 57),Z7449,(R u1 Z8 1)⟩,⟨Z721,Z4091,Z721,Z721⟩,⟨(R u91 Z1424 91),Z5361,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2332,Z6561,Z2332,Z2332⟩⟩,⟨⟨(R u68 Z170 68),(R u64 (R u48 Z3267 48) 64),(R Z7675 u104 104),(R u68 Z170 68)⟩,⟨Z916,(R (R Z4426 u32 32) u96 96),Z916,Z916⟩,⟨(R u65 Z1689 65),(R (R (R Z5616 u32 32) u96 96) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u48 Z2459 48),Z6848,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨(R u68 Z365 68),Z3527,(R Z7833 u104 104),(R u68 Z365 68)⟩,⟨Z1113,Z4600,Z1113,Z1113⟩,⟨(R u117 Z1909 117),Z5954,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 Z2698 120),Z7031,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u68 Z590 68),Z3739,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u121 Z1270 121),Z5034,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2157,Z6284,Z2157,Z2157⟩,⟨(R u117 Z2843 117),(R Z7259 u104 104),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u64 Z3070 64),Z7479,(R u65 Z27 65)⟩,⟨Z741,Z4143,Z741,Z741⟩,⟨Z1475,(R (R Z5510 u32 32) u96 96),Z1475,Z1475⟩,⟨(R u48 Z2360 48),Z6638,(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨(R u65 Z213 65),Z3359,Z7724,(R u65 Z213 65)⟩,⟨(R u4 Z976 4),(R (R Z4447 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1760 u106 106),(R (R Z5645 u32 32) u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u48 Z2476 48),Z6906,(R u48 Z2476 48),(R u48 Z2476 48)⟩⟩,⟨⟨(R u65 Z424 65),Z3581,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1129,Z4692,Z1129,Z1129⟩,⟨Z1957,Z6030,Z1957,Z1957⟩,⟨(R u53 Z2729 53),Z7085,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z634 78),Z3797,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1310,(R (R Z5122 u32 32) u96 96),Z1310,Z1310⟩,⟨Z2216,Z6330,Z2216,Z2216⟩,⟨(R u57 Z2918 57),Z7296,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3105,(R Z7525 u104 104),(R u68 (R u65 Z65 65) 68)⟩,⟨Z757,Z4235,Z757,Z757⟩,⟨(R (R Z1521 u14 14) u32 32),Z5536,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u48 Z2409 48),Z6690,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z277,Z3418,(R Z7757 u104 104),Z277⟩,⟨(R u68 Z1013 68),(R Z4476 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1813,Z5686,Z1813,Z1813⟩,⟨Z2601,Z6928,Z2601,Z2601⟩⟩,⟨⟨(R Z514 u27 27),Z3632,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1166,Z4938,Z1166,Z1166⟩,⟨Z1998,Z6110,Z1998,Z1998⟩,⟨(R u117 Z2749 117),(R Z7160 u104 104),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z689 78),Z3861,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1337,(R (R Z5195 u32 32) u96 96),Z1337,Z1337⟩,⟨Z2238,Z6394,Z2238,Z2238⟩,⟨(R u121 Z2937 121),Z7358,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z3207 u128 128),Z7585,(R u4 Z153 4)⟩,⟨Z869,Z4308,Z869,Z869⟩,⟨Z1568,(R (R Z5595 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2441,Z6801,Z2441,Z2441⟩⟩,⟨⟨Z329,Z3469,Z7788,Z329⟩,⟨Z1070,Z4542,Z1070,Z1070⟩,⟨(R u68 Z1848 68),(R Z5759 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2649,Z6992,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z554 4),Z3688,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1206 u32 32) u56 56),(R (R Z4986 u32 32) u96 96),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u48 Z2035 48),Z6194,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u117 Z2785 117),(R Z7196 u104 104),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z705,Z4051,Z705,Z705⟩,⟨(R u91 Z1384 91),Z5302,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2293 u112 112),(R Z6512 u104 104),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u57 Z2953 57),Z7403,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u121 Z3028 121),Z7456,(R u1 Z12 1)⟩,⟨Z725,Z4104,Z725,Z725⟩,⟨Z1436,(R Z5374 u106 106),Z1436,Z1436⟩,⟨Z2344,Z6581,Z2344,Z2344⟩⟩,⟨⟨(R u68 Z174 68),Z3319,(R Z7691 u104 104),(R u68 Z174 68)⟩,⟨Z940,(R (R (R Z4430 u32 32) u96 96) u106 106),Z940,Z940⟩,⟨(R u65 Z1700 65),(R (R Z5623 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u48 Z2463 48),Z6860,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R u68 Z377 68),Z3538,Z7843,(R u68 Z377 68)⟩,⟨Z1117,Z4614,Z1117,Z1117⟩,⟨(R u117 Z1917 117),Z5970,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u120 Z2703 120),Z7048,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨Z612,Z3763,Z612,Z612⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5060 u32 32) u96 96),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2161,Z6302,Z2161,Z2161⟩,⟨(R u117 Z2847 117),Z7267,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3087,Z7491,(R u65 Z31 65)⟩,⟨Z745,Z4186,Z745,Z745⟩,⟨Z1485,(R (R Z5515 u32 32) u96 96),Z1485,Z1485⟩,⟨(R u78 Z2383 78),(R Z6656 u104 104),(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨Z225,Z3376,Z7737,Z225⟩,⟨(R u4 Z984 4),(R (R Z4452 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1764 u106 106),(R (R Z5652 u32 32) u96 96),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6910,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z431 65),Z3586,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1151,Z4722,Z1151,Z1151⟩,⟨Z1970,Z6044,Z1970,Z1970⟩,⟨(R u53 Z2736 53),Z7104,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z641,Z3803,Z641,Z641⟩,⟨Z1317,(R Z5128 u106 106),Z1317,Z1317⟩,⟨Z2221,Z6338,Z2221,Z2221⟩,⟨(R u57 Z2922 57),(R Z7301 u104 104),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R u57 (R u53 Z3123 53) 57),Z7531,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u78 Z785 78),(R (R Z4261 u32 32) u96 96),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u78 Z1532 78),Z5560,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2413,Z6733,Z2413,Z2413⟩⟩,⟨⟨Z303,Z3425,Z7764,Z303⟩,⟨(R u53 Z1027 53),Z4496,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1817,(R Z5715 u106 106),Z1817,Z1817⟩,⟨Z2606,Z6937,Z2606,Z2606⟩⟩,⟨⟨(R Z519 u27 27),Z3641,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1174,(R (R Z4966 u32 32) u96 96),Z1174,Z1174⟩,⟨Z2016,Z6129,Z2016,Z2016⟩,⟨Z2753,Z7177,Z2753,Z2753⟩⟩,⟨⟨(R u78 Z693 78),Z3875,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u91 Z1368 91),(R (R Z5235 u32 32) u96 96),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2242,Z6430,Z2242,Z2242⟩,⟨(R u121 Z2941 121),Z7367,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R u64 Z3220 64),Z7615,(R u4 Z158 4)⟩,⟨Z887,(R (R Z4371 u32 32) u96 96),Z887,Z887⟩,⟨(R u91 Z1591 91),(R (R Z5599 u32 32) u96 96),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2445,Z6820,Z2445,Z2445⟩⟩,⟨⟨Z334,Z3473,(R Z7804 u104 104),Z334⟩,⟨Z1088,Z4551,Z1088,Z1088⟩,⟨(R u68 Z1860 68),Z5793,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2662,Z6997,Z2662,Z2662⟩⟩,⟨⟨(R u4 Z561 4),Z3713,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1211,Z4991,Z1211,Z1211⟩,⟨(R u57 Z2089 57),Z6218,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2789 117),Z7211,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z709,Z4067,Z709,Z709⟩,⟨(R u91 Z1389 91),Z5339,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2310,Z6537,Z2310,Z2310⟩,⟨(R u121 Z2973 121),Z7420,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u121 (R u91 Z3038 91) 121),(R Z7462 u104 104),(R u1 Z18 1)⟩,⟨Z733,Z4118,Z733,Z733⟩,⟨Z1453,(R Z5381 u106 106),Z1453,Z1453⟩,⟨Z2348,(R Z6606 u104 104),Z2348,Z2348⟩⟩,⟨⟨(R u1 Z181 1),Z3337,Z7702,(R u1 Z181 1)⟩,⟨(R u91 Z948 91),(R (R Z4435 u32 32) u96 96),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1720,(R (R Z5629 u32 32) u96 96),Z1720,Z1720⟩,⟨(R u48 Z2467 48),Z6878,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R u1 Z392 1),Z3546,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1121,Z4638,Z1121,Z1121⟩,⟨Z1931,Z5994,Z1931,Z1931⟩,⟨(R u120 Z2709 120),Z7065,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R Z621 u14 14),Z3782,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1290,Z5103,Z1290,Z1290⟩,⟨Z2194,Z6312,Z2194,Z2194⟩,⟨(R (R u120 (R Z2906 u104 104) 120) u128 128),Z7275,(R (R u120 (R Z2906 u104 104) 120) u128 128),(R (R u120 (R Z2906 u104 104) 120) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3094,Z7507,Z35⟩,⟨Z749,(R (R Z4203 u32 32) u96 96),Z749,Z749⟩,⟨Z1497,(R (R Z5520 u32 32) u96 96),Z1497,Z1497⟩,⟨Z2401,(R Z6664 u104 104),Z2401,Z2401⟩⟩,⟨⟨Z251,Z3385,Z7745,Z251⟩,⟨(R u4 Z990 4),(R (R Z4461 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1788,(R Z5666 u106 106),Z1788,Z1788⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6914,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z461 u14 14),Z3593,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1157,Z4731,Z1157,Z1157⟩,⟨(R Z1974 u104 104),Z6061,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u117 Z2740 117),Z7132,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z681 78),Z3823,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1325,(R Z5149 u106 106),Z1325,Z1325⟩,⟨Z2226,Z6361,Z2226,Z2226⟩,⟨(R u57 Z2929 57),Z7317,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R u121 (R u117 Z3149 117) 121),Z7542,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u1 Z814 1),Z4268,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u78 Z1536 78),Z5576,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2417,Z6761,Z2417,Z2417⟩⟩,⟨⟨Z315,Z3441,Z7772,Z315⟩,⟨(R u117 Z1056 117),Z4510,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1827 4),Z5726,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2611,Z6942,Z2611,Z2611⟩⟩,⟨⟨(R u91 Z531 91),Z3651,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1178,Z4973,Z1178,Z1178⟩,⟨Z2023,(R Z6146 u104 104),Z2023,Z2023⟩,⟨(R u53 Z2761 53),(R Z7182 u104 104),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z697 78),Z3879,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u91 Z1373 91),(R (R Z5241 u32 32) u96 96),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u48 Z2254 48),Z6453,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u121 Z2945 121),(R Z7384 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3237,Z7630,(R u68 Z162 68)⟩,⟨Z899,Z4391,Z899,Z899⟩,⟨Z1595,(R (R Z5606 u32 32) u96 96),Z1595,Z1595⟩,⟨(R Z2449 u112 112),Z6831,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R u4 Z341 4),Z3491,(R Z7818 u104 104),(R u4 Z341 4)⟩,⟨Z1098,(R Z4558 u106 106),Z1098,Z1098⟩,⟨(R u53 Z1877 53),Z5826,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2668,Z7006,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z574 68),Z3721,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u120 Z1221 120),Z5004,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u121 Z2125 121),Z6234,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2819 53),Z7238,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z713,Z4076,Z713,Z713⟩,⟨(R u91 Z1393 91),(R (R Z5343 u32 32) u96 96),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2319,(R Z6545 u104 104),Z2319,Z2319⟩,⟨(R u121 Z2979 121),Z7434,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3052,Z7471,(R u65 Z23 65)⟩,⟨Z737,Z4135,Z737,Z737⟩,⟨Z1471,Z5406,Z1471,Z1471⟩,⟨Z2353,Z6622,Z2353,Z2353⟩⟩,⟨⟨(R u65 Z206 65),Z3352,(R Z7718 u104 104),(R u65 Z206 65)⟩,⟨(R u91 Z961 91),(R (R Z4439 u32 32) u96 96),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1734,(R (R Z5640 u32 32) u96 96),Z1734,Z1734⟩,⟨(R u64 (R u48 Z2471 48) 64),Z6897,(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩⟩,⟨⟨(R u65 Z415 65),Z3551,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1125,Z4648,Z1125,Z1125⟩,⟨Z1939,(R Z6008 u104 104),Z1939,Z1939⟩,⟨(R u53 Z2724 53),(R Z7076 u104 104),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u78 Z629 78),Z3787,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1299,(R (R (R Z5117 u32 32) u96 96) u106 106),Z1299,Z1299⟩,⟨Z2207,Z6318,Z2207,Z2207⟩,⟨(R (R u120 (R Z2910 u104 104) 120) u128 128),Z7283,(R (R u120 (R Z2910 u104 104) 120) u128 128),(R (R u120 (R Z2910 u104 104) 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z3101 u128 128),(R Z7516 u104 104),(R u4 (R u1 Z39 1) 4)⟩,⟨Z753,Z4219,Z753,Z753⟩,⟨Z1505,Z5526,Z1505,Z1505⟩,⟨(R u48 Z2405 48),Z6678,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨(R u78 Z268 78),Z3412,Z7751,(R u78 Z268 78)⟩,⟨(R u68 Z1006 68),(R (R Z4465 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1802,(R Z5671 u106 106),Z1802,Z1802⟩,⟨Z2581,Z6923,Z2581,Z2581⟩⟩,⟨⟨(R u78 Z472 78),Z3601,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1162,Z4913,Z1162,Z1162⟩,⟨Z1982,(R Z6078 u104 104),Z1982,Z1982⟩,⟨(R u117 Z2744 117),Z7149,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z685 78),Z3837,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1330,Z5170,Z1330,Z1330⟩,⟨Z2233,(R Z6378 u104 104),Z2233,Z2233⟩,⟨(R u121 Z2933 121),Z7350,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3183,Z7557,(R u4 Z146 4)⟩,⟨(R u65 Z845 65),Z4283,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u78 Z1546 78),(R (R Z5589 u32 32) u96 96),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2421,Z6790,Z2421,Z2421⟩⟩,⟨⟨Z322,Z3447,(R Z7783 u104 104),Z322⟩,⟨(R u117 Z1064 117),Z4522,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1834 4),Z5741,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2634,Z6982,Z2634,Z2634⟩⟩,⟨⟨Z541,Z3682,Z541,Z541⟩,⟨Z1182,(R (R (R Z4981 u32 32) u96 96) u106 106),Z1182,Z1182⟩,⟨(R Z2027 u104 104),Z6162,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z7191,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u78 Z701 78),Z3884,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u91 Z1377 91),(R (R Z5246 u32 32) u96 96),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R Z2289 u106 106) u112 112),Z6494,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u57 Z2949 57),Z7392,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z3260 u128 128),Z7657,(R u68 Z166 68)⟩,⟨Z911,(R (R Z4422 u32 32) u96 96),Z911,Z911⟩,⟨Z1599,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1599,Z1599⟩,⟨Z2453,(R Z6842 u104 104),Z2453,Z2453⟩⟩,⟨⟨(R u4 Z351 4),Z3500,Z7823,(R u4 Z351 4)⟩,⟨Z1105,(R Z4586 u106 106),Z1105,Z1105⟩,⟨(R u117 Z1900 117),Z5837,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2692 u56 56),(R Z7022 u104 104),(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u68 Z583 68),Z3733,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u57 Z1242 57),(R Z5019 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2145,Z6262,Z2145,Z2145⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7251 u104 104),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z717,Z4086,Z717,Z717⟩,⟨(R Z1418 u27 27),(R (R Z5349 u32 32) u96 96),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2323,Z6550,Z2323,Z2323⟩,⟨(R u57 Z3000 57),Z7441,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z3013 57),Z7450,(R u1 Z9 1)⟩,⟨Z722,Z4092,Z722,Z722⟩,⟨(R u91 Z1429 91),Z5362,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2334,Z6570,Z2334,Z2334⟩⟩,⟨⟨(R u68 Z171 68),(R u64 (R u48 Z3270 48) 64),Z7679,(R u68 Z171 68)⟩,⟨Z917,(R (R Z4427 u32 32) u96 96),Z917,Z917⟩,⟨(R u65 Z1692 65),(R (R Z5617 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u64 (R u48 Z2460 48) 64),Z6852,(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩⟩,⟨⟨(R u68 Z366 68),Z3530,(R Z7834 u104 104),(R u68 Z366 68)⟩,⟨Z1114,Z4602,Z1114,Z1114⟩,⟨(R u117 Z1911 117),Z5958,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 Z2699 120),Z7037,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u68 Z592 68),Z3741,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u121 Z1271 121),Z5035,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2158,Z6294,Z2158,Z2158⟩,⟨(R u117 Z2844 117),Z7260,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u64 Z3071 64),Z7480,(R u65 Z28 65)⟩,⟨Z742,Z4146,Z742,Z742⟩,⟨Z1476,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1476,Z1476⟩,⟨(R u48 Z2362 48),Z6644,(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨(R u65 Z214 65),Z3372,Z7727,(R u65 Z214 65)⟩,⟨(R u4 Z978 4),(R (R Z4448 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1761,(R (R Z5646 u32 32) u96 96),Z1761,Z1761⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6907,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z427 65),Z3582,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1135,Z4706,Z1135,Z1135⟩,⟨Z1959,Z6034,Z1959,Z1959⟩,⟨(R u53 Z2731 53),Z7087,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u78 Z635 78),Z3799,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1313,(R (R Z5124 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2217,Z6332,Z2217,Z2217⟩,⟨(R u57 Z2919 57),Z7297,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R u57 (R u53 Z3110 53) 57),Z7526,(R u4 (R u1 Z89 1) 4)⟩,⟨Z758,Z4242,Z758,Z758⟩,⟨(R (R Z1524 u14 14) u32 32),Z5541,(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨(R u48 Z2410 48),Z6694,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z281,Z3420,Z7759,Z281⟩,⟨(R u68 Z1015 68),Z4478,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1814,Z5696,Z1814,Z1814⟩,⟨Z2602,Z6929,Z2602,Z2602⟩⟩,⟨⟨Z515,Z3633,Z515,Z515⟩,⟨Z1167,(R (R Z4939 u32 32) u96 96),Z1167,Z1167⟩,⟨Z2001,Z6112,Z2001,Z2001⟩,⟨(R u117 Z2750 117),Z7164,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z690 78),Z3866,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1338,(R (R Z5222 u32 32) u96 96),Z1338,Z1338⟩,⟨Z2239,Z6409,Z2239,Z2239⟩,⟨(R u121 Z2938 121),Z7359,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z3208 u128 128),Z7594,(R u4 Z154 4)⟩,⟨Z879,Z4310,Z879,Z879⟩,⟨Z1569,(R (R Z5596 u32 32) u96 96),Z1569,Z1569⟩,⟨Z2442,Z6802,Z2442,Z2442⟩⟩,⟨⟨Z330,Z3470,Z7791,Z330⟩,⟨Z1076,Z4546,Z1076,Z1076⟩,⟨(R u68 Z1853 68),(R Z5763 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2658,Z6994,Z2658,Z2658⟩⟩,⟨⟨(R u4 Z555 4),Z3707,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z4988 u32 32) u96 96),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u48 Z2045 48),Z6196,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u117 Z2786 117),Z7197,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z706,Z4055,Z706,Z706⟩,⟨(R u91 Z1386 91),(R (R Z5327 u32 32) u96 96),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R (R Z2294 u106 106) u112 112),Z6522,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R u57 Z2954 57),Z7406,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u121 (R u91 Z3029 91) 121),Z7457,(R u1 Z14 1)⟩,⟨Z729,Z4110,Z729,Z729⟩,⟨(R Z1446 u96 96),(R Z5376 u106 106),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2345,Z6590,Z2345,Z2345⟩⟩,⟨⟨Z175,Z3321,Z7692,Z175⟩,⟨(R Z941 u27 27),(R (R (R Z4431 u32 32) u96 96) u106 106),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u65 Z1703 65),(R (R Z5624 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u64 (R u48 Z2464 48) 64),Z6866,(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩⟩,⟨⟨(R Z384 u104 104),Z3540,Z7849,(R Z384 u104 104)⟩,⟨Z1118,Z4618,Z1118,Z1118⟩,⟨Z1919,Z5982,Z1919,Z1919⟩,⟨(R u120 Z2704 120),Z7049,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z614,Z3775,Z614,Z614⟩,⟨(R u121 Z1279 121),(R (R Z5075 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2162,Z6308,Z2162,Z2162⟩,⟨(R u117 Z2848 117),Z7268,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3088,Z7498,(R u65 Z32 65)⟩,⟨Z746,Z4190,Z746,Z746⟩,⟨Z1487,(R (R Z5516 u32 32) u96 96),Z1487,Z1487⟩,⟨(R u78 Z2384 78),(R Z6658 u104 104),(R u78 Z2384 78),(R u78 Z2384 78)⟩⟩,⟨⟨Z228,Z3378,Z7738,Z228⟩,⟨(R u4 Z986 4),(R (R Z4457 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1765,Z5661,Z1765,Z1765⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6911 u104 104),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z436,Z3587,Z436,Z436⟩,⟨Z1153,Z4724,Z1153,Z1153⟩,⟨(R Z1971 u104 104),Z6046,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u117 Z2737 117),(R Z7122 u104 104),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z651,Z3806,Z651,Z651⟩,⟨Z1319,Z5130,Z1319,Z1319⟩,⟨Z2222,Z6340,Z2222,Z2222⟩,⟨(R u57 Z2926 57),Z7302,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R u121 (R u117 Z3136 117) 121),(R Z7533 u104 104),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u78 Z786 78),(R (R Z4262 u32 32) u96 96),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1533,Z5564,Z1533,Z1533⟩,⟨Z2414,Z6744,Z2414,Z2414⟩⟩,⟨⟨Z306,Z3427,Z7766,Z306⟩,⟨(R u53 Z1032 53),Z4502,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1818,Z5717,Z1818,Z1818⟩,⟨Z2607,Z6938,Z2607,Z2607⟩⟩,⟨⟨(R u91 Z522 91),Z3642,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1175,Z4967,Z1175,Z1175⟩,⟨Z2018,Z6130,Z2018,Z2018⟩,⟨(R u53 Z2758 53),Z7178,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u78 Z694 78),Z3876,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u91 Z1369 91),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u48 Z2243 48),Z6434,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u121 Z2942 121),Z7373,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R u64 Z3221 64),(R Z7620 u104 104),(R u68 Z159 68)⟩,⟨Z888,(R (R Z4372 u32 32) u96 96),Z888,Z888⟩,⟨(R u91 Z1592 91),(R (R Z5600 u32 32) u96 96),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2446,Z6824,Z2446,Z2446⟩⟩,⟨⟨(R u4 Z335 4),Z3477,(R Z7805 u104 104),(R u4 Z335 4)⟩,⟨Z1090,Z4552,Z1090,Z1090⟩,⟨(R u68 Z1864 68),Z5794,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2663,Z6998,Z2663,Z2663⟩⟩,⟨⟨(R u4 Z563 4),Z3716,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u120 Z1212 120),Z4994,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u57 Z2095 57),Z6222,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2806,Z7212,Z2806,Z2806⟩⟩,⟨⟨Z710,(R (R Z4070 u32 32) u96 96),Z710,Z710⟩,⟨(R u91 Z1390 91),(R (R Z5340 u32 32) u96 96),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2313,Z6538,Z2313,Z2313⟩,⟨(R u121 Z2974 121),(R Z7428 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u121 Z3039 121),Z7463,(R u65 Z20 65)⟩,⟨Z734,Z4119,Z734,Z734⟩,⟨Z1459,Z5387,Z1459,Z1459⟩,⟨(R u48 Z2349 48),Z6610,(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨(R u1 Z186 1),Z3339,(R Z7706 u104 104),(R u1 Z186 1)⟩,⟨Z950,(R (R Z4436 u32 32) u96 96),Z950,Z950⟩,⟨Z1724,(R (R Z5630 u32 32) u96 96),Z1724,Z1724⟩,⟨(R u64 (R u48 Z2468 48) 64),Z6884,(R u64 (R u48 Z2468 48) 64),(R u64 (R u48 Z2468 48) 64)⟩⟩,⟨⟨(R u1 Z396 1),Z3547,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1122,Z4644,Z1122,Z1122⟩,⟨Z1933,Z5998,Z1933,Z1933⟩,⟨(R u120 Z2710 120),Z7068,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u78 Z626 78),Z3783,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1291,Z5114,Z1291,Z1291⟩,⟨Z2195,Z6313,Z2195,Z2195⟩,⟨(R (R u120 Z2907 120) u128 128),(R Z7278 u104 104),(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3098,Z7509,(R u4 (R u1 Z36 1) 4)⟩,⟨Z750,(R (R Z4204 u32 32) u96 96),Z750,Z750⟩,⟨Z1498,Z5521,Z1498,Z1498⟩,⟨(R u48 Z2402 48),(R Z6666 u104 104),(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨(R Z254 u14 14),Z3386,Z7746,(R Z254 u14 14)⟩,⟨(R u68 Z999 68),(R (R Z4462 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1789,(R Z5667 u106 106),Z1789,Z1789⟩,⟨Z2560,Z6917,Z2560,Z2560⟩⟩,⟨⟨(R Z462 u14 14),Z3594,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1158,Z4732,Z1158,Z1158⟩,⟨Z1975,Z6062,Z1975,Z1975⟩,⟨(R u117 Z2741 117),Z7134,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z682 78),Z3830,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1326,(R Z5155 u106 106),Z1326,Z1326⟩,⟨Z2228,Z6362,Z2228,Z2228⟩,⟨(R u121 Z2930 121),Z7329,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3158,Z7549,(R u4 Z143 4)⟩,⟨Z833,Z4270,Z833,Z833⟩,⟨(R u78 Z1543 78),Z5586,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2418,Z6785,Z2418,Z2418⟩⟩,⟨⟨Z316,Z3443,Z7773,Z316⟩,⟨(R u117 Z1058 117),Z4512,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1828 4),Z5729,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2613,Z6943,Z2613,Z2613⟩⟩,⟨⟨Z532,Z3671,Z532,Z532⟩,⟨Z1179,Z4978,Z1179,Z1179⟩,⟨(R Z2024 u104 104),Z6150,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u53 Z2762 53),Z7183,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 Z698 78),Z3881,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u91 Z1374 91),(R (R Z5242 u32 32) u96 96),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2266,Z6462,Z2266,Z2266⟩,⟨Z2946,(R Z7385 u104 104),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3256,Z7643,(R u68 Z163 68)⟩,⟨Z901,Z4418,Z901,Z901⟩,⟨(R u91 Z1596 91),(R (R Z5607 u32 32) u96 96),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2450 u112 112),(R Z6833 u104 104),(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨(R u4 Z345 4),Z3493,(R Z7819 u104 104),(R u4 Z345 4)⟩,⟨Z1101,(R Z4560 u106 106),Z1101,Z1101⟩,⟨(R u53 Z1879 53),Z5827,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2669,Z7011,Z2669,Z2669⟩⟩,⟨⟨(R u68 Z577 68),Z3722,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u120 Z1224 120),Z5007,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2126 121),Z6236,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2820 53),Z7244,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z714,Z4078,Z714,Z714⟩,⟨Z1394,(R (R Z5344 u32 32) u96 96),Z1394,Z1394⟩,⟨Z2320,(R Z6546 u104 104),Z2320,Z2320⟩,⟨(R u121 Z2981 121),(R Z7438 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 Z3059 64),(R Z7474 u104 104),(R u65 Z24 65)⟩,⟨Z738,(R (R Z4138 u32 32) u96 96),Z738,Z738⟩,⟨Z1472,Z5407,Z1472,Z1472⟩,⟨Z2354,(R Z6632 u104 104),Z2354,Z2354⟩⟩,⟨⟨(R u65 Z207 65),Z3353,(R Z7719 u104 104),(R u65 Z207 65)⟩,⟨Z966,(R (R Z4440 u32 32) u96 96),Z966,Z966⟩,⟨Z1735,(R (R Z5641 u32 32) u96 96),Z1735,Z1735⟩,⟨(R u48 Z2472 48),Z6898,(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨(R u65 Z418 65),Z3563,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1126,Z4682,Z1126,Z1126⟩,⟨Z1942,Z6010,Z1942,Z1942⟩,⟨(R u53 Z2725 53),Z7077,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z631 78),Z3789,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1300,(R (R Z5118 u32 32) u96 96),Z1300,Z1300⟩,⟨Z2210,Z6324,Z2210,Z2210⟩,⟨(R (R u120 (R Z2911 u104 104) 120) u128 128),Z7287,(R (R u120 (R Z2911 u104 104) 120) u128 128),(R (R u120 (R Z2911 u104 104) 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3102,Z7517,(R u68 (R u65 Z62 65) 68)⟩,⟨Z754,Z4222,Z754,Z754⟩,⟨Z1507,Z5530,Z1507,Z1507⟩,⟨(R u48 Z2406 48),Z6680,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨(R u78 Z269 78),Z3413,(R Z7754 u104 104),(R u78 Z269 78)⟩,⟨(R u68 Z1008 68),(R (R Z4466 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1803,Z5679,Z1803,Z1803⟩,⟨Z2582,Z6924,Z2582,Z2582⟩⟩,⟨⟨(R u78 Z478 78),Z3603,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1163,Z4920,Z1163,Z1163⟩,⟨Z1984,(R Z6080 u104 104),Z1984,Z1984⟩,⟨(R u117 Z2745 117),Z7155,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z686 78),Z3839,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1331,Z5171,Z1331,Z1331⟩,⟨Z2235,Z6385,Z2235,Z2235⟩,⟨(R u121 Z2934 121),Z7353,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3204,Z7558,(R u4 Z147 4)⟩,⟨(R u65 Z849 65),Z4294,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1548 u96 96),(R (R Z5590 u32 32) u96 96),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2438,Z6796,Z2438,Z2438⟩⟩,⟨⟨Z323,Z3462,(R Z7784 u104 104),Z323⟩,⟨(R u117 Z1065 117),Z4524,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1836 4),Z5742,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2639,Z6987,Z2639,Z2639⟩⟩,⟨⟨Z546,Z3683,Z546,Z546⟩,⟨Z1185,(R (R Z4982 u32 32) u96 96),Z1185,Z1185⟩,⟨(R Z2028 u104 104),Z6170,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7192,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u78 Z702 78),Z3885,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u91 Z1378 91),Z5257,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2290 u106 106) u112 112),Z6496,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u57 Z2950 57),Z7400,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z3261 u128 128),Z7663,(R u68 Z167 68)⟩,⟨Z913,(R (R Z4423 u32 32) u96 96),Z913,Z913⟩,⟨(R Z1603 u96 96),(R (R (R Z5612 u32 32) u96 96) u106 106),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u48 Z2456 48),Z6843,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R u4 Z352 4),Z3501,Z7824,(R u4 Z352 4)⟩,⟨Z1107,(R Z4588 u106 106),Z1107,Z1107⟩,⟨(R u117 Z1903 117),Z5856,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 Z2693 120),(R Z7023 u104 104),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u68 Z586 68),Z3735,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u57 Z1244 57),Z5021,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2147,(R Z6270 u104 104),Z2147,Z2147⟩,⟨(R u120 (R u117 Z2834 117) 120),Z7252,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z718,Z4087,Z718,Z718⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z5350 u32 32) u96 96),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2325,Z6552,Z2325,Z2325⟩,⟨(R u57 Z3001 57),Z7444,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u121 Z3026 121),Z7453,(R u1 Z10 1)⟩,⟨Z723,Z4100,Z723,Z723⟩,⟨(R u91 Z1430 91),Z5372,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2336,(R Z6578 u104 104),Z2336,Z2336⟩⟩,⟨⟨(R u68 Z172 68),(R u64 (R u48 Z3276 48) 64),Z7682,(R u68 Z172 68)⟩,⟨Z921,(R (R Z4428 u32 32) u96 96),Z921,Z921⟩,⟨(R u65 Z1694 65),(R (R Z5619 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u48 Z2461 48),Z6853,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R u68 Z371 68),Z3531,(R Z7835 u104 104),(R u68 Z371 68)⟩,⟨Z1115,Z4604,Z1115,Z1115⟩,⟨(R u117 Z1913 117),Z5962,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2700,Z7038,Z2700,Z2700⟩⟩,⟨⟨Z595,Z3756,Z595,Z595⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5046,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2159,Z6296,Z2159,Z2159⟩,⟨(R u117 Z2845 117),Z7261,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3072,Z7483,(R u65 Z29 65)⟩,⟨Z743,Z4154,Z743,Z743⟩,⟨Z1478,(R (R Z5512 u32 32) u96 96),Z1478,Z1478⟩,⟨Z2365,Z6646,Z2365,Z2365⟩⟩,⟨⟨(R u65 Z218 65),Z3373,Z7733,(R u65 Z218 65)⟩,⟨(R u4 Z980 4),(R (R Z4449 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1762 u106 106),(R (R Z5650 u32 32) u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6908,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z428 65),Z3583,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1138,Z4707,Z1138,Z1138⟩,⟨Z1968,Z6038,Z1968,Z1968⟩,⟨(R u53 Z2732 53),(R Z7089 u104 104),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z637,Z3800,Z637,Z637⟩,⟨Z1315,(R (R Z5125 u32 32) u96 96),Z1315,Z1315⟩,⟨Z2219,Z6334,Z2219,Z2219⟩,⟨(R u57 Z2920 57),Z7298,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R u57 (R u53 Z3116 53) 57),Z7527,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u48 Z765 48),Z4250,(R u48 Z765 48),(R u48 Z765 48)⟩,⟨(R (R Z1526 u14 14) u32 32),(R Z5545 u106 106),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R u48 Z2411 48),Z6716,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z301,Z3422,Z7760,Z301⟩,⟨(R u68 Z1016 68),Z4480,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1815,Z5701,Z1815,Z1815⟩,⟨Z2604,Z6935,Z2604,Z2604⟩⟩,⟨⟨(R Z517 u27 27),Z3635,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1169,Z4944,Z1169,Z1169⟩,⟨Z2003,Z6114,Z2003,Z2003⟩,⟨(R u117 Z2751 117),Z7167,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z691 78),Z3868,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1339,Z5223,Z1339,Z1339⟩,⟨Z2240,Z6418,Z2240,Z2240⟩,⟨(R u121 Z2939 121),Z7365,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3209,Z7602,(R u4 Z155 4)⟩,⟨Z882,Z4311,Z882,Z882⟩,⟨Z1573,(R (R Z5597 u32 32) u96 96),Z1573,Z1573⟩,⟨Z2443,Z6803,Z2443,Z2443⟩⟩,⟨⟨Z332,Z3471,Z7794,Z332⟩,⟨Z1082,Z4549,Z1082,Z1082⟩,⟨(R u68 Z1854 68),(R Z5766 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2660,(R Z6995 u104 104),Z2660,Z2660⟩⟩,⟨⟨(R u4 Z557 4),Z3710,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z4989 u32 32) u96 96),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2083,Z6202,Z2083,Z2083⟩,⟨(R u117 Z2787 117),Z7198,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z707,Z4058,Z707,Z707⟩,⟨(R u91 Z1387 91),(R Z5330 u106 106),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2295,Z6526,Z2295,Z2295⟩,⟨(R u57 Z2955 57),Z7407,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z3036 121),Z7458,(R u1 Z15 1)⟩,⟨Z731,Z4114,Z731,Z731⟩,⟨Z1447,(R Z5379 u106 106),Z1447,Z1447⟩,⟨Z2346,Z6592,Z2346,Z2346⟩⟩,⟨⟨(R u1 Z176 1),Z3323,Z7694,(R u1 Z176 1)⟩,⟨(R Z942 u27 27),(R (R (R Z4432 u32 32) u96 96) u106 106),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1706,(R (R Z5626 u32 32) u96 96),Z1706,Z1706⟩,⟨(R u48 Z2465 48),(R Z6871 u104 104),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z387,Z3542,Z387,Z387⟩,⟨Z1119,Z4619,Z1119,Z1119⟩,⟨Z1924,Z5989,Z1924,Z1924⟩,⟨Z2706,Z7050,Z2706,Z2706⟩⟩,⟨⟨Z615,Z3778,Z615,Z615⟩,⟨(R u121 Z1280 121),Z5087,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2189,Z6309,Z2189,Z2189⟩,⟨(R u120 Z2892 120),Z7269,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3092,Z7502,(R u65 Z33 65)⟩,⟨Z747,Z4198,Z747,Z747⟩,⟨Z1495,(R (R Z5518 u32 32) u96 96),Z1495,Z1495⟩,⟨(R u78 Z2394 78),(R Z6660 u104 104),(R u78 Z2394 78),(R u78 Z2394 78)⟩⟩,⟨⟨(R Z249 u14 14),Z3380,(R Z7742 u104 104),(R Z249 u14 14)⟩,⟨(R u4 Z987 4),(R (R Z4458 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1782,Z5662,Z1782,Z1782⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6912,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z440,Z3589,Z440,Z440⟩,⟨Z1155,Z4728,Z1155,Z1155⟩,⟨(R Z1972 u104 104),Z6054,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u117 Z2738 117),Z7123,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 Z679 78),Z3808,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1320,Z5137,Z1320,Z1320⟩,⟨Z2223,Z6342,Z2223,Z2223⟩,⟨(R u57 Z2927 57),Z7303,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R u121 (R u117 Z3142 117) 121),Z7535,(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R Z809 u96 96) u112 112),(R (R Z4263 u32 32) u96 96),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u78 Z1534 78),Z5565,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2415,Z6749,Z2415,Z2415⟩⟩,⟨⟨Z310,Z3428,Z7769,Z310⟩,⟨(R u53 Z1038 53),Z4504,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1822 4),Z5722,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2608,(R Z6940 u104 104),Z2608,Z2608⟩⟩,⟨⟨(R u91 Z525 91),Z3647,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1176,Z4968,Z1176,Z1176⟩,⟨Z2021,Z6132,Z2021,Z2021⟩,⟨(R u53 Z2759 53),Z7179,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z695 78),Z3877,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u91 Z1370 91),(R (R Z5238 u32 32) u96 96),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2245,Z6437,Z2245,Z2245⟩,⟨(R u121 Z2943 121),Z7380,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3228,Z7624,(R u68 Z160 68)⟩,⟨Z895,Z4386,Z895,Z895⟩,⟨Z1593,(R (R Z5602 u32 32) u96 96),Z1593,Z1593⟩,⟨Z2447,Z6826,Z2447,Z2447⟩⟩,⟨⟨(R u4 Z339 4),Z3488,Z7810,(R u4 Z339 4)⟩,⟨Z1091,(R Z4554 u106 106),Z1091,Z1091⟩,⟨Z1871,Z5795,Z1871,Z1871⟩,⟨Z2665,Z7004,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z564 4),Z3718,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u120 Z1215 120),Z5001,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u121 Z2121 121),Z6224,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2817 53),Z7224,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z711,(R (R Z4071 u32 32) u96 96),Z711,Z711⟩,⟨(R u91 Z1391 91),(R (R Z5341 u32 32) u96 96),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2316,Z6541,Z2316,Z2316⟩,⟨(R u121 Z2976 121),Z7429,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 (R u91 Z3040 91) 121),Z7464,(R u65 Z21 65)⟩,⟨Z735,Z4120,Z735,Z735⟩,⟨Z1469,Z5395,Z1469,Z1469⟩,⟨(R u48 Z2350 48),Z6614,(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨(R u1 Z193 1),Z3341,Z7708,(R u1 Z193 1)⟩,⟨(R u91 Z954 91),(R (R Z4437 u32 32) u96 96),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1726,(R (R Z5631 u32 32) u96 96),Z1726,Z1726⟩,⟨(R u48 Z2469 48),Z6885,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R u1 Z398 1),Z3548,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1123,Z4646,Z1123,Z1123⟩,⟨Z1935,Z6002,Z1935,Z1935⟩,⟨Z2716,Z7071,Z2716,Z2716⟩⟩,⟨⟨(R u78 Z627 78),Z3784,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1294,(R (R Z5115 u32 32) u96 96),Z1294,Z1294⟩,⟨Z2196,Z6314,Z2196,Z2196⟩,⟨(R u120 (R Z2908 u104 104) 120),(R Z7279 u104 104),(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z3099 u128 128),Z7512,(R u4 (R u1 Z37 1) 4)⟩,⟨Z751,Z4206,Z751,Z751⟩,⟨Z1499,(R Z5522 u106 106),Z1499,Z1499⟩,⟨(R u48 Z2403 48),Z6673,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨(R u78 Z262 78),Z3388,(R Z7748 u104 104),(R u78 Z262 78)⟩,⟨(R u68 Z1002 68),(R (R Z4463 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1796,(R Z5669 u106 106),Z1796,Z1796⟩,⟨Z2573,Z6921,Z2573,Z2573⟩⟩,⟨⟨(R Z466 u14 14),Z3595,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1160,Z4904,Z1160,Z1160⟩,⟨(R Z1976 u104 104),Z6064,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u117 Z2742 117),Z7141,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u78 Z683 78),Z3833,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1328,(R Z5156 u106 106),Z1328,Z1328⟩,⟨Z2230,Z6364,Z2230,Z2230⟩,⟨(R u121 Z2931 121),Z7340,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R u64 Z3173 64),(R Z7552 u104 104),(R u4 Z144 4)⟩,⟨(R u65 Z840 65),(R Z4276 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1544,(R (R Z5587 u32 32) u96 96),Z1544,Z1544⟩,⟨Z2419,(R Z6787 u104 104),Z2419,Z2419⟩⟩,⟨⟨Z317,Z3445,Z7779,Z317⟩,⟨(R u117 Z1059 117),Z4518,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1831 4),Z5730,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2618,Z6949,Z2618,Z2618⟩⟩,⟨⟨(R u91 Z535 91),Z3675,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1180,(R (R Z4979 u32 32) u96 96),Z1180,Z1180⟩,⟨(R Z2025 u104 104),Z6154,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u53 Z2763 53),Z7184,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z699 78),Z3882,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u91 Z1375 91),(R (R Z5244 u32 32) u96 96),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2276,(R Z6470 u104 104),Z2276,Z2276⟩,⟨(R u57 Z2947 57),Z7388,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z3258 u128 128),Z7647,(R u68 Z164 68)⟩,⟨Z905,Z4419,Z905,Z905⟩,⟨(R u91 Z1597 91),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2451 u112 112),Z6835,(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨(R u4 Z346 4),Z3495,(R Z7820 u104 104),(R u4 Z346 4)⟩,⟨Z1103,(R Z4578 u106 106),Z1103,Z1103⟩,⟨(R u53 Z1881 53),Z5830,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2690,Z7018,Z2690,Z2690⟩⟩,⟨⟨(R u68 Z580 68),Z3726,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1229 u96 96),Z5011,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 Z2128 121),Z6253,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2821 53),Z7245,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z715,Z4080,Z715,Z715⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z5346 u32 32) u96 96),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2321,(R Z6548 u104 104),Z2321,Z2321⟩,⟨(R Z2998 u106 106),Z7439,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3061,(R Z7475 u104 104),(R u65 Z25 65)⟩,⟨Z739,(R (R Z4139 u32 32) u96 96),Z739,Z739⟩,⟨Z1473,Z5417,Z1473,Z1473⟩,⟨Z2356,Z6634,Z2356,Z2356⟩⟩,⟨⟨(R u65 Z208 65),Z3355,(R Z7720 u104 104),(R u65 Z208 65)⟩,⟨Z970,(R (R Z4445 u32 32) u96 96),Z970,Z970⟩,⟨Z1736,(R (R Z5642 u32 32) u96 96),Z1736,Z1736⟩,⟨(R u64 (R u48 Z2473 48) 64),Z6901,(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩⟩,⟨⟨(R u65 Z421 65),Z3566,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1127,Z4683,Z1127,Z1127⟩,⟨Z1945,Z6014,Z1945,Z1945⟩,⟨(R u53 Z2726 53),Z7078,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u78 Z632 78),Z3791,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1302,(R (R Z5119 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2212,(R Z6326 u104 104),Z2212,Z2212⟩,⟨(R u57 Z2916 57),Z7288,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z3103 u128 128),Z7522,(R u68 (R u65 Z63 65) 68)⟩,⟨Z755,Z4223,Z755,Z755⟩,⟨Z1509,Z5531,Z1509,Z1509⟩,⟨(R u48 Z2407 48),Z6682,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z270,Z3415,(R Z7755 u104 104),Z270⟩,⟨(R u68 Z1010 68),(R (R Z4467 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1805,Z5681,Z1805,Z1805⟩,⟨Z2585,(R Z6926 u104 104),Z2585,Z2585⟩⟩,⟨⟨(R Z490 u106 106),Z3613,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1164,Z4921,Z1164,Z1164⟩,⟨Z1986,Z6081,Z1986,Z1986⟩,⟨(R u117 Z2747 117),(R Z7158 u104 104),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z687 78),Z3840,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1335,Z5192,Z1335,Z1335⟩,⟨Z2236,Z6386,Z2236,Z2236⟩,⟨(R u121 Z2935 121),(R Z7356 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z3205 u128 128),Z7561,(R u4 Z149 4)⟩,⟨Z859,Z4295,Z859,Z859⟩,⟨Z1553,(R (R Z5592 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2439,Z6797,Z2439,Z2439⟩⟩,⟨⟨Z327,Z3465,(R Z7785 u104 104),Z327⟩,⟨(R u117 Z1067 117),Z4530,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1837 4),Z5745,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2646,Z6988,Z2646,Z2646⟩⟩,⟨⟨(R u4 Z548 4),Z3684,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1203 u32 32),(R (R Z4983 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2029,Z6174,Z2029,Z2029⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7193,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u78 Z703 78),Z3886,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u91 Z1379 91),Z5266,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2291 u106 106) u112 112),Z6502,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R u57 Z2951 57),Z7401,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3263,Z7670,(R u68 Z168 68)⟩,⟨Z914,(R (R Z4424 u32 32) u96 96),Z914,Z914⟩,⟨(R u1 Z1663 1),(R (R (R Z5614 u32 32) u96 96) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u64 (R u48 Z2457 48) 64),Z6845,(R u64 (R u48 Z2457 48) 64),(R u64 (R u48 Z2457 48) 64)⟩⟩,⟨⟨(R u4 Z353 4),Z3505,Z7825,(R u4 Z353 4)⟩,⟨Z1108,Z4590,Z1108,Z1108⟩,⟨(R u117 Z1905 117),Z5862,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2694,Z7027,Z2694,Z2694⟩⟩,⟨⟨(R u68 Z587 68),Z3737,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5028,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2151,Z6278,Z2151,Z2151⟩,⟨(R u120 (R u117 Z2835 117) 120),Z7253,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z719,Z4088,Z719,Z719⟩,⟨(R u91 Z1422 91),(R (R Z5351 u32 32) u96 96),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2328,Z6553,Z2328,Z2328⟩,⟨(R u57 Z3002 57),(R Z7447 u104 104),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u121 Z3027 121),(R Z7455 u104 104),(R u1 Z11 1)⟩,⟨Z724,Z4103,Z724,Z724⟩,⟨Z1435,(R Z5373 u106 106),Z1435,Z1435⟩,⟨Z2342,(R Z6580 u104 104),Z2342,Z2342⟩⟩,⟨⟨(R u68 Z173 68),Z3317,Z7689,(R u68 Z173 68)⟩,⟨(R Z938 u27 27),(R (R (R Z4429 u32 32) u96 96) u106 106),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u65 Z1698 65),(R (R Z5622 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u64 (R u48 Z2462 48) 64),Z6859,(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩⟩,⟨⟨(R u68 Z372 68),Z3534,(R Z7837 u104 104),(R u68 Z372 68)⟩,⟨Z1116,Z4610,Z1116,Z1116⟩,⟨(R u117 Z1914 117),Z5966,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2701,Z7043,Z2701,Z2701⟩⟩,⟨⟨Z599,Z3761,Z599,Z599⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5056,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2160,Z6298,Z2160,Z2160⟩,⟨(R u117 Z2846 117),Z7262,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3086,Z7486,(R u65 Z30 65)⟩,⟨Z744,Z4178,Z744,Z744⟩,⟨Z1484,(R (R Z5513 u32 32) u96 96),Z1484,Z1484⟩,⟨Z2382,(R Z6654 u104 104),Z2382,Z2382⟩⟩,⟨⟨(R u65 Z219 65),Z3375,(R Z7735 u104 104),(R u65 Z219 65)⟩,⟨(R u4 Z982 4),(R (R Z4450 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1763 u106 106),(R (R Z5651 u32 32) u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6909,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z430 65),Z3585,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1146,Z4708,Z1146,Z1146⟩,⟨Z1969,Z6042,Z1969,Z1969⟩,⟨(R u53 Z2735 53),Z7090,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z639,Z3801,Z639,Z639⟩,⟨Z1316,(R (R Z5126 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2220,Z6336,Z2220,Z2220⟩,⟨(R u57 Z2921 57),Z7299,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R u57 (R u53 Z3122 53) 57),Z7528,(R u4 (R u1 Z91 1) 4)⟩,⟨(R (R Z779 u14 14) u32 32),Z4251,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1531,(R Z5550 u106 106),Z1531,Z1531⟩,⟨Z2412,(R Z6725 u104 104),Z2412,Z2412⟩⟩,⟨⟨Z302,Z3424,Z7763,Z302⟩,⟨Z1023,Z4491,Z1023,Z1023⟩,⟨Z1816,Z5707,Z1816,Z1816⟩,⟨Z2605,Z6936,Z2605,Z2605⟩⟩,⟨⟨(R Z518 u27 27),Z3639,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1172,Z4951,Z1172,Z1172⟩,⟨Z2014,Z6126,Z2014,Z2014⟩,⟨(R u117 Z2752 117),Z7173,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z692 78),Z3873,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1340,Z5234,Z1340,Z1340⟩,⟨Z2241,(R Z6426 u104 104),Z2241,Z2241⟩,⟨(R u121 Z2940 121),Z7366,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3211,Z7609,(R u4 Z156 4)⟩,⟨Z885,(R (R Z4370 u32 32) u96 96),Z885,Z885⟩,⟨(R u91 Z1590 91),(R (R (R Z5598 u32 32) u96 96) u106 106),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2444,Z6815,Z2444,Z2444⟩⟩,⟨⟨Z333,Z3472,Z7800,Z333⟩,⟨Z1087,Z4550,Z1087,Z1087⟩,⟨(R u68 Z1859 68),(R Z5781 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2661,Z6996,Z2661,Z2661⟩⟩,⟨⟨(R u4 Z560 4),Z3712,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1209,(R (R Z4990 u32 32) u96 96),Z1209,Z1209⟩,⟨(R u57 Z2086 57),(R Z6210 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2788 117),Z7199,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z708,Z4059,Z708,Z708⟩,⟨(R u91 Z1388 91),Z5334,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2306,Z6533,Z2306,Z2306⟩,⟨(R u57 Z2956 57),Z7408,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u121 Z3037 121),Z7459,(R u1 Z17 1)⟩,⟨Z732,Z4115,Z732,Z732⟩,⟨Z1450,(R Z5380 u106 106),Z1450,Z1450⟩,⟨Z2347,Z6602,Z2347,Z2347⟩⟩,⟨⟨(R u1 Z180 1),Z3331,Z7701,(R u1 Z180 1)⟩,⟨(R Z943 u27 27),(R (R Z4433 u32 32) u96 96),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1712,(R (R Z5627 u32 32) u96 96),Z1712,Z1712⟩,⟨(R u64 (R u48 Z2466 48) 64),Z6875,(R u64 (R u48 Z2466 48) 64),(R u64 (R u48 Z2466 48) 64)⟩⟩,⟨⟨(R u1 Z389 1),Z3543,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1120,Z4620,Z1120,Z1120⟩,⟨Z1929,Z5990,Z1929,Z1929⟩,⟨Z2707,Z7053,Z2707,Z2707⟩⟩,⟨⟨(R Z620 u14 14),Z3780,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1288,(R (R Z5102 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2190,Z6310,Z2190,Z2190⟩,⟨(R u120 Z2898 120),Z7274,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3093,Z7503,(R u65 Z34 65)⟩,⟨Z748,(R (R Z4202 u32 32) u96 96),Z748,Z748⟩,⟨Z1496,(R (R Z5519 u32 32) u96 96),Z1496,Z1496⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6662 u104 104),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩⟩,⟨⟨(R Z250 u14 14),Z3384,Z7744,(R Z250 u14 14)⟩,⟨(R u4 Z989 4),(R (R Z4460 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1787,(R Z5664 u106 106),Z1787,Z1787⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6913,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z456,Z3591,Z456,Z456⟩,⟨Z1156,Z4730,Z1156,Z1156⟩,⟨(R Z1973 u104 104),Z6060,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 Z2739 117),(R Z7131 u104 104),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z680 78),Z3809,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1322,Z5147,Z1322,Z1322⟩,⟨Z2224,Z6358,Z2224,Z2224⟩,⟨(R u57 Z2928 57),Z7304,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R u121 (R u117 Z3148 117) 121),Z7536,(R u68 (R u65 Z117 65) 68)⟩,⟨Z811,(R (R Z4264 u32 32) u96 96),Z811,Z811⟩,⟨Z1535,Z5575,Z1535,Z1535⟩,⟨Z2416,Z6760,Z2416,Z2416⟩⟩,⟨⟨Z311,Z3430,(R Z7770 u104 104),Z311⟩,⟨(R u117 Z1053 117),Z4508,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1825 4),Z5724,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2610,Z6941,Z2610,Z2610⟩⟩,⟨⟨(R u91 Z529 91),Z3649,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1177,(R Z4969 u106 106),Z1177,Z1177⟩,⟨Z2022,Z6138,Z2022,Z2022⟩,⟨(R u53 Z2760 53),Z7180,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z696 78),Z3878,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u91 Z1372 91),(R (R Z5239 u32 32) u96 96),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u48 Z2248 48),Z6440,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u121 Z2944 121),(R Z7383 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3229,Z7627,(R u68 Z161 68)⟩,⟨Z897,Z4387,Z897,Z897⟩,⟨Z1594,(R (R Z5605 u32 32) u96 96),Z1594,Z1594⟩,⟨(R Z2448 u112 112),Z6829,(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨(R u4 Z340 4),Z3489,Z7812,(R u4 Z340 4)⟩,⟨Z1093,(R Z4556 u106 106),Z1093,Z1093⟩,⟨(R u53 Z1874 53),Z5816,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2666,Z7005,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z566 4),Z3719,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u120 Z1218 120),Z5003,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u121 Z2123 121),Z6226,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2818 53),Z7235,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z712,(R (R Z4072 u32 32) u96 96),Z712,Z712⟩,⟨(R u91 Z1392 91),(R (R (R Z5342 u32 32) u96 96) u106 106),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2318,Z6544,Z2318,Z2318⟩,⟨(R u121 Z2977 121),Z7431,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 (R u91 Z3041 91) 121),Z7465,(R u65 Z22 65)⟩,⟨Z736,Z4128,Z736,Z736⟩,⟨Z1470,Z5396,Z1470,Z1470⟩,⟨(R u48 Z2351 48),Z6618,(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨(R u65 Z202 65),Z3351,Z7715,(R u65 Z202 65)⟩,⟨(R u91 Z958 91),(R (R Z4438 u32 32) u96 96),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1729,(R (R Z5638 u32 32) u96 96),Z1729,Z1729⟩,⟨(R u64 (R u48 Z2470 48) 64),Z6886,(R u64 (R u48 Z2470 48) 64),(R u64 (R u48 Z2470 48) 64)⟩⟩,⟨⟨(R u1 Z405 1),Z3550,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1124,Z4647,Z1124,Z1124⟩,⟨Z1937,(R Z6006 u104 104),Z1937,Z1937⟩,⟨(R u53 Z2722 53),Z7072,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u78 Z628 78),Z3786,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1296,(R (R Z5116 u32 32) u96 96),Z1296,Z1296⟩,⟨Z2198,Z6316,Z2198,Z2198⟩,⟨(R (R u120 (R Z2909 u104 104) 120) u128 128),(R Z7280 u104 104),(R (R u120 (R Z2909 u104 104) 120) u128 128),(R (R u120 (R Z2909 u104 104) 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z3100 u128 128),Z7514,(R u4 (R u1 Z38 1) 4)⟩,⟨Z752,Z4218,Z752,Z752⟩,⟨Z1500,Z5524,Z1500,Z1500⟩,⟨(R u48 Z2404 48),Z6674,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨(R u78 Z263 78),Z3390,Z7750,(R u78 Z263 78)⟩,⟨(R u68 Z1004 68),(R (R Z4464 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1797,(R Z5670 u106 106),Z1797,Z1797⟩,⟨Z2576,Z6922,Z2576,Z2576⟩⟩,⟨⟨(R u78 Z467 78),Z3596,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1161,(R (R Z4908 u32 32) u96 96),Z1161,Z1161⟩,⟨Z1977,Z6070,Z1977,Z1977⟩,⟨(R u117 Z2743 117),Z7142,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u78 Z684 78),Z3835,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1329,Z5164,Z1329,Z1329⟩,⟨Z2232,Z6370,Z2232,Z2232⟩,⟨(R u121 Z2932 121),Z7348,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R u64 Z3174 64),(R Z7554 u104 104),(R u4 Z145 4)⟩,⟨(R u65 Z843 65),Z4278,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u78 Z1545 78),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2420,Z6789,Z2420,Z2420⟩⟩,⟨⟨Z321,Z3446,(R Z7782 u104 104),Z321⟩,⟨(R u117 Z1062 117),Z4520,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1833 4),Z5731,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2623,Z6979,Z2623,Z2623⟩⟩,⟨⟨(R u91 Z538 91),Z3677,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1181,(R (R Z4980 u32 32) u96 96),Z1181,Z1181⟩,⟨(R Z2026 u104 104),Z6158,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7185,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u78 Z700 78),Z3883,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u91 Z1376 91),(R (R Z5245 u32 32) u96 96),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2278,Z6493,Z2278,Z2278⟩,⟨(R u57 Z2948 57),Z7389,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z3259 u128 128),Z7649,(R u68 Z165 68)⟩,⟨Z908,(R (R Z4421 u32 32) u96 96),Z908,Z908⟩,⟨(R u91 Z1598 91),(R (R (R Z5609 u32 32) u96 96) u106 106),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2452 u112 112),Z6839,(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨(R u4 Z347 4),Z3498,(R Z7821 u104 104),(R u4 Z347 4)⟩,⟨Z1104,(R Z4584 u106 106),Z1104,Z1104⟩,⟨(R u53 Z1885 53),Z5831,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2691 u56 56),Z7019,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u68 Z581 68),Z3732,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1235,(R Z5015 u106 106),Z1235,Z1235⟩,⟨(R Z2131 u106 106),Z6260,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u53 Z2822 53),Z7248,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z716,(R Z4084 u106 106),Z716,Z716⟩,⟨(R (R Z1417 u27 27) u32 32),(R (R Z5347 u32 32) u96 96),(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨Z2322,Z6549,Z2322,Z2322⟩,⟨Z2999,Z7440,Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 Z3069 64),(R Z7476 u104 104),(R u65 Z26 65)⟩,⟨Z740,(R (R Z4140 u32 32) u96 96),Z740,Z740⟩,⟨Z1474,(R (R Z5509 u32 32) u96 96),Z1474,Z1474⟩,⟨(R u48 Z2359 48),Z6636,(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨(R u65 Z212 65),Z3357,Z7723,(R u65 Z212 65)⟩,⟨(R u4 Z973 4),(R (R Z4446 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1744,(R (R Z5644 u32 32) u96 96),Z1744,Z1744⟩,⟨(R u64 (R u48 Z2474 48) 64),Z6902,(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩⟩,⟨⟨(R u65 Z422 65),Z3568,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1128,Z4690,Z1128,Z1128⟩,⟨Z1949,Z6018,Z1949,Z1949⟩,⟨(R u53 Z2728 53),Z7079,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u78 Z633 78),Z3793,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1305,(R (R Z5121 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2215,(R Z6328 u104 104),Z2215,Z2215⟩,⟨(R u57 Z2917 57),Z7290,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z3104 u128 128),Z7523,(R u68 (R u65 Z64 65) 68)⟩,⟨Z756,Z4230,Z756,Z756⟩,⟨Z1518,(R Z5532 u106 106),Z1518,Z1518⟩,⟨(R u48 Z2408 48),Z6689,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨(R u78 Z274 78),Z3417,(R Z7756 u104 104),(R u78 Z274 78)⟩,⟨(R u68 Z1012 68),(R (R Z4468 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1808,Z5685,Z1808,Z1808⟩,⟨Z2599,Z6927,Z2599,Z2599⟩⟩,⟨⟨Z493,Z3620,Z493,Z493⟩,⟨Z1165,(R (R Z4924 u32 32) u96 96),Z1165,Z1165⟩,⟨Z1995,Z6086,Z1995,Z1995⟩,⟨(R u117 Z2748 117),(R Z7159 u104 104),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z688 78),Z3854,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1336,Z5194,Z1336,Z1336⟩,⟨Z2237,Z6390,Z2237,Z2237⟩,⟨(R u121 Z2936 121),Z7357,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z3206 u128 128),Z7575,(R u4 Z152 4)⟩,⟨Z864,Z4302,Z864,Z864⟩,⟨Z1567,(R (R Z5593 u32 32) u96 96),Z1567,Z1567⟩,⟨Z2440,Z6798,Z2440,Z2440⟩⟩,⟨⟨Z328,Z3467,Z7787,Z328⟩,⟨(R u117 Z1069 117),Z4534,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1838 4),Z5752,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2648,Z6989,Z2648,Z2648⟩⟩,⟨⟨(R u4 Z551 4),Z3686,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1205 u56 56),(R (R Z4985 u32 32) u96 96),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u48 Z2032 48),Z6193,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u117 Z2784 117),Z7194,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u78 Z704 78),(R (R Z3923 u32 32) u96 96),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u91 Z1381 91),Z5290,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2292 u106 106),(R Z6510 u104 104),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 Z2952 57),Z7402,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R u64 Z3265 64),(R Z7673 u104 104),(R u68 Z169 68)⟩,⟨Z915,(R (R Z4425 u32 32) u96 96),Z915,Z915⟩,⟨(R u1 Z1677 1),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u48 Z2458 48),Z6846,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R u68 Z361 68),Z3506,Z7827,(R u68 Z361 68)⟩,⟨Z1110,Z4598,Z1110,Z1110⟩,⟨(R u117 Z1907 117),Z5914,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 Z2697 120),Z7028,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u68 Z589 68),Z3738,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u121 Z1268 121),Z5030,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2154,Z6282,Z2154,Z2154⟩,⟨(R u120 (R u117 Z2836 117) 120),Z7254,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z720,Z4090,Z720,Z720⟩,⟨(R u91 Z1423 91),Z5355,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2330,Z6557,Z2330,Z2330⟩,⟨(R u57 Z3010 57),Z7448,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34466 ok34466)
