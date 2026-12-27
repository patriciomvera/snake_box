import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1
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
private def s39447 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 2007157) (lf 124809468690524) (lf 155653)) (node (lf 122608365592719) (lf 3391869) (lf 8560145018799807512602) (lf 122608365592719)) (node (lf 69823216705567) (lf 8412679162496524402732) (lf 69823216705567) (lf 69823216705567)) (node (lf 135804653068439) (lf 124803965386764) (lf 135804653068439) (lf 135804653068439))) (node (node (lf 7379454317793767374980) (lf 1148555359906676926) (lf 8191291194421656813580) (lf 7379454317793767374980)) (node (lf 3825541157) (lf 918836587625283642) (lf 7305739405685070168100) (lf 3825541157)) (node (lf 127008023044291) (lf 7527109351664846848054) (lf 127008023044291) (lf 127008023044291)) (node (lf 17114587343) (lf 999880487781253140) (lf 17114587343) (lf 17114587343))) (node (node (lf 10134659219) (lf 3260711) (lf 7305766415188206534670) (lf 10134659219)) (node (lf 1466419) (lf 117656670634070) (lf 8191291225207982391364) (lf 1466419)) (node (lf 936861435992506508) (lf 981886981401952314) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 9076870068535266394278) (lf 124807186710560) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1269787) (lf 3473749) (lf 828744798566613014) (lf 1269787)) (node (lf 105015642742935) (lf 7896125284738862252062) (lf 105015642742935) (lf 105015642742935)) (node (lf 5839151171) (lf 1026937271326900308) (lf 5839151171) (lf 5839151171)) (node (lf 7315497005) (lf 6644531248) (lf 7315497005) (lf 7315497005)))) (node (node (node (lf 1204363) (lf 8523817079) (lf 666609712812425228) (lf 1204363)) (node (lf 87650737709102135901454371) (lf 819742002660163614) (lf 101158828245024) (lf 87650737709102135901454371)) (node (lf 12819292319) (lf 1144008871808794668) (lf 12819292319) (lf 12819292319)) (node (lf 119311441764553) (lf 666610816820346894) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 1155085) (lf 3211529) (lf 6789077437138304417806) (lf 1155085)) (node (lf 1417387) (lf 1026932874287022156) (lf 936838888621211684) (lf 1417387)) (node (lf 7047094345) (lf 8855392018564662329398) (lf 7047094345) (lf 7047094345)) (node (lf 14899937488) (lf 1022420479572934678) (lf 14899937488) (lf 14899937488))) (node (node (lf 10182981059645083369476) (lf 3522869) (lf 6789077440436839301140) (lf 10182981059645083369476)) (node (lf 33538930286629) (lf 1080989263955099748) (lf 33538930286629) (lf 33538930286629)) (node (lf 114912858300615) (lf 8043735291414593568844) (lf 114912858300615) (lf 114912858300615)) (node (lf 108807751456828358694338600) (lf 127558583386144) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 120407194820755) (lf 3440987) (lf 82469546491926) (lf 120407194820755)) (node (lf 11511308765289750265880) (lf 963857189729648670) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 46734814781461) (lf 1080981566367072342) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175194319) (lf 138001058070584) (lf 16175194319) (lf 16175194319)))) (node (node (node (lf 188423) (lf 1144050110474928310) (lf 76969035431948) (lf 188423)) (node (lf 125905692565667) (lf 1080950780913909790) (lf 936852081955274784) (lf 125905692565667)) (node (lf 14161600707) (lf 8855274923874838855732) (lf 14161600707) (lf 14161600707)) (node (lf 12765570287405265141786) (lf 1022424877082640398) (lf 12765570287405265141786) (lf 12765570287405265141786))) (node (node (lf 43432789811215) (lf 3178773) (lf 693632414114856974) (lf 43432789811215)) (node (lf 33538124849165) (lf 1035941172919189582) (lf 891820483057057840) (lf 33538124849165)) (node (lf 6107521035) (lf 9371981917422762115126) (lf 6107521035) (lf 6107521035)) (node (lf 57731139018789) (lf 84669039378458) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 84023517546404981246148614) (lf 3522875) (lf 738671705970737172) (lf 84023517546404981246148614)) (node (lf 101716973625493) (lf 131950456012912) (lf 101716973625493) (lf 101716973625493)) (node (lf 8781587041621250719886) (lf 9371972922318135263308) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 893003) (lf 90166598008868) (lf 893003) (lf 893003))) (node (node (lf 12617678988) (lf 3424615) (lf 7674728322658879438870) (lf 12617678988)) (node (lf 11584834534455804051498) (lf 7896017206044386557996) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 134704470204565) (lf 1144039658134372452) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507057856721) (lf 1044959920737026108) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 598057) (lf 893021) (lf 882782497342357516) (lf 598057)) (node (lf 11342766243) (lf 1035926877187244037) (lf 1044943972181000224) (lf 11342766243)) (node (lf 125908377247941) (lf 954862085102796852) (lf 125908377247941) (lf 125908377247941)) (node (lf 52232909938719) (lf 747678908648046612) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 2214731789) (lf 3244321) (lf 8191093037137563779086) (lf 2214731789)) (node (lf 1062952877763625100) (lf 116557159006292) (lf 8560289150480558047288) (lf 1062952877763625100)) (node (lf 44535388872717) (lf 927843785873408058) (lf 44535388872717) (lf 44535388872717)) (node (lf 1892455) (lf 1022425977399590938) (lf 1892455) (lf 1892455))) (node (node (lf 2214797335) (lf 3440973) (lf 936830092528189460) (lf 2214797335)) (node (lf 34638307581975) (lf 6862999530218191224862) (lf 34638307581975) (lf 34638307581975)) (node (lf 14027448521) (lf 9371972923417646891086) (lf 14027448521) (lf 14027448521)) (node (lf 1958059) (lf 1022435873809694758) (lf 1958059) (lf 1958059))) (node (node (lf 52228882915343) (lf 3482023) (lf 882790193923620890) (lf 52228882915343)) (node (lf 33539064504365) (lf 7896044227642150830124) (lf 33539064504365) (lf 33539064504365)) (node (lf 103367511432038939215052822) (lf 138003205611608) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13651122103079349665842) (lf 1044959921273897028) (lf 13651122103079349665842) (lf 13651122103079349665842))))) (node (node (node (node (lf 286731) (lf 8121131061) (lf 1044957166320771166) (lf 286731)) (node (lf 999903581552459918) (lf 3506557) (lf 90163174998048) (lf 999903581552459918)) (node (lf 12819325087) (lf 8855419034664868462636) (lf 12819325087) (lf 12819325087)) (node (lf 9076798002144061571222) (lf 1022420478901846028) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 2885787659) (lf 8523817073) (lf 5534689832924518449166) (lf 2885787659)) (node (lf 7046897705) (lf 1026922978682372154) (lf 8560118002699601379364) (lf 7046897705)) (node (lf 8486466154191170060422) (lf 8855274924974350483510) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 140202699612375) (lf 1022401787874983958) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 10403111059) (lf 3440941) (lf 7674728318260832927758) (lf 10403111059)) (node (lf 3691405347) (lf 1026940570734198874) (lf 999906875724759108) (lf 3691405347)) (node (lf 1062963875027648652) (lf 9371972912422530613306) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1908841) (lf 124807857881120) (lf 1908841) (lf 1908841))) (node (node (lf 50031738707987) (lf 3408215) (lf 891795194289324054) (lf 50031738707987)) (node (lf 9076653869361651925158) (lf 7896134291938117009438) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14698586323) (lf 9371981933915436531796) (lf 14698586323) (lf 14698586323)) (node (lf 15906676941) (lf 124809468690480) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 1597587) (lf 8523800679) (lf 675616913140924428) (lf 1597587)) (node (lf 11476983971) (lf 918821194462494750) (lf 6174408736) (lf 11476983971)) (node (lf 12819341497) (lf 7896026217641687826484) (lf 12819341497) (lf 12819341497)) (node (lf 14564368585) (lf 693632414584619022) (lf 14564368585) (lf 14564368585))) (node (node (lf 9887797121270128132100) (lf 3326217) (lf 7305586271203111387150) (lf 9887797121270128132100)) (node (lf 1400995) (lf 112159246712908) (lf 7674674288259443916838) (lf 1400995)) (node (lf 14564270279) (lf 963870383869182006) (lf 14564270279) (lf 14564270279)) (node (lf 1769680) (lf 891795196235792406) (lf 1769680) (lf 1769680))) (node (node (lf 14295408787) (lf 3473719) (lf 8191029990041315360788) (lf 14295408787)) (node (lf 93091568025198314593337380) (lf 1144039658738401380) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 131405666967751) (lf 954875279242330188) (lf 131405666967751) (lf 131405666967751)) (node (lf 132506789404873) (lf 124805575999524) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 120409073868947) (lf 3342685) (lf 7969822184643240591382) (lf 120409073868947)) (node (lf 101717107974297) (lf 981871588239163422) (lf 101717107974297) (lf 101717107974297)) (node (lf 51132995510293) (lf 8855464095949909688410) (lf 51132995510293) (lf 51132995510293)) (node (lf 1958119) (lf 1044959920468590648) (lf 1958119) (lf 1958119)))) (node (node (node (lf 1237127) (lf 66528440295481) (lf 891789696731185164) (lf 1237127)) (node (lf 125906229502117) (lf 86870479274014) (lf 936853181466918944) (lf 125906229502117)) (node (lf 55531042021443) (lf 8486421107193269551156) (lf 55531042021443) (lf 55531042021443)) (node (lf 1126021967331868826) (lf 1022435872199081998) (lf 1126021967331868826) (lf 1126021967331868826))) (node (node (lf 9961593097067841052678) (lf 3293461) (lf 828740400520101902) (lf 9961593097067841052678)) (node (lf 103915460059301) (lf 113258624122958) (lf 108857825738800) (lf 103915460059301)) (node (lf 13758980235) (lf 7600977394952135344186) (lf 13758980235) (lf 13758980235)) (node (lf 130307766132933) (lf 1022408385213284378) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 118209782161559) (lf 3178821) (lf 747678905225494548) (lf 118209782161559)) (node (lf 134702322458773) (lf 1144046255808168048) (lf 134702322458773) (lf 134702322458773)) (node (lf 1712209) (lf 9372026965513663807564) (lf 1712209) (lf 1712209)) (node (lf 909355) (lf 91266109276198) (lf 909355) (lf 909355))) (node (node (lf 34636831121435) (lf 3211625) (lf 7674737329858134196246) (lf 34636831121435)) (node (lf 11584834533905444192282) (lf 9371756731943835041836) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 9002984002601856041108) (lf 1144046255204139120) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507124990160) (lf 1022435875420307518) (lf 132507124990160) (lf 132507124990160)))) (node (node (node (lf 1384583) (lf 8523800687) (lf 1044912086343614476) (lf 1384583)) (node (lf 127005875314855) (lf 1144013270325116980) (lf 999917870841004064) (lf 127005875314855)) (node (lf 8412670172895966150788) (lf 9371909858729212428340) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 69825364418639) (lf 1022418280415428628) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 5436088337) (lf 3359011) (lf 828740400520232974) (lf 5436088337)) (node (lf 16040386703) (lf 1144030862041055239) (lf 936852082760745020) (lf 16040386703)) (node (lf 100344237589254090412032012) (lf 8412670162993851039802) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 65427989127207) (lf 84669039869978) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 3825410069) (lf 3440975) (lf 6051225692985136201750) (lf 3825410069)) (node (lf 93696104703966975552176150) (lf 8855247890182446678046) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14027432137) (lf 9372026966613175435342) (lf 14027432137) (lf 14027432137)) (node (lf 1663147) (lf 101161713991728) (lf 1663147) (lf 1663147))) (node (node (lf 52231030431759) (lf 3473779) (lf 999883785980084250) (lf 52231030431759)) (node (lf 12685107381) (lf 837764096744439852) (lf 12685107381) (lf 12685107381)) (node (lf 119311441748119) (lf 666609717308719116) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007251) (lf 108858295681094) (lf 2007251) (lf 2007251))))) (node (node (node (node (lf 1138821) (lf 7852564565) (lf 639588115048153100) (lf 1138821)) (node (lf 1297054836638023696) (lf 3408255) (lf 882795691481792544) (lf 1297054836638023696)) (node (lf 17114325175) (lf 8855464070661142249516) (lf 17114325175) (lf 17114325175)) (node (lf 1777753) (lf 1022425976460066828) (lf 1777753) (lf 1777753))) (node (node (lf 11476770955) (lf 3227907) (lf 666610813397794830) (lf 11476770955)) (node (lf 12416524453) (lf 1144016568860000314) (lf 8191201135623248773156) (lf 12416524453)) (node (lf 4899528773) (lf 8412634131997808754742) (lf 4899528773) (lf 4899528773)) (node (lf 140202699612319) (lf 1022407285433204758) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 14161240211) (lf 3211569) (lf 936826793993306126) (lf 14161240211)) (node (lf 12148170899) (lf 1080983766262743130) (lf 999913472794525776) (lf 12148170899)) (node (lf 61029271347279) (lf 1080966173204283450) (lf 61029271347279) (lf 61029271347279)) (node (lf 66528037642343) (lf 124809065988128) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 12550660251) (lf 3178841) (lf 999881586956828694) (lf 12550660251)) (node (lf 9076653868811560468630) (lf 9371873817837565493278) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14430134467) (lf 8412697199984778100822) (lf 14430134467) (lf 14430134467)) (node (lf 1957999) (lf 1022420481854636088) (lf 1957999) (lf 1957999)))) (node (node (node (lf 172037) (lf 7986798647) (lf 7674521151578461880332) (lf 172037)) (node (lf 55528894275619) (lf 963857190602063902) (lf 891813885987192864) (lf 55528894275619)) (node (lf 1556664) (lf 819754096281436212) (lf 1556664) (lf 1556664)) (node (lf 52233044189267) (lf 1022407284896333838) (lf 52233044189267) (lf 52233044189267))) (node (node (lf 13758472331) (lf 3260685) (lf 8559964868217642598414) (lf 13758472331)) (node (lf 12550758539) (lf 1144026464598868044) (lf 882806686598234160) (lf 12550758539)) (node (lf 15638012101) (lf 981884782378696758) (lf 15638012101) (lf 15638012101)) (node (lf 811075) (lf 972859989528608790) (lf 811075) (lf 811075))) (node (node (lf 117110136316053) (lf 3277113) (lf 81367081943060) (lf 117110136316053)) (node (lf 101716973740197) (lf 126452897874022) (lf 101716973740197) (lf 101716973740197)) (node (lf 131405666967695) (lf 8855401037858544992332) (lf 131405666967695) (lf 131405666967695)) (node (lf 1080992019110461640) (lf 1022420480512458788) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 12684845205) (lf 3375461) (lf 7010609507207108591638) (lf 12684845205)) (node (lf 12416622745) (lf 9371972897029367824414) (lf 12416622745) (lf 12416622745)) (node (lf 102762974726246480931749908) (lf 9371981937213971415130) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1974385) (lf 1022424880169648188) (lf 1974385) (lf 1974385)))) (node (node (node (lf 139269) (lf 8120901689) (lf 999876089398689804) (lf 139269)) (node (lf 8412526040113556504708) (lf 963864887183458348) (lf 891820483057057824) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 8855364995867386429492) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 51133398294605) (lf 1044959917650018318) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 13892706443) (lf 3227927) (lf 891790796242812942) (lf 13892706443)) (node (lf 130304812884133) (lf 963886877416013908) (lf 127550328897584) (lf 130304812884133)) (node (lf 14698504387) (lf 8855355991966666555450) (lf 14698504387) (lf 14698504387)) (node (lf 128108474179749) (lf 1022418280818081818) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 118209782210711) (lf 3342661) (lf 81370034864148) (lf 118209782210711)) (node (lf 9002839869819446395028) (lf 139647037456504) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 62127843418185) (lf 9371900865823608832078) (lf 62127843418185) (lf 62127843418185)) (node (lf 13355938164704931299370) (lf 1022420480646676518) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 52229017165847) (lf 3342697) (lf 936831192039817238) (lf 52229017165847)) (node (lf 105015911276699) (lf 7896026213243641315372) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232775721031) (lf 137999044861978) (lf 52232775721031) (lf 52232775721031)) (node (lf 958547) (lf 1022431477776384068) (lf 958547) (lf 958547)))) (node (node (node (lf 1384581) (lf 8523604031) (lf 828739303424589836) (lf 1384581)) (node (lf 15503646887) (lf 1035927976698888197) (lf 6789149506826970382372) (lf 15503646887)) (node (lf 56630687948871) (lf 8486529193584326639668) (lf 56630687948871) (lf 56630687948871)) (node (lf 12913288357382309134366) (lf 882786897469407252) (lf 12913288357382309134366) (lf 12913288357382309134366))) (node (node (lf 14026940557) (lf 3195173) (lf 999877188910448654) (lf 14026940557)) (node (lf 130853293572238) (lf 1026938371710943318) (lf 8560172060188781084734) (lf 130853293572238)) (node (lf 114912724082885) (lf 9371900854828492554298) (lf 114912724082885) (lf 114912724082885)) (node (lf 108203214782563297027211302) (lf 124805575901216) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 5973155865) (lf 3211601) (lf 7231817313704694988822) (lf 5973155865)) (node (lf 101717107957911) (lf 819742001653530654) (lf 101717107957911) (lf 101717107957911)) (node (lf 16174948553) (lf 963886876543598676) (lf 16174948553) (lf 16174948553)) (node (lf 925805) (lf 124807320944688) (lf 925805) (lf 925805))) (node (node (lf 105014032031895) (lf 3375481) (lf 84668569747482) (lf 105014032031895)) (node (lf 12685107373) (lf 9371864818334892130348) (lf 12685107373) (lf 12685107373)) (node (lf 135804250415303) (lf 693631315072991244) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023603) (lf 1044959921408114758) (lf 2023603) (lf 2023603))))) (node (node (node (node (lf 1138823) (lf 16443547829) (lf 7305550241306580729868) (lf 1138823)) (node (lf 158331889188880) (lf 3539327) (lf 90166127788064) (lf 158331889188880)) (node (lf 12819325111) (lf 1035922480349102124) (lf 12819325111) (lf 12819325111)) (node (lf 12691900403601495457816) (lf 999876089734742028) (lf 12691900403601495457816) (lf 12691900403601495457816))) (node (node (lf 13624270987) (lf 3416479) (lf 675618011578810382) (lf 13624270987)) (node (lf 1400875) (lf 963882479369502796) (lf 882795693092667428) (lf 1400875)) (node (lf 5436416069) (lf 8855364996966898057270) (lf 5436416069) (lf 5436416069)) (node (lf 140202699514015) (lf 124804636475414) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 46732801155093) (lf 3375413) (lf 8560289127390813863950) (lf 46732801155093)) (node (lf 12550824099) (lf 1144034161046044762) (lf 12550824099) (lf 12550824099)) (node (lf 100949364644900102929465414) (lf 7896134317226884448332) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 66527500738633) (lf 122052435230752) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 12550627467) (lf 3293529) (lf 8191093041535610290198) (lf 12550627467)) (node (lf 66524279136309) (lf 954849990474891294) (lf 66524279136309) (lf 66524279136309)) (node (lf 8043744303020015894674) (lf 1026938370838528086) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7449927759) (lf 972878681226281016) (lf 7449927759) (lf 7449927759)))) (node (node (node (lf 1220741) (lf 17114783927) (lf 7231817308207136849932) (lf 1220741)) (node (lf 88255274378863047984037892) (lf 1026907585385365534) (lf 999900278654697504) (lf 88255274378863047984037892)) (node (lf 13356277955) (lf 7822257255745224917044) (lf 13356277955) (lf 13356277955)) (node (lf 12765570287955625001034) (lf 828740403405979662) (lf 12765570287955625001034) (lf 12765570287955625001034))) (node (node (lf 112711552868493) (lf 3211535) (lf 7010456380421731205134) (lf 112711552868493)) (node (lf 24741897609229) (lf 981897977390645326) (lf 1044936275599491120) (lf 24741897609229)) (node (lf 1663051) (lf 1026920778652483638) (lf 1663051) (lf 1663051)) (node (lf 1859779) (lf 137998776369174) (lf 1859779) (lf 1859779))) (node (node (lf 47830836387863) (lf 3391803) (lf 936830091722489876) (lf 47830836387863)) (node (lf 99517816152213) (lf 1144040758250029158) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609439662223) (lf 981896877006602316) (lf 122609439662223) (lf 122609439662223)) (node (lf 1080992019110232232) (lf 891802892817186852) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 10335977612) (lf 3506533) (lf 7305766419586253045782) (lf 10335977612)) (node (lf 34638710399019) (lf 1080950780041494558) (lf 34638710399019) (lf 34638710399019)) (node (lf 117112149942421) (lf 8855473108646722584676) (lf 117112149942421) (lf 117112149942421)) (node (lf 7584161841) (lf 972880880249536572) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 335889) (lf 2056411) (lf 738667310877016076) (lf 335889)) (node (lf 10847144904496058220550) (lf 94567060668460) (lf 999906875724562464) (lf 10847144904496058220550)) (node (lf 125908377182403) (lf 8043735278220454035508) (lf 125908377182403) (lf 125908377182403)) (node (lf 1567303803656110156) (lf 81370504495124) (lf 1567303803656110156) (lf 1567303803656110156))) (node (node (lf 1140973581) (lf 3490079) (lf 1044913185855111182) (lf 1140973581)) (node (lf 1062952877763674276) (lf 1026937272333533268) (lf 7969876246530466807864) (lf 1062952877763674276)) (node (lf 51132458688581) (lf 8043708259921224646714) (lf 51132458688581) (lf 51132458688581)) (node (lf 9003074085041039229092) (lf 1022421579353014298) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 7896026205551489900678) (lf 3260743) (lf 882786896999645204) (lf 7896026205551489900678)) (node (lf 34638441930791) (lf 8855211861385427648542) (lf 34638441930791) (lf 34638441930791)) (node (lf 12396716465226540187664) (lf 9371909873022863589454) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1941707) (lf 891803992328814630) (lf 1941707) (lf 1941707))) (node (node (lf 17044242358287) (lf 3457387) (lf 8560289131788860375062) (lf 17044242358287)) (node (lf 9224227824150619963546) (lf 8855256905078282829868) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 65427317907527) (lf 16845135920) (lf 65427317907527) (lf 65427317907527)) (node (lf 974899) (lf 124807723843652) (lf 974899) (lf 974899)))) (node (node (node (lf 1646737) (lf 140203773386943) (lf 7969876222341210996748) (lf 1646737)) (node (lf 3288670247) (lf 100064618807350) (lf 936838887815643172) (lf 3288670247)) (node (lf 98531217821735768226848774) (lf 9371981916323250487348) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 14967070879) (lf 1022431474555158548) (lf 14967070879) (lf 14967070879))) (node (node (lf 1812111379) (lf 3326245) (lf 7674692289463813898254) (lf 1812111379)) (node (lf 1369121227708629008) (lf 1035945571099918422) (lf 8191291221909447508030) (lf 1369121227708629008)) (node (lf 114912724033677) (lf 963872582892437562) (lf 114912724033677) (lf 114912724033677)) (node (lf 135805324288199) (lf 15234105376) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 12416393365) (lf 3342673) (lf 8191048005539336503318) (lf 12416393365)) (node (lf 101717107859607) (lf 8855274911780210950174) (lf 101717107859607) (lf 101717107859607)) (node (lf 5839167571) (lf 981901275053113428) (lf 5839167571) (lf 5839167571)) (node (lf 7315693645) (lf 124807857881136) (lf 7315693645) (lf 7315693645))) (node (node (lf 122608365592731) (lf 3473785) (lf 7674692296060883664922) (lf 122608365592731)) (node (lf 12685058221) (lf 8043735273822407524396) (lf 12685058221) (lf 12685058221)) (node (lf 122609976631447) (lf 738667311346778124) (lf 122609976631447) (lf 122609976631447)) (node (lf 1859795) (lf 124809066020952) (lf 1859795) (lf 1859795)))))) (node (node (node (node (node (lf 90119) (lf 991349) (lf 138003608223836) (lf 90119)) (node (lf 855771350710796430) (lf 3416479) (lf 891797394789285914) (lf 855771350710796430)) (node (lf 69823216672799) (lf 963864886311043116) (lf 69823216672799) (lf 69823216672799)) (node (lf 135804116066455) (lf 828739303894351884) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 1138699) (lf 9408965512754617893054) (lf 8560226075896518934540) (lf 1138699)) (node (lf 7046766629) (lf 927843786745823290) (lf 7674674287159932289060) (lf 7046766629)) (node (lf 127008023109831) (lf 7822257256844736544822) (lf 127008023109831) (lf 127008023109831)) (node (lf 14966972575) (lf 1044916484390543380) (lf 14966972575) (lf 14966972575))) (node (node (lf 10403094675) (lf 3309863) (lf 855762000700489742) (lf 10403094675)) (node (lf 3691421747) (lf 117656804851798) (lf 8560226106682844512324) (lf 3691421747)) (node (lf 8707800064226900869260) (lf 9371927876426256826426) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8781695141208057757862) (lf 107758783856672) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 50029859659795) (lf 3490133) (lf 846759197344530454) (lf 50029859659795)) (node (lf 135802505322647) (lf 8043699237328807100446) (lf 135802505322647) (lf 135802505322647)) (node (lf 6107586627) (lf 9371972926716181774420) (lf 6107586627) (lf 6107586627)) (node (lf 16175177957) (lf 15234465840) (lf 16175177957) (lf 16175177957)))) (node (node (node (lf 1335435) (lf 8121147495) (lf 6051198665889813790732) (lf 1335435)) (node (lf 11208532131) (lf 837756401035460638) (lf 104457765781536) (lf 11208532131)) (node (lf 17114325175) (lf 6863008549512073887796) (lf 17114325175) (lf 17114325175)) (node (lf 119311441764505) (lf 1022398488803180558) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 9887652990688889487364) (lf 3227913) (lf 6936651389728249266190) (lf 9887652990688889487364)) (node (lf 11611234467) (lf 1035940071326973957) (lf 999889283538714660) (lf 11611234467)) (node (lf 7047159881) (lf 9371900852629469298742) (lf 7047159881) (lf 7047159881)) (node (lf 1818840) (lf 855766399216762902) (lf 1818840) (lf 1818840))) (node (node (lf 10182981059645284720644) (lf 3359031) (lf 7305586274501646270484) (lf 10182981059645284720644)) (node (lf 33538930286613) (lf 125353252028516) (lf 33538930286613) (lf 33538930286613)) (node (lf 122609573945547) (lf 8412670172889455689804) (lf 122609573945547) (lf 122609573945547)) (node (lf 108807751488355205487591464) (lf 747687704741068836) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 102815008776331) (lf 3473755) (lf 999881586956959766) (lf 102815008776331)) (node (lf 11511308765289616048152) (lf 9371909846634584522782) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 51133264076869) (lf 9372026971011221946454) (lf 51133264076869) (lf 51133264076869)) (node (lf 1974511) (lf 999900278990553144) (lf 1974511) (lf 1974511)))) (node (node (node (lf 319495) (lf 8121147497) (lf 828739301008474124) (lf 319495)) (node (lf 125906229436579) (lf 1080950781048127518) (lf 103360267517984) (lf 125906229436579)) (node (lf 8338874188302428700867) (lf 837768494790950964) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 122610245066907) (lf 891790798189281294) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 9961376916589078724614) (lf 3195157) (lf 8191048001141289992206) (lf 9961376916589078724614)) (node (lf 90673421238059478307651620) (lf 1035941173053407310) (lf 936856480001851440) (lf 90673421238059478307651620)) (node (lf 13893214411) (lf 1080963974181027894) (lf 13893214411) (lf 13893214411)) (node (lf 107598678076773038304280644) (lf 124804904779802) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 84023517546408279848181766) (lf 3350935) (lf 6936714443421567451156) (lf 84023517546408279848181766)) (node (lf 134702591025317) (lf 1144046255204073477) (lf 134702591025317) (lf 134702591025317)) (node (lf 8781650092566125297806) (lf 1035940072535146572) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 892971) (lf 1022439172210409508) (lf 892971) (lf 892971))) (node (node (lf 1302559) (lf 3457383) (lf 882787996511272982) (lf 1302559)) (node (lf 11584834534455804051482) (lf 8043591158634331406380) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1098997070630109380) (lf 1080990362460094566) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1085498367919587536) (lf 882809987213590590) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 79791760605869320014184452) (lf 761917) (lf 936825693676109836) (lf 79791760605869320014184452)) (node (lf 100616656707747) (lf 98964972961844) (lf 114355383959584) (lf 100616656707747)) (node (lf 7822338331541218279556) (lf 9371900851529957670964) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 69825364451407) (lf 81370504626196) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 3288473613) (lf 3277089) (lf 8560027918612425900046) (lf 3288473613)) (node (lf 11476983951) (lf 116557293224020) (lf 855787289467928636) (lf 11476983951)) (node (lf 51132727140365) (lf 9371873833230728282170) (lf 51132727140365) (lf 51132727140365)) (node (lf 65428391796839) (lf 936833391532834842) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 3825410071) (lf 3457357) (lf 8560226080294565445652) (lf 3825410071)) (node (lf 65425170161703) (lf 7822230222052832739358) (lf 65425170161703) (lf 65425170161703)) (node (lf 16174948559) (lf 1035941172046774350) (lf 16174948559) (lf 16174948559)) (node (lf 1859787) (lf 124805710577702) (lf 1859787) (lf 1859787))) (node (node (lf 34636696838159) (lf 3359091) (lf 891797393312579610) (lf 34636696838159)) (node (lf 4094124085) (lf 8043618180232095678508) (lf 4094124085) (lf 4094124085)) (node (lf 103367511432038389123694614) (lf 138004279394403) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023669) (lf 1022431477910601798) (lf 2023669) (lf 2023669))))) (node (node (node (node (lf 548875) (lf 958565) (lf 1044959923018727518) (lf 548875)) (node (lf 999903581552427150) (lf 3539325) (lf 828752495148040224) (lf 999903581552427150)) (node (lf 17114325179) (lf 981879284820557868) (lf 17114325179) (lf 17114325179)) (node (lf 9076770979996205891734) (lf 882782499422896140) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 1812062219) (lf 991345) (lf 5682263785514463297550) (lf 1812062219)) (node (lf 11342766245) (lf 1080966174210916410) (lf 7674692301558441803812) (lf 11342766245)) (node (lf 8486466157489772093574) (lf 837769594302578742) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 122610245099679) (lf 82470016122902) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 12013723795) (lf 3457325) (lf 882783598464761870) (lf 12013723795)) (node (lf 12282405043) (lf 1035947767908483077) (lf 1044942872669552708) (lf 12282405043)) (node (lf 1695823) (lf 8855473085556978401338) (lf 1695823) (lf 1695823)) (node (lf 62129454243941) (lf 114355853721632) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 50031738707979) (lf 3424599) (lf 936831191234117654) (lf 50031738707979)) (node (lf 9076653869361651925142) (lf 8043708244528061857822) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14295916739) (lf 1080980466855444564) (lf 14295916739) (lf 14295916739)) (node (lf 15906676909) (lf 127550328954928) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 1597603) (lf 8523800663) (lf 7010438364923710062604) (lf 1597603)) (node (lf 12013854883) (lf 927828393583034398) (lf 122052099309600) (lf 12013854883)) (node (lf 12752224440) (lf 8043600170231632674868) (lf 12752224440) (lf 12752224440)) (node (lf 14564368537) (lf 78071969611790) (lf 14564368537) (lf 14564368537))) (node (node (lf 9887797121270329483268) (lf 3178765) (lf 7674521152677973508110) (lf 9887797121270329483268)) (node (lf 1532075) (lf 1144026463994478597) (lf 8560118003799113007142) (lf 1532075)) (node (lf 15638012103) (lf 9371909859828724056118) (lf 15638012103) (lf 15638012103)) (node (lf 1859683) (lf 1022425977131155478) (lf 1859683) (lf 1859683))) (node (node (lf 117110136283283) (lf 3522871) (lf 693635708623208468) (lf 117110136283283)) (node (lf 93091568025198314593337364) (lf 1080990361923141637) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 114912858267791) (lf 9371900864724097204300) (lf 114912858267791) (lf 114912858267791)) (node (lf 132506789404841) (lf 828752498033885220) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 120409073868939) (lf 3244383) (lf 828744800982728726) (lf 120409073868939)) (node (lf 12416639145) (lf 9371927861033094037534) (lf 12416639145) (lf 12416639145)) (node (lf 102762974726248130400632900) (lf 1026940569861783642) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114718415) (lf 855787289937690684) (lf 17114718415) (lf 17114718415)))) (node (node (node (lf 1368199) (lf 8121131097) (lf 936825693675978764) (lf 1368199)) (node (lf 6641602578041397330052) (lf 1144001175697211422) (lf 104459779162144) (lf 6641602578041397330052)) (node (lf 55530505183301) (lf 918833288083767348) (lf 55530505183301) (lf 55530505183301)) (node (lf 1126021967331803290) (lf 78071970103310) (lf 1126021967331803290) (lf 1126021967331803290))) (node (node (lf 9731956875) (lf 3326229) (lf 846754799298019342) (lf 9731956875)) (node (lf 95119232770189) (lf 113258758340686) (lf 1044943972181000240) (lf 95119232770189)) (node (lf 13893198019) (lf 7896125300132025040954) (lf 13893198019) (lf 13893198019)) (node (lf 130307766132901) (lf 84669039509530) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 100615985488019) (lf 3195205) (lf 828743699055116308) (lf 100615985488019)) (node (lf 6936804533563976614036) (lf 139646433427461) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 44535523156041) (lf 1144026463994839116) (lf 44535523156041) (lf 44535523156041)) (node (lf 811083) (lf 124805710217254) (lf 811083) (lf 811083))) (node (node (lf 52229017165851) (lf 3228009) (lf 7969885235038023893014) (lf 52229017165851)) (node (lf 105016045559963) (lf 6863008545114027376684) (lf 105016045559963) (lf 105016045559963)) (node (lf 1098995421161226388) (lf 137998105337868) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 132507124957392) (lf 1044959920871243838) (lf 132507124957392) (lf 132507124957392)))) (node (node (node (lf 1646727) (lf 8523800639) (lf 7231952416195958210572) (lf 1646727)) (node (lf 12282290339) (lf 1144013269854748679) (lf 122052099670048) (lf 12282290339)) (node (lf 8412670172896167501956) (lf 8855419039062914973748) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 52232641437727) (lf 846758100450377748) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 5436219409) (lf 3424547) (lf 855761998687109134) (lf 5436219409)) (node (lf 16040583311) (lf 1144030862645379156) (lf 8560226102284798001212) (lf 16040583311)) (node (lf 100344827939109294114947084) (lf 8486457139288823463994) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 57731273252903) (lf 1044919782925426714) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5972893717) (lf 3457359) (lf 693636809208578070) (lf 5972893717)) (node (lf 93696104730988573316399126) (lf 810734802398773278) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16174948557) (lf 1144027563506466894) (lf 16174948557) (lf 16174948557)) (node (lf 9224444023323630321834) (lf 124806918242352) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 86441664369572614550798358) (lf 3506547) (lf 1044919782924877850) (lf 86441664369572614550798358)) (node (lf 12685107373) (lf 9371783753541599313964) (lf 12685107373) (lf 12685107373)) (node (lf 122610110881991) (lf 1022398488668962828) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007219) (lf 124807858061382) (lf 2007219) (lf 2007219))))) (node (node (node (node (lf 1204357) (lf 7852564533) (lf 639588116121894924) (lf 1204357)) (node (lf 158331889238040) (lf 3441023) (lf 891802890870751264) (lf 158331889238040)) (node (lf 1564831) (lf 1026915281094344748) (lf 1564831) (lf 1564831)) (node (lf 66526426882133) (lf 972854491970469900) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 13624254603) (lf 3260675) (lf 7305577264003856629774) (lf 13624254603)) (node (lf 15637749925) (lf 1144016568994218042) (lf 8560136017098110894116) (lf 15637749925)) (node (lf 5436416071) (lf 918834387595395126) (lf 5436416071) (lf 5436416071)) (node (lf 140202699579599) (lf 747680008159674390) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 7748434236364146507923) (lf 3244337) (lf 8560226076996030562318) (lf 7748434236364146507923)) (node (lf 12550856883) (lf 1080983766396960858) (lf 1044949469739319376) (lf 12550856883)) (node (lf 52232238784527) (lf 9372026955618059157562) (lf 52232238784527) (lf 52232238784527)) (node (lf 66528037642341) (lf 6644531232) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14698143899) (lf 3211609) (lf 1044917583901622294) (lf 14698143899)) (node (lf 1515577) (lf 7896161313535881281566) (lf 1515577) (lf 1515577)) (node (lf 14430134419) (lf 8855419057754612645974) (lf 14430134419) (lf 14430134419)) (node (lf 8523751535) (lf 882806688678707256) (lf 8523751535) (lf 8523751535)))) (node (node (node (lf 303109) (lf 7986667575) (lf 675616916093714444) (lf 303109)) (node (lf 29140078370853) (lf 963857190736281630) (lf 936849882931986464) (lf 29140078370853)) (node (lf 1540280) (lf 9371765743541136310324) (lf 1540280) (lf 1540280)) (node (lf 52233044189211) (lf 747675610113163278) (lf 52233044189211) (lf 52233044189211))) (node (node (lf 112711552835723) (lf 3293453) (lf 693632410088325134) (lf 112711552835723)) (node (lf 1417261) (lf 954876379626373198) (lf 891813885987192880) (lf 1417261)) (node (lf 14564335817) (lf 9371927874227233570870) (lf 14564335817) (lf 14564335817)) (node (lf 811043) (lf 1022435872735952918) (lf 811043) (lf 811043))) (node (node (lf 14295670933) (lf 3309881) (lf 828743699054985236) (lf 14295670933)) (node (lf 101716973740181) (lf 1144040757645852677) (lf 101716973740181) (lf 101716973740181)) (node (lf 122609439695047) (lf 963882478497087564) (lf 122609439695047) (lf 122609439695047)) (node (lf 1080992019110461608) (lf 855774095798157348) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 12684845197) (lf 3391845) (lf 7674692293861860409366) (lf 12684845197)) (node (lf 833265998702641304) (lf 8855473070163815612446) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 102762974726248130400518164) (lf 1080983765390327898) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129856913489) (lf 891816086956720188) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 335877) (lf 66527500640313) (lf 1044912086343483404) (lf 335877)) (node (lf 8412526040113757855876) (lf 1035922479140667397) (lf 936856480001851424) (lf 8412526040113757855876)) (node (lf 97926681115941660810297348) (lf 927840487338524724) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6241869909) (lf 675621314609987604) (lf 6241869909) (lf 6241869909))) (node (node (lf 13892837519) (lf 3277079) (lf 936826793187606542) (lf 13892837519)) (node (lf 130303739076749) (lf 963886877550231636) (lf 1044957166320730160) (lf 130303739076749)) (node (lf 14698504331) (lf 918836586618650682) (lf 14698504331) (lf 14698504331)) (node (lf 130307497435301) (lf 846761398985261082) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 6715326495144419672198) (lf 3162439) (lf 1044916484390125588) (lf 6715326495144419672198)) (node (lf 9002857884217955877012) (lf 6641602572536254922782) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12396716465226540220488) (lf 8043744299713359953998) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1958125) (lf 855775195309785126) (lf 1958125) (lf 1958125))) (node (node (lf 34636831121423) (lf 3359083) (lf 8560226081394077073430) (lf 34636831121423)) (node (lf 105015911211163) (lf 8043600165833586163756) (lf 105015911211163) (lf 105015911211163)) (node (lf 65427317923927) (lf 16845135904) (lf 65427317923927) (lf 65427317923927)) (node (lf 958515) (lf 972885278296047684) (lf 958515) (lf 958515)))) (node (node (node (lf 1646725) (lf 14093884494345342271550) (lf 8560117989505461846028) (lf 1646725)) (node (lf 8486322021408760414342) (lf 1035927978913873974) (lf 828752495148138532) (lf 8486322021408760414342)) (node (lf 98530627489893313900199942) (lf 1026919679140855860) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 14967070935) (lf 1022424877485293588) (lf 14967070935) (lf 14967070935))) (node (node (lf 114358941237388) (lf 3227941) (lf 1044913185855242254) (lf 114358941237388)) (node (lf 130854635782286) (lf 1026938371845161046) (lf 8191246185913173721150) (lf 130854635782286)) (node (lf 114912724082829) (lf 8043744288718243676218) (lf 114912724082829) (lf 114912724082829)) (node (lf 135805726957799) (lf 91266109194272) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 10268893333) (lf 3244369) (lf 7305604289999667413014) (lf 10268893333)) (node (lf 105015777091751) (lf 9371765731446508404766) (lf 105015777091751) (lf 105015777091751)) (node (lf 16174948497) (lf 9371909876321398472788) (lf 16174948497) (lf 16174948497)) (node (lf 7584194637) (lf 107758783856688) (lf 7584194637) (lf 7584194637))) (node (node (lf 122606218076311) (lf 3408249) (lf 999883785980215322) (lf 122606218076311)) (node (lf 12685058221) (lf 8412643133699505373228) (lf 12685058221) (lf 12685058221)) (node (lf 119311441649815) (lf 1022401787203895308) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056419) (lf 114355853819984) (lf 2056419) (lf 2056419))))) (node (node (node (node (lf 1204359) (lf 16443416757) (lf 7674485122781442850828) (lf 1204359)) (node (lf 2617548835) (lf 126452897726469) (lf 999889283538255904) (lf 2617548835)) (node (lf 105015911309471) (lf 9371981911925203976236) (lf 105015911309471) (lf 105015911309471)) (node (lf 12691900403601495359512) (lf 1022439170599796748) (lf 12691900403601495359512) (lf 12691900403601495359512))) (node (node (lf 11476885643) (lf 3514795) (lf 6051207674188580175886) (lf 11476885643)) (node (lf 3959791659) (lf 963882479503720524) (lf 8191237164420267802660) (lf 3959791659)) (node (lf 5973286981) (lf 927841586850152502) (lf 5973286981) (lf 5973286981)) (node (lf 9371950412022486253726) (lf 828744801452490774) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 10182836929063844724740) (lf 3391797) (lf 5682272796012252938260) (lf 10182836929063844724740)) (node (lf 12550824083) (lf 1144034161180262490) (lf 12550824083) (lf 12550824083)) (node (lf 100949364644900102929465358) (lf 927853681478058060) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 66527500738601) (lf 124809468690464) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14698111115) (lf 3342681) (lf 7305658333195195957270) (lf 14698111115)) (node (lf 66524279119897) (lf 9371900839435329765406) (lf 66524279119897) (lf 66524279119897)) (node (lf 1744981) (lf 9371972927815693402198) (lf 1744981) (lf 1744981)) (node (lf 8523735119) (lf 1022435875017654328) (lf 8523735119) (lf 8523735119)))) (node (node (node (lf 1351813) (lf 16577781975) (lf 7674539165976971395084) (lf 1351813)) (node (lf 88255274414891845003001860) (lf 1035914782559158277) (lf 1044936275599491104) (lf 88255274414891845003001860)) (node (lf 13624713411) (lf 7896044232040197341236) (lf 13624713411) (lf 13624713411)) (node (lf 12765570287955625000986) (lf 846754801915494414) (lf 12765570287955625000986) (lf 12765570287955625000986))) (node (node (lf 13758734477) (lf 3244303) (lf 7231817309306648477710) (lf 13758734477)) (node (lf 33538393350181) (lf 981897977524863054) (lf 936852081955274800) (lf 33538393350181)) (node (lf 5302231115) (lf 9371972910223507357750) (lf 5302231115) (lf 5302231115)) (node (lf 1859747) (lf 999881587292880918) (lf 1859747) (lf 1859747))) (node (node (lf 47832447049751) (lf 3440955) (lf 81370034733076) (lf 47832447049751)) (node (lf 103916265447589) (lf 131949449314309) (lf 103916265447589) (lf 103916265447589)) (node (lf 131406606491791) (lf 9371927886321861476428) (lf 131406606491791) (lf 131406606491791)) (node (lf 1080992018976014504) (lf 1022425978070679588) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 12617728148) (lf 3539301) (lf 855766398747000854) (lf 12617728148)) (node (lf 34638710399003) (lf 9372026940224896368670) (lf 34638710399003) (lf 34638710399003)) (node (lf 134704738771141) (lf 9371981942711529554020) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129454063665) (lf 103360737542204) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 598033) (lf 2056379) (lf 8191093036038052151308) (lf 598033)) (node (lf 88859811120682653817520134) (lf 1144008872278605868) (lf 1044942872669356064) (lf 88859811120682653817520134)) (node (lf 117111747322053) (lf 8412670159695316156468) (lf 117111747322053) (lf 117111747322053)) (node (lf 1826911) (lf 124804502126612) (lf 1826911) (lf 1826911))) (node (node (lf 2214731791) (lf 3522847) (lf 738668407435853838) (lf 2214731791)) (node (lf 1062944631225090188) (lf 1035944469373550597) (lf 882806688208945208) (lf 1062944631225090188)) (node (lf 42336231399437) (lf 8412643141396086767674) (lf 42336231399437) (lf 42336231399437)) (node (lf 8707908163813707907236) (lf 882790196004290586) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 7896026205551422750854) (lf 3293511) (lf 7969885233938512265236) (lf 7896026205551422750854)) (node (lf 65425170178103) (lf 774706005379743774) (lf 65425170178103) (lf 65425170178103)) (node (lf 12396716465226405969936) (lf 981897976518230094) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1941675) (lf 1022425978204897318) (lf 1941675) (lf 1941675))) (node (node (lf 34636696870935) (lf 3506539) (lf 84665616826394) (lf 34636696870935)) (node (lf 9224218816401005428890) (lf 819749698234925100) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 52232641372183) (lf 138001326563388) (lf 52232641372183) (lf 52232641372183)) (node (lf 811091) (lf 999906876060319812) (lf 811091) (lf 811091)))) (node (node (node (lf 1384601) (lf 1148555360443678942) (lf 882782498953134092) (lf 1384601)) (node (lf 3825541159) (lf 1144014369836744758) (lf 90166127886372) (lf 3825541159)) (node (lf 98531217821735768159698950) (lf 1080962874669400116) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 14967038159) (lf 972858890016981012) (lf 14967038159) (lf 14967038159))) (node (node (lf 3422724115) (lf 3162407) (lf 846754801445732366) (lf 3422724115)) (node (lf 1369155862660481040) (lf 1080981567239487574) (lf 8560226103384309628990) (lf 1369155862660481040)) (node (lf 130306155323533) (lf 9371909862027747311674) (lf 130306155323533) (lf 130306155323533)) (node (lf 135805324288167) (lf 101161713991712) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 14563877013) (lf 3375445) (lf 8559982887014198624278) (lf 14563877013)) (node (lf 135802102669463) (lf 837756400163045406) (lf 135802102669463) (lf 135802102669463)) (node (lf 6107603027) (lf 9371927890719907987540) (lf 6107603027) (lf 6107603027)) (node (lf 7315693613) (lf 124808529051696) (lf 7315693613) (lf 7315693613))) (node (node (lf 105014031999119) (lf 3187075) (lf 7305766421785276301338) (lf 105014031999119)) (node (lf 1564735) (lf 954857687056285740) (lf 1564735) (lf 1564735)) (node (lf 118211661586583) (lf 1022407284762116108) (lf 118211661586583) (lf 118211661586583)) (node (lf 1859763) (lf 1044953867785887832) (lf 1859763) (lf 1859763)))))) (node (node (node (node (node (lf 155655) (lf 8121131109) (lf 127550328954972) (lf 155655)) (node (lf 999886538786652302) (lf 3441021) (lf 8560226083593100328986) (lf 999886538786652302)) (node (lf 12819325111) (lf 9371909854331165917228) (lf 12819325111) (lf 12819325111)) (node (lf 9076798002144061571270) (lf 1022418279878557708) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 1006739467) (lf 1040505) (lf 8560262104693537964044) (lf 1006739467)) (node (lf 3825606697) (lf 927843786880041018) (lf 7969822192339821985828) (lf 3825606697)) (node (lf 7896134315035445444742) (lf 8043618185729653817398) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 17114587295) (lf 1044959918052671508) (lf 17114587295) (lf 17114587295))) (node (node (lf 12013707411) (lf 3326247) (lf 8191210130727875624974) (lf 12013707411)) (node (lf 3959857203) (lf 1144031962022789206) (lf 972885277826285636) (lf 3959857203)) (node (lf 1062963875027697804) (lf 8486529196882861523002) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 9076843046387410583718) (lf 124807723647008) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 50029859659787) (lf 3539285) (lf 855766396733489174) (lf 50029859659787)) (node (lf 135801968320663) (lf 918821193455861790) (lf 135801968320663) (lf 135801968320663)) (node (lf 6107586579) (lf 8855473099850629562452) (lf 6107586579) (lf 6107586579)) (node (lf 16175177933) (lf 16845078576) (lf 16175177933) (lf 16175177933)))) (node (node (node (lf 1597579) (lf 8121147479) (lf 7231790286609372577804) (lf 1597579)) (node (lf 11476967587) (lf 837756401169678366) (lf 107756703318048) (lf 11476967587)) (node (lf 140200551833759) (lf 7600878312461798129716) (lf 140200551833759) (lf 140200551833759)) (node (lf 14564384969) (lf 675618016075104270) (lf 14564384969) (lf 14564384969))) (node (node (lf 9887797105876965343236) (lf 3260681) (lf 7010438366023221690382) (lf 9887797105876965343236)) (node (lf 12550774955) (lf 1035940073541779532) (lf 828753594659766310) (lf 12550774955)) (node (lf 13490512069) (lf 8412679167994082541622) (lf 13490512069) (lf 13490512069)) (node (lf 1818832) (lf 882787996981035030) (lf 1818832) (lf 1818832))) (node (node (lf 10268876947) (lf 3408183) (lf 7674521155976508391444) (lf 10268876947)) (node (lf 31339638464533) (lf 125353386246244) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912858300559) (lf 8486457149184428113996) (lf 114912858300559) (lf 114912858300559)) (node (lf 132506789404901) (lf 1022408385884373028) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 120407194820747) (lf 3490139) (lf 1044917583901753366) (lf 120407194820747)) (node (lf 12416639157) (lf 8486484145493424947230) (lf 12416639157) (lf 12416639157)) (node (lf 51133264076821) (lf 1144031961552978006) (lf 51133264076821) (lf 51133264076821)) (node (lf 17114718439) (lf 1022439173552586808) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 581639) (lf 8121147481) (lf 855760899175350284) (lf 581639)) (node (lf 99517413531813) (lf 86870345056286) (lf 999902477677985824) (lf 99517413531813)) (node (lf 1613893) (lf 9371783757939645825076) (lf 1613893) (lf 1613893)) (node (lf 122610245001371) (lf 1022425976594284558) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 81605370651179753903570950) (lf 3227925) (lf 738668406630514702) (lf 81605370651179753903570950)) (node (lf 90673421238059478307651596) (lf 1080977169192976462) (lf 107758314094640) (lf 90673421238059478307651596)) (node (lf 13758980291) (lf 9372026953419035902006) (lf 13758980291) (lf 13758980291)) (node (lf 107598678076773038304280612) (lf 738675007928172570) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 100615985504407) (lf 3547567) (lf 7231862348601457147924) (lf 100615985504407)) (node (lf 134702591025301) (lf 1144046255673950320) (lf 134702591025301) (lf 134702591025301)) (node (lf 8781650092566125265038) (lf 9371981929517390020684) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 909411) (lf 1044925280483565604) (lf 909411) (lf 909411))) (node (node (lf 18144022454295) (lf 3506535) (lf 8191237156723686408214) (lf 18144022454295)) (node (lf 11584834534455803985946) (lf 8855247897879028072492) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 972894631594852500) (lf 9372026979807314968678) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 132507124990184) (lf 1022424880303865918) (lf 132507124990184) (lf 132507124990184)))) (node (node (node (lf 1187975) (lf 1711431637323710524) (lf 76971988353036) (lf 1187975)) (node (lf 12282306727) (lf 98965107179572) (lf 1044949469739221024) (lf 12282306727)) (node (lf 8412634141899923931268) (lf 8043744285419708792884) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 52232909873183) (lf 124804502257684) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 5435957261) (lf 3293473) (lf 7010510423617259749390) (lf 5435957261)) (node (lf 12819193999) (lf 1144030862041055237) (lf 882808887232200764) (lf 12819193999)) (node (lf 51132458639373) (lf 7896161328929044070458) (lf 51132458639373) (lf 51132458639373)) (node (lf 61029942616103) (lf 1022431474957811738) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 5972893719) (lf 3490125) (lf 1044916484390486036) (lf 5972893719)) (node (lf 93696104730989123407855654) (lf 7896017198347805163550) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14027448465) (lf 9371981930616901648462) (lf 14027448465) (lf 14027448465)) (node (lf 1859755) (lf 1044926379995193382) (lf 1859755) (lf 1859755))) (node (node (lf 52228882882575) (lf 3391859) (lf 936833390257373210) (lf 52228882882575)) (node (lf 4094124077) (lf 8412553061706957799468) (lf 4094124077) (lf 4094124077)) (node (lf 122610110882003) (lf 639588119544446988) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056437) (lf 972886377807675462) (lf 2056437) (lf 2056437))))) (node (node (node (node (lf 286739) (lf 958549) (lf 5534662810227242549260) (lf 286739)) (node (lf 8191210140077751713934) (lf 3359103) (lf 846766893925957664) (lf 8191210140077751713934)) (node (lf 1564855) (lf 9371927868729675431980) (lf 1564855) (lf 1564855)) (node (lf 9076798002144061472918) (lf 1022424876948422668) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 9597722763) (lf 3162371) (lf 666610812324053006) (lf 9597722763)) (node (lf 12416524455) (lf 102263507845178) (lf 7969840206738331500580) (lf 12416524455)) (node (lf 8486466157489704943750) (lf 9371783759039157452854) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 140202699612367) (lf 124804636344342) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 14161207443) (lf 3522861) (lf 8191237152325639897102) (lf 14161207443)) (node (lf 12550840499) (lf 1035947769988956250) (lf 936857580318883910) (lf 12550840499)) (node (lf 52232238784583) (lf 1035930176930496570) (lf 52232238784583) (lf 52232238784583)) (node (lf 66527500755045) (lf 124808529051680) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10671579283) (lf 3473751) (lf 972859988789952534) (lf 10671579283)) (node (lf 9076626847213796245654) (lf 8855364983772758523934) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14295916691) (lf 9372026969911710318676) (lf 14295916691) (lf 14295916691)) (node (lf 15906480301) (lf 127558583386160) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 7158066364012550996100) (lf 8523800631) (lf 7231799293808627335180) (lf 7158066364012550996100)) (node (lf 8338730055520019054755) (lf 927828393717252126) (lf 127550328537120) (lf 8338730055520019054755)) (node (lf 12752224440) (lf 8486322028001467220020) (lf 12752224440) (lf 12752224440)) (node (lf 977398781112287384) (lf 124804099473422) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 9731940491) (lf 3195149) (lf 675618015605342222) (lf 9731940491)) (node (lf 1400971) (lf 1144026464464650316) (lf 7305766428382346068006) (lf 1400971)) (node (lf 14027399365) (lf 8412697182392592056374) (lf 14027399365) (lf 14027399365)) (node (lf 827491) (lf 936831192509579286) (lf 827491) (lf 827491))) (node (node (lf 12147957909) (lf 3211577) (lf 7305604288900155785236) (lf 12147957909)) (node (lf 93091568025196665124454420) (lf 1080990363466727526) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 131406606508239) (lf 8043744298613848326220) (lf 131406606508239) (lf 131406606508239)) (node (lf 132506789388489) (lf 1022418281489170468) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 8043618172539877081226) (lf 3318163) (lf 8191183113528157863958) (lf 8043618172539877081226)) (node (lf 12416639129) (lf 8486529181489698734110) (lf 12416639129) (lf 12416639129)) (node (lf 102762974726248130400632852) (lf 9371972930014716657754) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2089199) (lf 1022421581634715708) (lf 2089199) (lf 2089199)))) (node (node (node (lf 1630343) (lf 8121032793) (lf 972854491231813644) (lf 1630343)) (node (lf 8412490009117514285188) (lf 1144001175831429150) (lf 999903577189629984) (lf 8412490009117514285188)) (node (lf 55531042054213) (lf 9371864822732938641460) (lf 55531042054213) (lf 55531042054213)) (node (lf 1126020317460381850) (lf 999877189246369806) (lf 1126020317460381850) (lf 1126020317460381850))) (node (node (lf 13892722831) (lf 3162391) (lf 855761998686978062) (lf 13892722831)) (node (lf 103915460059277) (lf 1144027563976278094) (lf 114355383959600) (lf 103915460059277)) (node (lf 14698537163) (lf 8043699252721969889338) (lf 14698537163) (lf 14698537163)) (node (lf 134705812644037) (lf 124804904910874) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 118208171532435) (lf 3260741) (lf 882786895388868628) (lf 118208171532435)) (node (lf 9002857885867424759972) (lf 139646903238776) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 62127843434573) (lf 8043735292514105196622) (lf 62127843434573) (lf 62127843434573)) (node (lf 811051) (lf 828753597545512998) (lf 811051) (lf 811051))) (node (node (lf 18144022421519) (lf 3260777) (lf 891795195766030358) (lf 18144022421519)) (node (lf 103916399648923) (lf 7527091331768779194412) (lf 103916399648923) (lf 103916399648923)) (node (lf 1098997070629994644) (lf 137998239555598) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 132506990739664) (lf 891820485003231300) (lf 132506990739664) (lf 132506990739664)))) (node (node (node (lf 1187973) (lf 8523735135) (lf 7674674273965792755724) (lf 1187973)) (node (lf 15503515811) (lf 1144013270459334708) (lf 127550328897568) (lf 15503515811)) (node (lf 1630279) (lf 981883682867068980) (lf 1630279) (lf 1630279)) (node (lf 69825364418591) (lf 1022420479438716948) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 9731956877) (lf 3457315) (lf 936826793187737614) (lf 9731956877)) (node (lf 104465014505614) (lf 981902375437156438) (lf 999902477678247996) (lf 104465014505614)) (node (lf 100344827939107644646129676) (lf 8855392020763685584954) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 108203214782563847118798918) (lf 1044959918455324698) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 3825475609) (lf 3490127) (lf 6789095455934860443670) (lf 3825475609)) (node (lf 105015777091763) (lf 9371756724247253647390) (lf 105015777091763) (lf 105015777091763)) (node (lf 14027432081) (lf 8043744303011894837332) (lf 14027432081) (lf 14027432081)) (node (lf 1941613) (lf 103360737280048) (lf 1941613) (lf 1941613))) (node (node (lf 86441664369572064459407374) (lf 3539315) (lf 855768595756875802) (lf 86441664369572064459407374)) (node (lf 1548475) (lf 7896125292435443646508) (lf 1548475) (lf 1548475)) (node (lf 135804653084887) (lf 675616916563476492) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023651) (lf 1022439174492110918) (lf 2023651) (lf 2023651))))) (node (node (node (node (lf 1335429) (lf 7852433461) (lf 7010402336126691033100) (lf 1335429)) (node (lf 158331889238032) (lf 3473791) (lf 936838887815544864) (lf 158331889238032)) (node (lf 2089151) (lf 9371972904725949218860) (lf 2089151) (lf 2089151)) (node (lf 12691900403601495457864) (lf 1022435872064864268) (lf 12691900403601495457864) (lf 12691900403601495457864))) (node (node (lf 10403045515) (lf 3293443) (lf 8191020979543525720078) (lf 10403045515)) (node (lf 15637881001) (lf 927853682350473292) (lf 855774095328395300) (lf 15637881001)) (node (lf 5973286983) (lf 9371864823832450269238) (lf 5973286983) (lf 5973286983)) (node (lf 122609976598687) (lf 1022408384944848918) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 1220629) (lf 3260721) (lf 972855591012335630) (lf 1220629)) (node (lf 12282388643) (lf 119855693889626) (lf 1044957166320730204) (lf 12282388643)) (node (lf 52232104501263) (lf 1144016568390189114) (lf 52232104501263) (lf 52232104501263)) (node (lf 62129454227529) (lf 15234465824) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 12550627475) (lf 3227993) (lf 6936714444521079078934) (lf 12550627475)) (node (lf 31339772813353) (lf 8043735266125826129950) (lf 31339772813353) (lf 31339772813353)) (node (lf 14698569923) (lf 981902374564741206) (lf 14698569923) (lf 14698569923)) (node (lf 7584211023) (lf 1022424879901212728) (lf 7584211023) (lf 7584211023)))) (node (node (node (lf 565253) (lf 17114783975) (lf 8191029985643268849676) (lf 565253)) (node (lf 55528894341157) (lf 981871589111578654) (lf 972878680487821344) (lf 55528894341157)) (node (lf 4765294659) (lf 7527109350565335220276) (lf 4765294659) (lf 4765294659)) (node (lf 51133398278171) (lf 78071969742862) (lf 51133398278171) (lf 51133398278171))) (node (node (lf 11611021453) (lf 3326221) (lf 693632411162066958) (lf 11611021453)) (node (lf 26941055131661) (lf 963883578881130574) (lf 936849882931986480) (lf 26941055131661)) (node (lf 15638077641) (lf 8486529194683838267446) (lf 15638077641) (lf 15638077641)) (node (lf 1876195) (lf 82470016614422) (lf 1876195) (lf 1876195))) (node (node (lf 7822230218758660702340) (lf 3326265) (lf 882786895388737556) (lf 7822230218758660702340)) (node (lf 103915996995749) (lf 1144040758115811430) (lf 103915996995749) (lf 103915996995749)) (node (lf 122609439694991) (lf 9371909871923351961676) (lf 122609439694991) (lf 122609439694991)) (node (lf 8855486620552901755048) (lf 882795693562429476) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 12684796045) (lf 3424613) (lf 846759199492243478) (lf 12684796045)) (node (lf 1531963) (lf 1035914783767707678) (lf 1531963) (lf 1531963)) (node (lf 119311307530437) (lf 9372026973210245202010) (lf 119311307530437) (lf 119311307530437)) (node (lf 7584210993) (lf 1022425979681292348) (lf 7584210993) (lf 7584210993)))) (node (node (node (lf 598021) (lf 113643491687329514818043960) (lf 7231862344203410636812) (lf 598021)) (node (lf 1368103) (lf 1080958477629521964) (lf 972885277557686304) (lf 1368103)) (node (lf 117111747289283) (lf 9371873829932193398836) (lf 117111747289283) (lf 117111747289283)) (node (lf 6241869901) (lf 1022399588717477908) (lf 6241869901) (lf 6241869901))) (node (node (lf 7600770206283894702214) (lf 3293463) (lf 78071499849742) (lf 7600770206283894702214)) (node (lf 130304812884109) (lf 981901275925528660) (lf 846777891189915704) (lf 130304812884109)) (node (lf 8043708269824413548682) (lf 9371864826031473524794) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 134705543946405) (lf 1022420479841370138) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 7895918115861830975622) (lf 3211591) (lf 828743701471100948) (lf 7895918115861830975622)) (node (lf 9002857885867424645268) (lf 6715389548831227346974) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12396576851988690042896) (lf 8855401038958056620110) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1941731) (lf 882796793074057254) (lf 1941731) (lf 1941731))) (node (node (lf 52229017165839) (lf 3391851) (lf 972859989058846742) (lf 52229017165839)) (node (lf 9224227824150620029098) (lf 8412535047308448284716) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 52232775720983) (lf 137999715950628) (lf 52232775720983) (lf 52232775720983)) (node (lf 974947) (lf 1022435875822960708) (lf 974947) (lf 974947)))) (node (node (node (lf 1253521) (lf 140204310388959) (lf 7305793435686459179020) (lf 1253521)) (node (lf 1384489) (lf 1080963975187660854) (lf 882795691481890852) (lf 1384489)) (node (lf 98531217785703672605851654) (lf 9371972909123995729972) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 14967070927) (lf 891794096724164628) (lf 14967070927) (lf 14967070927))) (node (node (lf 1204243) (lf 3260709) (lf 8191183109130111352846) (lf 1204243)) (node (lf 130854635749518) (lf 1035945568885194757) (lf 8560181067388035842110) (lf 130854635749518)) (node (lf 112713566560397) (lf 8486466146488078221370) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407277777095) (lf 124805710135328) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 12416393367) (lf 3260753) (lf 7674539171474529533974) (lf 12416393367)) (node (lf 105015777091735) (lf 7527109338470707314718) (lf 105015777091735) (lf 105015777091735)) (node (lf 8855378520966094717072) (lf 8486484175180238897236) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 7584194605) (lf 124807723647024) (lf 7584194605) (lf 7584194605))) (node (node (lf 105014032031887) (lf 3424633) (lf 1044919782925008922) (lf 105014032031887)) (node (lf 1548469) (lf 927836089292013612) (lf 1548469) (lf 1548469)) (node (lf 135804250415255) (lf 76972457984012) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056403) (lf 1044959922079203408) (lf 2056403) (lf 2056403))))) (node (node (node (node (lf 1335431) (lf 134705476960436) (lf 639588119074684940) (lf 1335431)) (node (lf 2885984291) (lf 774706006386376734) (lf 1044925280483049504) (lf 2885984291)) (node (lf 12819325087) (lf 1080958476622889004) (lf 12819325087) (lf 12819325087)) (node (lf 12691900403601361141784) (lf 1044912086344032268) (lf 12691900403601361141784) (lf 12691900403601361141784))) (node (node (lf 13624369291) (lf 3383707) (lf 6124994650483552600078) (lf 13624369291)) (node (lf 3959775267) (lf 981896877879017548) (lf 8560172045895129923620) (lf 3959775267)) (node (lf 7047028805) (lf 9371873831031705026614) (lf 7047028805) (lf 7047028805)) (node (lf 14967054545) (lf 1022418280549646358) (lf 14967054545) (lf 14967054545))) (node (node (lf 10182981044251920580612) (lf 3424565) (lf 675621310113693716) (lf 10182981044251920580612)) (node (lf 6863008549520194945170) (lf 1035953265466703877) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 100949364644900102929432590) (lf 9371873843126332932172) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 108807751488355205487820840) (lf 138003608223776) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 14698373275) (lf 3359067) (lf 828744798566744086) (lf 14698373275)) (node (lf 11511025036863824265240) (lf 8043744273325080887326) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 48933972369429) (lf 1035945570093285462) (lf 48933972369429) (lf 48933972369429)) (node (lf 16175194343) (lf 101161714286648) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 1613957) (lf 16577781943) (lf 693631314603229196) (lf 1613957)) (node (lf 125905424130211) (lf 1035914784640122910) (lf 855787287454646304) (lf 125905424130211)) (node (lf 14161584323) (lf 8043618184630142189620) (lf 14161584323) (lf 14161584323)) (node (lf 12765570287955624935450) (lf 1022420479036063758) (lf 12765570287955624935450) (lf 12765570287955624935450))) (node (node (lf 7527046280383705464964) (lf 3293455) (lf 7305604285601620901902) (lf 7527046280383705464964)) (node (lf 26941055082509) (lf 1026933973664432206) (lf 103360267518000) (lf 26941055082509)) (node (lf 6107537483) (lf 8855473083357955145782) (lf 6107537483) (lf 6107537483)) (node (lf 1876069) (lf 1044917583902171158) (lf 1876069) (lf 1876069))) (node (node (lf 84022336846697872777953286) (lf 3473723) (lf 999880487445200916) (lf 84022336846697872777953286)) (node (lf 103916265447573) (lf 131950321795184) (lf 103916265447573) (lf 103916265447573)) (node (lf 8781650092566125297862) (lf 8486529206778466173004) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 909421) (lf 972867686110003236) (lf 909421) (lf 909421))) (node (node (lf 12617728140) (lf 3359079) (lf 8191210135125922136086) (lf 12617728140)) (node (lf 33539064487979) (lf 1144001175227400222) (lf 33539064487979) (lf 33539064487979)) (node (lf 119311307415701) (lf 1080989262948466788) (lf 119311307415701) (lf 119311307415701)) (node (lf 7583965233) (lf 999902478013808700) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 335897) (lf 958557) (lf 7231871351402665394188) (lf 335897)) (node (lf 10847144912192706764806) (lf 1144008872412823596) (lf 972886377069330464) (lf 10847144912192706764806)) (node (lf 125907840344261) (lf 8486457135990288580660) (lf 125907840344261) (lf 125907840344261)) (node (lf 52232909938767) (lf 738671709393289236) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 3288473615) (lf 3178785) (lf 6789140487533087719438) (lf 3288473615)) (node (lf 1062952877763674252) (lf 1035944471588290644) (lf 936849883737489464) (lf 1062952877763674252)) (node (lf 51132458688525) (lf 8486430117691059191866) (lf 51132458688525) (lf 51132458688525)) (node (lf 9003056068993060733092) (lf 1022424877887946778) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1253401) (lf 3342663) (lf 891794096254402580) (lf 1253401)) (node (lf 31339772698647) (lf 9371720695450234617886) (lf 31339772698647) (lf 31339772698647)) (node (lf 14027448525) (lf 9371927887421373104206) (lf 14027448525) (lf 14027448525)) (node (lf 1958115) (lf 1022431475763118118) (lf 1958115) (lf 1958115))) (node (node (lf 52228882915351) (lf 3539307) (lf 828746997589868570) (lf 52228882915351)) (node (lf 9224227823600260169882) (lf 9371765739143089799212) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 103367511432038939215151174) (lf 138001460781118) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 811059) (lf 1022439174357893188) (lf 811059) (lf 811059)))) (node (node (node (lf 1646745) (lf 1148555360443678910) (lf 8191237151226128269324) (lf 1646745)) (node (lf 7046766631) (lf 1144014369366392839) (lf 1044925280483147812) (lf 7046766631)) (node (lf 118211393151171) (lf 9372026952319524274228) (lf 118211393151171) (lf 118211393151171)) (node (lf 17114587351) (lf 1022435872601735188) (lf 17114587351) (lf 17114587351))) (node (node (lf 5570207763) (lf 3211559) (lf 8191201123528620867598) (lf 5570207763)) (node (lf 1369155862660448272) (lf 1080981567373705302) (lf 891820484533469252) (lf 1369155862660448272)) (node (lf 130305886822541) (lf 8486484160886587736122) (lf 130305886822541) (lf 130305886822541)) (node (lf 128108608413863) (lf 124806918242336) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14564139161) (lf 3391829) (lf 738672804677025814) (lf 14564139161)) (node (lf 105015642841239) (lf 9371783745845017919518) (lf 105015642841239) (lf 105015642841239)) (node (lf 5704933395) (lf 8486529211176512684116) (lf 5704933395) (lf 5704933395)) (node (lf 893005) (lf 118753900298288) (lf 893005) (lf 893005))) (node (node (lf 122606218043535) (lf 3219847) (lf 855768597770256410) (lf 122606218043535)) (node (lf 34638576148511) (lf 9371900847131911159852) (lf 34638576148511) (lf 34638576148511)) (node (lf 135804653068487) (lf 747674510601535500) (lf 135804653068487) (lf 135804653068487)) (node (lf 1728691) (lf 1044959922616074328) (lf 1728691) (lf 1728691)))))) (node (node (node (node (node (lf 155659) (lf 8121131093) (lf 127558583386204) (lf 155659)) (node (lf 999903581552459926) (lf 3473789) (lf 999883785980575770) (lf 999903581552459926)) (node (lf 1564859) (lf 8412697176895033917484) (lf 1564859) (lf 1564859)) (node (lf 8191327264458147414166) (lf 846753702403866636) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 1812045835) (lf 1040497) (lf 999876089399181324) (lf 1812045835)) (node (lf 7046832169) (lf 963872583764852794) (lf 828752497564123172) (lf 7046832169)) (node (lf 8486430125394151096454) (lf 8486340043499488362550) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 122610245099727) (lf 693636812631130134) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 14161191059) (lf 3375405) (lf 8560145012202737745934) (lf 14161191059)) (node (lf 3959873587) (lf 1144031962157006934) (lf 8560262135479863541828) (lf 3959873587)) (node (lf 1062962225558880396) (lf 1026922977675739194) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9076870067985174806694) (lf 108858295500832) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 50031738740763) (lf 3359063) (lf 882787994900365334) (lf 50031738740763)) (node (lf 7010591510958326464662) (lf 9371864810638310735902) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14430150867) (lf 1035944470581657684) (lf 14430150867) (lf 14430150867)) (node (lf 16175177901) (lf 122052435230768) (lf 16175177901) (lf 16175177901)))) (node (node (node (lf 1335443) (lf 8121147447) (lf 675616912067182604) (lf 1335443)) (node (lf 12013838499) (lf 918821194328277022) (lf 114354578391072) (lf 12013838499)) (node (lf 17114325151) (lf 7822239241346715402292) (lf 17114325151) (lf 17114325151)) (node (lf 14564384921) (lf 1022399588314824718) (lf 14564384921) (lf 14564384921))) (node (node (lf 81000834017446539126980612) (lf 3293449) (lf 7231799294908138962958) (lf 81000834017446539126980612)) (node (lf 11611234443) (lf 112159112495180) (lf 1044926379994775590) (lf 11611234443)) (node (lf 14027399367) (lf 8855401025763917086774) (lf 14027399367) (lf 14027399367)) (node (lf 14899937488) (lf 1022424877619511318) (lf 14899937488) (lf 14899937488))) (node (node (lf 12147925139) (lf 3424567) (lf 675621314140225556) (lf 12147925139)) (node (lf 33538661720085) (lf 1144039658604183652) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609573945543) (lf 8855392030659290234956) (lf 122609573945543) (lf 122609573945543)) (node (lf 128108608659625) (lf 90166597648420) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 120409073901723) (lf 3539291) (lf 7674674279463350894614) (lf 120409073901723)) (node (lf 101717107974313) (lf 8855419026968287068190) (lf 101717107974313) (lf 101717107974313)) (node (lf 48933972254741) (lf 8486529214475047567450) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040911055) (lf 1044936275599843384) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 1171591) (lf 66528440295513) (lf 882782497342226444) (lf 1171591)) (node (lf 125905692598437) (lf 86869471903751) (lf 1044938474622779424) (lf 125905692598437)) (node (lf 55530505150531) (lf 7896125296833490157620) (lf 55530505150531) (lf 55530505150531)) (node (lf 1126021967331868874) (lf 972855591482097678) (lf 1126021967331868874) (lf 1126021967331868874))) (node (node (lf 9961593089371192508422) (lf 3277077) (lf 78068547059726) (lf 9961593089371192508422)) (node (lf 90673421238057828838834188) (lf 1080977169327194190) (lf 1044942872669356080) (lf 90673421238057828838834188)) (node (lf 14698520779) (lf 1144014369366933558) (lf 14698520779) (lf 14698520779)) (node (lf 107598678076771388835266596) (lf 747682207182929946) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 118208171548823) (lf 3359043) (lf 7305649324896429572116) (lf 118208171548823)) (node (lf 103915996881045) (lf 1144046255204073479) (lf 103915996881045) (lf 103915996881045)) (node (lf 8781650092016033906830) (lf 1080976068808933452) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 909387) (lf 1044959919126413348) (lf 909387) (lf 909387))) (node (node (lf 18144022454287) (lf 3178857) (lf 8560172038198548529174) (lf 18144022454287)) (node (lf 11584825526706189451290) (lf 810742498980167724) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1098997070630109332) (lf 1144040757646000230) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1085498367919587536) (lf 972881979761164350) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 1253511) (lf 2089087) (lf 999876089398820876) (lf 1253511)) (node (lf 15503532199) (lf 1144013269854748677) (lf 118753430536224) (lf 15503532199)) (node (lf 8412670170696942895236) (lf 963869284357554228) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69825364451359) (lf 828743701940862996) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 3288604689) (lf 3326241) (lf 8560036925811680657422) (lf 3288604689)) (node (lf 12819161231) (lf 1144030862511161428) (lf 8560181066288524214332) (lf 12819161231)) (node (lf 100344827939109294114947140) (lf 8043735281518988918842) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 65427989127239) (lf 972862188551864346) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 2214797333) (lf 3408207) (lf 693636808134836246) (lf 2214797333)) (node (lf 93696104730989123407855638) (lf 8043591150937750011934) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 132505178595473) (lf 1080977168320561230) (lf 132505178595473) (lf 132505178595473)) (node (lf 2056395) (lf 1044959919260631078) (lf 2056395) (lf 2056395))) (node (node (lf 52231030431767) (lf 3424627) (lf 84668569616410) (lf 52231030431767)) (node (lf 4094074925) (lf 8486340038001930223660) (lf 4094074925) (lf 4094074925)) (node (lf 119311441748167) (lf 1022395190134030348) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007267) (lf 1022435875957178438) (lf 2007267) (lf 2007267))))) (node (node (node (node (lf 77978150488493595035746308) (lf 958517) (lf 5682236762817187397644) (lf 77978150488493595035746308)) (node (lf 1297054836638023696) (lf 3383707) (lf 855774093314916384) (lf 1297054836638023696)) (node (lf 12819292319) (lf 8486529189186280128556) (lf 12819292319) (lf 12819292319)) (node (lf 9076798001593970114710) (lf 891789698677653516) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 10403029131) (lf 3195139) (lf 6051198666989325418510) (lf 10403029131)) (node (lf 15637749927) (lf 102263642062906) (lf 846766896073637924) (lf 15637749927)) (node (lf 1646665) (lf 7896125297933001785398) (lf 1646665) (lf 1646665)) (node (lf 122610245034143) (lf 738672808904917014) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 12013756563) (lf 3178801) (lf 7969885230639977381902) (lf 12013756563)) (node (lf 12148170915) (lf 1035947770123173978) (lf 1044943972181180486) (lf 12148170915)) (node (lf 44535523106831) (lf 9371981919621785370682) (lf 44535523106831) (lf 44535523106831)) (node (lf 57731273498697) (lf 118753900298272) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10671579275) (lf 3490135) (lf 82469546360854) (lf 10671579275)) (node (lf 9076653869361651826838) (lf 927828392710619166) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14698602707) (lf 1144030862041350228) (lf 14698602707) (lf 14698602707)) (node (lf 1080994217999302828) (lf 846777891659677752) (lf 1080994217999302828) (lf 1080994217999302828)))) (node (node (node (lf 106501) (lf 7986798679) (lf 7305586270103599759372) (lf 106501)) (node (lf 1351717) (lf 954849991347306526) (lf 882806686598234144) (lf 1351717)) (node (lf 1556668) (lf 8855256909476329340980) (lf 1556668) (lf 1556668)) (node (lf 1794139) (lf 738668410858405902) (lf 1794139) (lf 1794139))) (node (node (lf 11610988683) (lf 3244301) (lf 8191029986742780477454) (lf 11610988683)) (node (lf 12550758563) (lf 1144026463994478599) (lf 7674701309857208188966) (lf 12550758563)) (node (lf 14564270277) (lf 8855419040162426601526) (lf 14564270277) (lf 14564270277)) (node (lf 843875) (lf 1022431474689376278) (lf 843875) (lf 843875))) (node (node (lf 14295441557) (lf 3227961) (lf 738671705165398036) (lf 14295441557)) (node (lf 103916265447603) (lf 126451891093509) (lf 103916265447603) (lf 103916265447603)) (node (lf 122609573945487) (lf 8486466156383682871372) (lf 122609573945487) (lf 122609573945487)) (node (lf 132506789388457) (lf 846766896543399972) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10403094669) (lf 3514795) (lf 8560117995003019984918) (lf 10403094669)) (node (lf 12416622761) (lf 1026907584512950302) (lf 12416622761) (lf 12416622761)) (node (lf 102762974708232082422267924) (lf 1035947769116541018) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1958095) (lf 882808887701962812) (lf 1958095) (lf 1958095)))) (node (node (node (lf 204807) (lf 8121032761) (lf 76971988221964) (lf 204807)) (node (lf 8412526037914533249156) (lf 927836090298646572) (lf 1044939574134423584) (lf 8412526037914533249156)) (node (lf 55531042086981) (lf 8043708256622689763380) (lf 55531042086981) (lf 55531042086981)) (node (lf 9224371956382669815962) (lf 1044913185855660046) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 113810124955787) (lf 3211543) (lf 882783596853854222) (lf 113810124955787)) (node (lf 103915460010125) (lf 1144027564110495822) (lf 122052099670064) (lf 103915460010125)) (node (lf 13893197963) (lf 8486421110491804434490) (lf 13893197963) (lf 13893197963)) (node (lf 134705812644005) (lf 828747000475746330) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 118209782145171) (lf 3293509) (lf 936830091722620948) (lf 118209782145171)) (node (lf 9002857885867424759956) (lf 139646433427463) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 44535523155985) (lf 954876378753957966) (lf 44535523155985) (lf 44535523155985)) (node (lf 614443) (lf 846767996055027750) (lf 614443) (lf 614443))) (node (node (lf 34636831121431) (lf 3309929) (lf 8191246163922941165590) (lf 34636831121431)) (node (lf 103916399583387) (lf 7600878308063751618604) (lf 103916399583387) (lf 103916399583387)) (node (lf 1761367) (lf 137998642208788) (lf 1761367) (lf 1761367)) (node (lf 958563) (lf 1022425980218163268) (lf 958563) (lf 958563)))) (node (node (node (lf 1253509) (lf 8523735103) (lf 7969822179145682452492) (lf 1253509)) (node (lf 127005875298467) (lf 927841587856785462) (lf 1044957166320730144) (lf 127005875298467)) (node (lf 47834057990211) (lf 9371927873127721943092) (lf 47834057990211) (lf 47834057990211)) (node (lf 69825364353055) (lf 855765299705135124) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 14026940559) (lf 3178789) (lf 78071499980814) (lf 14026940559)) (node (lf 130854635782310) (lf 981902375571374166) (lf 7305793463174249873470) (lf 130854635782310)) (node (lf 100344827939109294114897932) (lf 954865383637680186) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 108203214782563847118798886) (lf 90166597550112) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5972959257) (lf 3178833) (lf 7010456384819777716246) (lf 5972959257)) (node (lf 101717107957927) (lf 8855256897381701435422) (lf 101717107957927) (lf 101717107957927)) (node (lf 132505178579089) (lf 8855401042256591503444) (lf 132505178579089) (lf 132505178579089)) (node (lf 7584194661) (lf 124807186710576) (lf 7584194661) (lf 7584194661))) (node (node (lf 87421577519247) (lf 3252619) (lf 936833390257504282) (lf 87421577519247)) (node (lf 12685107381) (lf 918828890037256236) (lf 12685107381) (lf 12685107381)) (node (lf 122610110881943) (lf 1022399588180606988) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023635) (lf 1044943972181237830) (lf 2023635) (lf 2023635))))) (node (node (node (node (lf 1597573) (lf 16443547861) (lf 7231763265011608305676) (lf 1597573)) (node (lf 1297054836638023696) (lf 3506559) (lf 972867685371379744) (lf 1297054836638023696)) (node (lf 17114325151) (lf 8855473077860397006892) (lf 17114325151) (lf 17114325151)) (node (lf 12691760790363645214744) (lf 76972458475532) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 11476787339) (lf 3326211) (lf 5682272792713718054926) (lf 11476787339)) (node (lf 1044936279962468516) (lf 954875280248963148) (lf 7674728330355460833316) (lf 1044936279962468516)) (node (lf 7047028807) (lf 8412643139197063512118) (lf 7047028807) (lf 7047028807)) (node (lf 140202699579551) (lf 82470016253974) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 46732801122323) (lf 3309873) (lf 999877188910809102) (lf 46732801122323)) (node (lf 12282388627) (lf 119855828107354) (lf 12282388627) (lf 12282388627)) (node (lf 61028197523471) (lf 7822347340931912024140) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129454227497) (lf 16845078560) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 14698111123) (lf 3277145) (lf 7010501420816051503126) (lf 14698111123)) (node (lf 31339772813337) (lf 8855392005370522796062) (lf 31339772813337) (lf 31339772813337)) (node (lf 14698569875) (lf 9371927891819419615318) (lf 14698569875) (lf 14698569875)) (node (lf 8523735143) (lf 1022425979412856888) (lf 8523735143) (lf 8523735143)))) (node (node (node (lf 1155205) (lf 17114783959) (lf 693631311650439180) (lf 1155205)) (node (lf 88253503491431971867082756) (lf 981871589245796382) (lf 101161244229664) (lf 88253503491431971867082756)) (node (lf 97322144410151951708749891) (lf 7600896326860307644468) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 52232909905947) (lf 124804099604494) (lf 52232909905947) (lf 52232909905947))) (node (node (lf 13758505101) (lf 3162383) (lf 6789095451536813932558) (lf 13758505101)) (node (lf 33538124898341) (lf 963883579015348302) (lf 101161244229680) (lf 33538124898341)) (node (lf 15638143177) (lf 8855464076158700388406) (lf 15638143177) (lf 15638143177)) (node (lf 1892579) (lf 124804636835862) (lf 1892579) (lf 1892579))) (node (node (lf 1237015) (lf 3359035) (lf 891794094777696276) (lf 1237015)) (node (lf 103915996995733) (lf 1144040757645852679) (lf 103915996995733) (lf 103915996995733)) (node (lf 131406606491847) (lf 8855419052257054507084) (lf 131406606491847) (lf 131406606491847)) (node (lf 1049465172316979368) (lf 1022424878559035428) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 103364428988556) (lf 3457381) (lf 8191201127926667378710) (lf 103364428988556)) (node (lf 34638710399027) (lf 9371981904228622581790) (lf 34638710399027) (lf 34638710399027)) (node (lf 119311307530389) (lf 1144034160576233562) (lf 119311307530389) (lf 119311307530389)) (node (lf 7584161873) (lf 936852083230507068) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 204817) (lf 2089211) (lf 7674584201973245181964) (lf 204817)) (node (lf 10846928731713944436742) (lf 94566926450732) (lf 107758314094624) (lf 10846928731713944436742)) (node (lf 125907840311491) (lf 7896161325630509187124) (lf 125907840311491) (lf 125907840311491)) (node (lf 6241820749) (lf 693635713119502356) (lf 6241820749) (lf 6241820749))) (node (node (lf 1187857) (lf 3326231) (lf 999877188910317582) (lf 1187857)) (node (lf 846771849111306380) (lf 981901276059746388) (lf 7674728341350577111096) (lf 846771849111306380)) (node (lf 1679437) (lf 7896134307331279798330) (lf 1679437) (lf 1679437)) (node (lf 9003074085041039229124) (lf 855768598240018458) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 7896026202252887867526) (lf 3227975) (lf 8560136008302017871892) (lf 7896026202252887867526)) (node (lf 1499191) (lf 8412490003615593103390) (lf 1499191) (lf 1499191)) (node (lf 12396716465226540220432) (lf 963883578008715342) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2056429) (lf 1022424878693253158) (lf 2056429) (lf 2056429))) (node (node (lf 52231030448159) (lf 3441003) (lf 999881586957320214) (lf 52231030448159)) (node (lf 9224227824150620029082) (lf 8486322023603420708908) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 48934106488855) (lf 137999850168358) (lf 48934106488855) (lf 48934106488855)) (node (lf 974931) (lf 107758784053316) (lf 974931) (lf 974931)))) (node (node (node (lf 1384593) (lf 140204310257855) (lf 7674728317161321299980) (lf 1384593)) (node (lf 2751782949) (lf 100064484589622) (lf 891802890870849572) (lf 2751782949)) (node (lf 98531217821732469624815622) (lf 1035926878395613236) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 17114587355) (lf 1022425976996937748) (lf 17114587355) (lf 17114587355))) (node (node (lf 1543675923) (lf 3309861) (lf 7010609502809062080526) (lf 1543675923)) (node (lf 1071961176328683662) (lf 1035945570965700694) (lf 936853182272372798) (lf 1071961176328683662)) (node (lf 130306155323589) (lf 8855401027962940342330) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407277777063) (lf 6644170784) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14563877015) (lf 3293521) (lf 693636812161368086) (lf 14563877015)) (node (lf 135802505339063) (lf 8486340030305348829214) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728595) (lf 8855419056655101018196) (lf 1728595) (lf 1728595)) (node (lf 893029) (lf 108858295500848) (lf 893029) (lf 893029))) (node (node (lf 122606218076303) (lf 3449251) (lf 8191183115727181119514) (lf 122606218076303)) (node (lf 1548461) (lf 9371873825534146887724) (lf 1548461) (lf 1548461)) (node (lf 122609976631495) (lf 124803965255692) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056371) (lf 118753900331096) (lf 2056371) (lf 2056371))))) (node (node (node (node (lf 1597575) (lf 2023543) (lf 8190993956846249820172) (lf 1597575)) (node (lf 3422855203) (lf 810734803271188510) (lf 91265639432224) (lf 3422855203)) (node (lf 17114325179) (lf 9372026947921477763116) (lf 17114325179) (lf 17114325179)) (node (lf 14564384981) (lf 1044959917515800588) (lf 14564384981) (lf 14564384981))) (node (node (lf 7453250302387237781643) (lf 3178761) (lf 675618012652552206) (lf 7453250302387237781643)) (node (lf 3959775243) (lf 981896878013235276) (lf 891802892347424804) (lf 3959775243)) (node (lf 5973352521) (lf 8043735279319965663286) (lf 5973352521) (lf 5973352521)) (node (lf 14899937488) (lf 846759199962005526) (lf 14899937488) (lf 14899937488))) (node (node (lf 83418980840614172431630340) (lf 3473717) (lf 675621311187435540) (lf 83418980840614172431630340)) (node (lf 1482805) (lf 1035953267681312868) (lf 1482805) (lf 1482805)) (node (lf 100949364644899552838074382) (lf 7896161338824648720460) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 108807456308923179341512744) (lf 127550328954912) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 102815008776339) (lf 3391835) (lf 855766396733620246) (lf 102815008776339)) (node (lf 94300641405253634983526424) (lf 8855401012569777553438) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 51132995625029) (lf 9371981935014948159574) (lf 51132995625029) (lf 51132995625029)) (node (lf 17114734831) (lf 124806918537272) (lf 17114734831) (lf 17114734831)))) (node (node (node (lf 122887) (lf 16577650871) (lf 738667307118886924) (lf 122887)) (node (lf 99517413499043) (lf 1035914784774340638) (lf 891816085010481184) (lf 99517413499043)) (node (lf 13624729795) (lf 8486340042399976734772) (lf 13624729795) (lf 13624729795)) (node (lf 12765561280206010400794) (lf 882783598934523918) (lf 12765561280206010400794) (lf 12765561280206010400794))) (node (node (lf 1171471) (lf 3326223) (lf 7674539167076483022862) (lf 1171471)) (node (lf 33538393350157) (lf 1035941170838618117) (lf 1044938474622779440) (lf 33538393350157)) (node (lf 6107553867) (lf 1035927977907241014) (lf 6107553867) (lf 6107553867)) (node (lf 59930430971941) (lf 1044959918186889238) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 84023517438318590189256710) (lf 3506491) (lf 1044916484389994516) (lf 84023517438318590189256710)) (node (lf 134702859493557) (lf 131949449314311) (lf 134702859493557) (lf 134702859493557)) (node (lf 8191291231262545068174) (lf 1026932873280389196) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 893027) (lf 1022435873675477028) (lf 893027) (lf 893027))) (node (node (lf 103364428988556) (lf 3408231) (lf 8560145016600784257046) (lf 103364428988556)) (node (lf 33539064422427) (lf 7527082324569524437036) (lf 33539064422427) (lf 33539064422427)) (node (lf 134704738771093) (lf 9372026978707803340900) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192074449) (lf 1044938474623098940) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 598041) (lf 958525) (lf 7674593209172499939340) (lf 598041)) (node (lf 10847144912192639614982) (lf 927840488210939956) (lf 108857825738784) (lf 10847144912192639614982)) (node (lf 125908377215173) (lf 8855392017465150701620) (lf 125908377215173) (lf 125908377215173)) (node (lf 69825364451415) (lf 1022407285298987028) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 5435957263) (lf 3211553) (lf 7010501416418004992014) (lf 5435957263)) (node (lf 8707709974640019669132) (lf 1080980467862077524) (lf 999900278654992440) (lf 8707709974640019669132)) (node (lf 51132727140421) (lf 8855364999165921312826) (lf 51132727140421) (lf 51132727140421)) (node (lf 9003074083391570215076) (lf 891797395259047962) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1677910037) (lf 3375437) (lf 8560181044298291658772) (lf 1677910037)) (node (lf 30239992635415) (lf 6715425577628246376478) (lf 30239992635415) (lf 30239992635415)) (node (lf 132505178595533) (lf 1026933972792016974) (lf 132505178595533) (lf 132505178595533)) (node (lf 1958091) (lf 972868785621631014) (lf 1958091) (lf 1958091))) (node (node (lf 34636696870927) (lf 3285391) (lf 855768595756744730) (lf 34636696870927)) (node (lf 1548349) (lf 7822257251347178405932) (lf 1548349) (lf 1548349)) (node (lf 103367511432038939215151126) (lf 138001863434308) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 679987) (lf 1044942872669610052) (lf 679987) (lf 679987)))) (node (node (node (lf 1646761) (lf 1148555360443547838) (lf 891789698207891468) (lf 1646761)) (node (lf 3288670245) (lf 1144014369970962486) (lf 7231952429390097743908) (lf 3288670245)) (node (lf 127007486173379) (lf 1144013269855305780) (lf 127007486173379) (lf 127007486173379)) (node (lf 14967038111) (lf 124804502618132) (lf 14967038111) (lf 14967038111))) (node (node (lf 1812127763) (lf 3227943) (lf 8560136005003482988558) (lf 1812127763)) (node (lf 11216124826914660876304) (lf 117655797940229) (lf 8560181070686570725444) (lf 11216124826914660876304)) (node (lf 1062963875027697860) (lf 8855419042361449857082) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 9076870068535266394310) (lf 103360737280032) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 972878684850667668) (lf 3424597) (lf 82466593570838) (lf 972878684850667668)) (node (lf 100617327796375) (lf 7822338308443889827870) (lf 100617327796375) (lf 100617327796375)) (node (lf 6107619411) (lf 8855464092651374805076) (lf 6107619411) (lf 6107619411)) (node (lf 892973) (lf 124809065988144) (lf 892973) (lf 892973))) (node (node (lf 122608365592727) (lf 3375485) (lf 8191210137324945391642) (lf 122608365592727)) (node (lf 69823216705591) (lf 8043744281021662281772) (lf 69823216705591) (lf 69823216705591)) (node (lf 122609976533143) (lf 76972458115084) (lf 122609976533143) (lf 122609976533143)) (node (lf 9224480056518695862450) (lf 122052435230812) (lf 9224480056518695862450) (lf 9224480056518695862450)))))))
set_option maxRecDepth 524288 in
private def p39447 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10961f28425141e27fc4368c7f27a631ec14d876d276e2dac9f2865b0cee1a0433e8c6d18a6319c0c3857f097e1e5432089a3134a27844d789d9127e1d443ee83c6a7cb1d5c3a9841511014f4e3b687590eae1e143c18c4b18e6202c43286570caa318463685890cee191a9dbc753265b1a14994486d884a283c4ff83e50eda21b41fd83ff080230c45b5888727a631ec63687850f06312c6398a0d8caa202c432486d884a283c4ff829b07ca1db43ac8757110e31ec3c28783189631cc356880b10ca195432b8c6d18c216249a7864d18a606043cd84bb078a1a463a893b71279109614d83e50eb21d5c49b8a0d10da31b42128c7f0d222dac20083c5078206043ec932d10e61e6c62986750c951a461f2829b126e21b4636842518fe193c618869107f64f4e3ad87530cf210c417783790326081a348c86d18da19e449b829b07ca0f140c0886d18da1d643ab864a8c9f0ffc9da442585364f4c5b586910c9e109461853d385361d5c3a989d3186220e49f249d3860e0ff41e0486d926e0a6c1f287570ea621b45b58187264650fc99383fb18fe30c441c887c90db24dc14d83e50eae1d4c4368c7f0d0a220421283fb276a30c2436c29b10da274c3b6888710de31ec3c28783189631cc25e93d290db274c4ce893705360f943b683c10fbe1f744438c7b0f0a312c25e86550ea221b431c543f88024c8aa1ec6ad1362257c36382c109dd50ee9a589fe8c9f0c1c3ac87570ea64c9c1e0818107f6193c3f78882884b1d5c3a984250e6550e69e7876aa86f0fb4a1ac19d27b94ef635793bca8671d8c3fc864ca86304ec1b5542f88e21bb2a16c7eb0632170ca15c455005950a642d8313080a0f72a13c4c309fd50962588080a7a71ab43a8531d898e1624326531b90b64c6c1ed931d06320c6c9e9542384221254a10c8e3283f2294031531b90b61da415782b126355076470892f93de24ba9f9c3ed27e5506e1498738a83318ac35149d593aa280c4b34933935a24caa0bc57f0bbd505642d841f1101504e37e8736913b227448354118fe20f52a07c7a30f9150364ec8750a8171e7c43d4a018f460bba44cc89914014f7642d82ab27b95026155876aa80f034c2a1540588c213fa9f9c19127e5500e3f587fd0b8d4ffe3c693fea8030a941f893ff81760b729feca0f13394fee42d82b103560f6a9fcc48326314fde3cf8880a7eb04240ad53f390b60c4c20d83d6a7e3162c2c6802c8c1b20fc0a883908c0f18343f78606a7df034c10453ed899e132c01646f18d5e1bc2996c65b0cde199c3368c5318da4cb463353eb8d6e1e9c241883b0e0d4fa630f86a0a6ef130c9bb53e7906e21ea9f2c42310f94f8e44e89d30ea14f861f693daa7bf1d444ff8a0f13a54f7620383d8a7b7101c217489b913626929ecc62b01014f5e05d82dea7ab280c4cf53d389a6134401653d1899213140165349a692267a9e7c6b90d7600b29e6c58f0d16193a4b1c9e112c54f2e3418208a6ef1e349bb53c98af6194431c53c78f121daa9e2c2ab05e54f0e41f815107154f063fe860ea77f27dc4e0532ba6561d429dec4710de14eee4e189e113194ee63a889a3276f27844ec53b5860e0f029d9c88718fd4ec62bc85dca75f163c41f868b02a2183a9d6c63909d64eae4ce8a0f12bd4ea62c7860ea74f254c4e353a5933a283c4ff53a3820204d29d0c7a926c54e7e1d08063126222964ef88a4a73b10e4243539b807a024c27a80bc86ab00ec1458223049d0d2e1a587eb06a94e66461939793fa237a9cac58f0c914e4e070820ea723041c08287fea71f0c341ea538d82a620fc0aa538b86160e2a98cc83d26314e2625385290ae94e1e3f887fd0c094e162f285ed0ffd4e0e3de8558a7034e04910828924594e06142828724754dfe01c8179010117f637e84ab0bf94df6111824ca6f70a4c39b5379809a10fc2618484a4b74ddc3b588590359494692892610922496a928c497093a4942299c533087e12129bbc85b054a1daa9bac17d096e4dca2fec04b0bf94dce025828d01014dc6142839ca6df19143b5536d898e1daa9b5c9fd122117f6139802b091117de2fe85f70ffd4da62038beaa6cf01342558080a6cb1ee43de926491e327f4478536180964d829b1c28b0096088c139536184e60054040495393f6254a9afc56901014d7634286a28fa71f4431e83c3133a1f4c44e89ff10c91f4649b893f113a226c4ff89a50c7618f43e8874110c94d6e3d6841510f94d66206842ca6af20b42018872a6ab2034415857926a74d4c43289ff113a24dc4f183c10e9a1f829a9c73f0e861f841e0935193ce27dc49d534788124d1a9a7c589266f216433a9336a69b25943a8889b13b506963d78546834306840d2802ca697283c49b5349913228429a3c85b054a0fac1ec532f8d5a204c3bd932ea68b05443045343861a0d4a36bc6b50dad4d0646889ef11754cfe41f87fea67b04cc0dd533b830e0f220f5c13b03d54ce642c858f0d0e4cde2668646a66b21642c78687099a193a999c6b508c21b7a998ca111273280c49c532f846a1b1a996c4cd0b1e193a995ca0313a94ca642b841711014c9e18383c6a64b15ec3298638a647061c1e25321941e283298fc133069d4c7632687fd07b54c6e32685950b2e00b298cc6b70f5209c43835317887e1232399c83911051cc6398807f0e65) (ReplayFast.packedGroup 6 0x277c4e6491593be24524bac9df12e925664ef8958912327bc448495793de272a47fc9ef11fd23464f788d0918b27bc462494593de255a495c945125524864a28920921b251448648db928a236a4c7c9af131d260e4d7898292cb26bc4b248d9935e23624e8c9e1281908864f08220915327dc45449b593ee27d248ec9f7123925fe4fb897e935327dc4da4943928626a24a8c94312a1273e4a189d09337250c4cd4979928625e24aec94312b926b64d689ce922f26b448b4903935a240a47bc9ad11ed223e4fe888e929727f44a5488d93f6223247dc9fb11f51f864f687e093af27ac3f0494793d21f82476c9e30fc11d464ee875091d7276c3a848e993ae1d4221bc947086d08864768220915323ac11048a791d20882031c8a900c522864538062913f22840314897913e018a007c897001d224e449800e912b225400748919122003a447c88f001d25064a0894529cf2864439499f8cce10040c383c30fbe0f143a787d90e9221cc5088a03133e1902362c6ad0d891b1e35686c6a9970134a6554cd809a5332a64c047299152fe35c94bea8e30124a38549390ae524aa48c6b729214e7e3c2939ea8031e34a0054b58f0a52d2a08c04d28215396150943ea7ef215c9fb540b90ae502aa0ac7ad28294f9e42b93e6a71b01249c653a380724e8a9cec04d27394fd602493f4a79b21649e6539590b24e529c7c85b271d14ce0268532a6fb0a2c9be45fd851e17f29adc85726b509ce025827289130134244448d809a1232243c04d090d12160268484891701342455317809a4c5a43fc85710fd21f642b887c9103215c440487b90ae21ea441c85711051cce42b8732849b00ec126464b90b2192a324c8590c910f7642d83dc8c8f2164323464d90b219324d2c859134908b635d822c88871ae422147078d6e1c1a0aac04902a9055e024815682b701240ad41598092056206ac04701a902f601b80bc826b00e409a41538092054a36cc6b50db11b7635a86dc8e0b1adc38247038d6e1c0a380c6b70e011bfe35b86fe849700ec12542538076094a127c03b049d094601d825088cb00f42324463807a118a234c03d08d1119e01e846688d700f423543d590b60f521ebc85b07ad0f6642d83d887b7216c1ed46db8d6a1b6a36fc6b50dbd534602394d0a63b216498e52f980764be2a51c787294550ce42c9432a9c70f940c387d12645538642b94e0911b223400754df81d6537aa70c68110f5537e2499448a9bb239410c409981321daaa6dc4890d7211043ff54d98b22164c01654d78eca1d8c04f93cea9ab0e240ff838ca9a707040dd808f01791bbe3cb86eea9a303bc29294c8a99f0a8407780f105e24d8c16d54cd8a42532e21f8486a993026406a54c78ef608d416154c5809a181a9a2c67f2689530e98a92a30d824c22a60d2570d824862a36c025099e51b2a5fc4a9095e110a97cc069003a093a979d10525f2143c97954bd8092012c1c851e1a19e461c0ec91e0a977479c8c781d921a94e7e3d0855f0f9124de0b4939e913b0b0c44e8936a973202c3bb86ad136224644ff86c7065a16a44324927927620cc09d89f7124e0d9aa5bc91f1217278448554b5806e00f42b58508a96712fc99254b1807200ec7368f31064a3e42a57c7a10ac61512a56c7a10ac61f22a55c79d0f8925ae4f0896aa95300e401b81c08bcf179c3ff54a7863a1ffaa52c329136f26dc4f0891ea94700dc01d82a105b552864da89f71211527e3b087c8a6a34d443f0549d8cf61a9a917c325245d526e11a8f30a93309dc7b3547ba8f6018aa4bc06328f602aaa4ac56b0f85524e3cf887ca9231e74380548f8f461f124e0c9c113ee25a2a46c9e1136d22de01f89fb116e0312063c03f018d228e4f788a300c5522e4bc82111286239aa24c5592892018aa44c46d0a81521e1fa834ea8a3018ca288236a90b26d44fb8a04a90705d40405481932223364fd88cc93cb280c4f287e0a8bf0844a2f88d0a8ff039c10c536b9326230e4fe88c2932b26544f79478915b22b49b582fea8fb2f241f18beaa8f75164450547991c20862a3bc04700960bc2a3ac5db0a2a2adaa39c0f7027d51c60bb8152a8df0bf41d0892f12254e5e9cb88aca8db12242a3546b93ee249aa34c81313cf27dc4f387e09237280c48d546793de2652a32c8dd28c727ec45b5461932a517e4f788e0a8bb238410853bb905e17749dd86eca8b725c4a2cc9fd1159515e52d83e51521515605a82dca8a70104467813ea8a323c4450544f92722492a26c49528971874452c063114a265aa24c8a313de25ca479c9ef11e5511e5938b29010151160778080a88715cc040544185360f941e2543f8f460bcaa18c16302e2177aa08c58f088212122e6c391071204240ba81548b8b17143f485cca7cb110421c85c2a7a70c6c18c93d0a76f25044a289a6a767215c41a87a510f927664199430877b0ef49f08c4293ab504443e49c39342178c4c5c9f7131526962c48646933b1e542a6875113aa14624b6c9af12d910964a28940877b1db43ab8753084a2f1c3c587870f1a31cc63d8c4b0d5a202c4d2865b110e31fc4e1932d0cee1a0433e8b6b18da314c6338187097a1e542bf863d133a268c4d08a0f13c227dc4ff89d913ce21943a883bd0fc2207c9ad49c38caa19dc63649a5884a2f1c3c38c7b27ca4eca436c9e11385)) (q (ReplayFast.packedGroup 6 0x589e2d2811cac4b0dd40ac56238afe15e46bd5621ac4231fc40a8d8eac43201c4048c6293fb12944fe560d86265832b0fc8c3119d58760ec90ccac370c948215619905621cab0bc80d2b71584e20583ed2c2558562bc95b6aa172034a85561387ae0f643f8876110f958463bc95d4ac1f22c4463560d88320aac1ee560b88821662b04c4bd09d9581e1388390ac0b04240aa560386060d9ab00c13b06cd57fe40d87feabfb0c4c20283d4abf71e9c41d84830dfd57e625b873aabef08d440986c4abeb0c0c4f355f38e9e0f229acc3a526b11f663ec8872abe310141d283e9085957be68988851a21542618984052a1157b663e888518f555ae1f5956aabd71c2436255e99046279a98fc3a50616206c1fa931eabcf0a8417955e585421daaaf1c7ad10f9578607080aaabbf061c1e355dd96de576e41c935aabb308d419455d78af618eaaeac44f0d8d574e1248352aa470fbc1869522aafb04ccabe55ab860e0ff4ad555d1a7da1daa495c92b0fc1573e4c585deab9b1adcae5c83b0ffd57262ae84c32acb1e9cab255c78e9618e2ad3c80f0efe569aae2c08d0059570e3d6887aab8320c44138dc2ab3f101cacf55bf81d20862adecd69110a359aaddc79b26ad56e63be8864ab6f04ecadac6130bbd56ce1f681ab881606aaad8c6130b5556be3be950cab5b05cc0a955ab934e226c2128a1726761d249ab55a984921b62ad3c3e710c95696357883113cd568e1fe8d12ab431db43b5559f85564e3a4e9c29b07ca274aacec0bb0f1a566e15082dcab33200c4068d8aa8435084107559787ea10b2acac30713b1564e4c785deab2304eca0b558f8ed20b72ac6c13b1066505aac5c30707851f463e883c2a87305dc0ac49d592421f821e9c13b237d06ae3d682ab13a906a60d581a907a650e2ac4c81b0266171aac3c817094a1192ac2c5c70b8a560e40b8464ab03187cabfc5870b8d55f640d834eaaf704cc0e05579861a0d3aa9bc3f12a6d55de9fa91d685a30b443b5557584921e2c36f55738f12119aab8c4c72ab955be3d7876aaadb15e42d5556b854a0f52ab4c4c70c99559e14d83c6aa470aac1ed5521898e191a5b7cb6f2a465584a905565890614f29c7c3e9271d558e21e8462aac320d43d2887aaabf101ca8f555d8f1a02ec282555ba91a1b0aaacc3ed27b9548eaac95228bbb113c3bc88110af216ac4c0897b291a261c36185dd0e1211b437f55598d025482aabc4c70f121184a83869d09fd548ea919520aaab067498d5553844e092aaa8c19d07da4c6aaa7c4c7033a1932a91c6772a45553621c8484a85704cc187942b0b95552e22795498b56139c4b18980aa472dbca91869b2a8f10549d9498f931e275aaa2c4b50d51550e3d28835095212dc37f54f78f4a20d438386ff197b0a3c39d4ca78b0e170a065c2ad01960bca5b7cb6f29ee330a4dec9bd13e12dbe5b79520993306049ee4c8988020c1443989e514212dbe32d8cbd16de19f433b8681194e32bc64c882f0afe12fc3cc84711986271437686f1109a09542ee898d131225ac9ea851f0c8202fc0c38c89082a1eb415582f6aa83113ca06553f913227caa9ec1092a7705d40a95539852a1cd2a9bc2a507b554d614a8738aa670fbc1ed49c5897e15fc4df89c527aa25b44c786410a3e07642f155319142240c12b552f8fc61fbc2e3552d85e60bd41548272aa57152435455298afe184c99295278bba262c4d0552584fa228aa91c67d2a4333144428cc2aa3f0aac1ea551daa1a18f24a0c4011282267aa82c5872a09546e450891705f9546638693838ef24e0aa06c651281a27eaa8bc55d0d4954565089513a7aa27eaa88c75f0c8d543e31386a2aa1b4e94432550b8efe2192a84c2ab07da0f52a83c5892a0b11842e15503911e22e2a80c8cd112d53fe23085870c3e205c2e154fd8aba53ee26194058f125012a7cc09501a953dea778885198953d630f86a2a9e7105444054f18f5a4f9aa77c41529db1eb444054eb8d8653a62d594e3930626e2a70c789102e118436b54df899a191aa5ec96b1345525e3d593e6a8e715fc32a946d897a18e2a1ec7ab29c150be2bd942d897e18e2a06c5ab27af25fc4d053c98212054a9ddc6730b1e191a9c1c44f0d854d163bb8864941f1eac43d4a0392d2262c2ee453f8ebe14fa4fec439091127ee25e93c893ef0c6ca1649f5808a537a4f7c02f292d27b63bd943c933b12ec4ce49eb8536538a4f4c01928d9278e35793ba8b9b52f42e649e1905e50ba4eac85713a9277e24f93828ddf1abc37749dd907e4d124edc04128e527363c382e093971e349eb46c38d5a1b0a08dc03102351bb635786ec847300cc11c423b806608ea11bc033046d114601a845088a700d422940a7805e029a054c02f0151028e01780a2814b00bc05240ab805e02aa0a0c041028104fe020813e828701040a1413d808204f208fc031023d030e01f80c2818b00fc06240c9807e032212cc04304b1096e021825a84af010c12b425f8086097a091c03102450976021825c824300c4090411d8062047223ac04508e911de022847688e70114239447b808a11ea23cc04508f125f6501897c9367280c4d948ed941e23b221bca0f086d229e50788a6937b283c4de4987941e261a491ca0f1245224e4ef8892929b277c4a6490193be240247ac9df11e922c64ef88b0935f) (q (ReplayFast.packedGroup 6 0x3c427c97a92c6e007c9ec57b382ce5972bd8c09101261daabd7c5ef2c695eb6018821911be238446197ab9146001408e57a98da21192bd3c51303aa0312b3bc4b12ced5c1e1459706af4b143c06257a383b2030abd0c07700fe02f40128462af3f0764b15565580625952bcec7870f9158d60bb960489f713ecb1a45258a4a14c6298876aaf37252c4aa54978f5e14f2349c693292d5e660f99604af2f0af4053575d84f65d72a65c4ab0dfa532ab35c4b12cd55e562d294618422518430b57938d9e0d52bc8c1770bde0552bc7c043092e1bac450890304b55e360b080ff038a517c09e536b81f205ac2d2811d26d6185abc5c5f9021a0552a64c53529915e260849470af0f14e4242578584ee086c11d5783852a0a4436c57818a7253e2bbfc21127320472bbec4a50a725532bbdc0350936507abbcc08b01855dde2eb8ebeaeeb02549e75773889e3f82bb8c76505b958ee024804b2c755dbe0248109279e063c0a9576d86423cb47c883271cd15dae72d816b1e2135f63888d7caed3057c07b813caebb0d641ce5759aeb23f8424c8ff4a9335d74a4c8f46aecf05bc0b38e7caecb231c08e5763807600dc16f576181c25d7e04380a286435d7c73683211cbd5d7e19183251e615d76141827d1e495d6e01a80331e6d5d66250849d1fa1514610d9450aeaf0d04b924f67aeaa3e3413c8f66aeab0a1c13e8f4aae6b12a4b9a574981c2021cba4575393a224f41e3575192c613aaba7cd810e16361a691cd291a4a1c346915481827e520430b574d81b2507aba5d46301855d260519747a72e0842b92c6b50d765c92ba2d34b12315d0e0b0813eae8301140208eaaae7f1fb43fc86b70d72182c3048527090d5cf63a7863eae771ad435d8293049d53ae3bc844f29d55ce6297963cae6f26b445057358d6e1ae42f58488ae6712b42325731852a1f12b90c0392e415cbe385972d9e8e3a141928fa8ae57284449c83c2ae5309cc17757279fea1ef47c642db82fa020414882daae4b0a4412757239dfa3bc41928e5a93eb143c4fa57218206023c9e7571f934e10941e1571d8336065c01655a9903256a2a09c4ab282522964528616ae3722844999370ae331d4c3ad82f2ae2f25644cb57158f161b5ab89c1770be6055ab88c1770be65c3e254862ca8270a3ca09570d8872119ab85c5fb0c061ffab84c28d04e54e8e0b993a2ae0f088c12543d586320abc1ea57058dbe0a4c36b57038f12115c36f420d8092011c1065701898e192ab7fc57f0c815bf609d91d6adf7113cb6b56f98522094aaffc027049d57ae3e5822f2bd556be35b883b0b0e57fa3e6d4730caa56ba3e5c7cd0ea61f2aa4ac7852929278635789e0adef1edc28c56f5860620cc47656f382ea0562b78c58f0c095226a4485e2addf120c41d8604a8f3228ca3c564385460a9cb215333902e4ccab76c81904925bae1f9834cadd319cc9ca56e78ce65482b72c0e305f2028ca2c8910adc720ec37f56e18e4a1e743e156df8f3e4f9ab6ec84d0b555b6e4e88946adb352344d156d78d86139cb6ac96513715b4e33b887aada30a4c12956cf896211aab66c4b108c9278e23889e2ad970c2c3ff56c985360f02b63c55d284d07ae20181eaad8b19cc30256c384921e2c16c56c18622049c1a756bf8b125622b5ec4610b955aee2c79568ab531e2cad45679acf2118ab5cc325046d5ade0ab96b5821a042c3ff56b389861ebcaf248bf92ba22fab58c2a904da5abe3d482ee8a1305dc2f981548a0314243ac8500a91703a4a458554ad5b046cb55c39d119324cc46456a9804600ac23280bd102e0904b53c78b0db15a960ba828d06f20ecab51c6eb04b211e44ae8904ad431b2427b8464acab595444f569f8f821efc3b5499580c2017402c89950c2d5a761a08134ad3712dc39b96990dbd5a0625887852d015a6639c96978f061cda2a2c95d11ad14fe29f8544ad2b1e94441567facfe23bab49c13d001a095ab48c4ab09155a3e26389a4a6531eb499455e58f1a5792054d45901515a364a888caad1723c411c48b7811622dab44c49711454f0641f815127821832b43c83d0f5209c438044f38eb21da416c438f89e613ec3b54265809605cc080808104ca054a1c3c38f0fe20e1ab42c2952bf15a0e2da85bb0ffd2b56559866315a95a063648464acff23ec12c567d81da58d2b3dc43908c6187caa656798aba1212b3bc6d108cd59d608787feace7006c077852b010255349ce87a904ce17c4380567181ee0472b37c227049d59b6367824eacd71b4439d566980be016c030823711ee2324459811b000e028ab07c05f00b60024006960eaccf0d5c12d566586f60dc43ff56638472598647b88b2acbf23cc45780a2ac1f028cb07811cacbb03e408e565b80b601840428259014e516447e56598a4e17fc2425657919e5956461811caca7001c05256518476593e12d964d91f623bab25c8f7119159261ae821b04b558fe042963eac8f516445c56458236587c09f5643862200b2b20c085018d58fe06288b928b20292b1ec08d01da0352b1dc7fb0fda0e32b1cc81b02660d3c1a982910499509601e9424ac6f1b442355635811a02f2b19c81b27e21722b18c30726a558be07f813cac5b037406d9226ac57022c062514581d2037c8634557806200d401991448aa7154c02d8556ac533f9c7b086eb1ff9) (ReplayFast.packedGroup 6 0x8bc3624533ad0e4c6425594110a661932362c77710161b12c64c679318f1344b8e86490c96165cc62c4d3005913462ca84d10c8d630e11f822c95bb1adc56e93ceb1831fe43b558bf861a54da9afc56d26bd62f626884d32e3a00b409381bab1771ff432358b98f0e0a9416c58b7852a1ceac5ac2a10f0e1daac59d3192d0e62c62558484b15f1574261955cadcf163cb7358ad8f1a0b72a8ec4bd0caa5472a21c571288562ae209842ead930c141f096c8af5b204c49e893b291a2474362884f065135f63898d7cace7059cbd64013802659ca0d4c85b035127de3fe89f6b0cb059cc3242f583a60bd2bdac4b32f695e560b79794afa70584be9582f894a60babc7c27d2f1d5eee0bc97baaeff059cbbf5679894e59e2b56c1692d59271633289c4aa532094a9455b7906656daa6dc04d29b526763b9899ca75b12f49d6570387f25c0ac37c4a330dd55b6406956cafcf03fcbf3580d84fa6032bd1c08b2f4507ae33681eaad370a54b4d567b895a59eab0ac8332c29099601c82649283199c4a0540d8af65032aa0c8112a81628e18398a2b11b05d4c46581589466052c35c16930d5616e256985aadd70e94b7557a581be5e92bcbc0e32f2d5e9e06f97a68def0a3c37b57318f0e5cc2c54c167023958fe06c963ead730a04b5c5699896e5a62ad5c6672b55629e33a9516a7b70fac9ed44378d6210da454c6b3115108863598220914f1acc45349df81d6277ac0ec177303961ee255987ab0e30a4cc3856a1896a5a82bc2c4ab2f09614e2569852acdb0a4cb3644fb81da13eab19c12b2c655efe14897beacd70a4cb3557fd852a6002bd4c4b12f515e0614797fcaee31d54bb8574b83ee5e02b4ec1792d3927863cc89e0adc31e0cb705659894e5962b20c0d92c8158b606f962ca28b03ac8a2562582ea5892acec3f72b3956ee33795baaa0f205ca8346ef90521bba4edc15f13b5243e06e82fd2e96243ab86c4a52e195a5641a9694aaeb2064aba554d894a5532a66c4a729994e76252939ca6fb00ec9be58a58f5e034c17b58a385360ffc1e050f5839a074487a585586226152c50d3d127a606541ed5703903209244e59703054e0a8c0168311024e0d4ac4fc6630c7962769db83c6b1374d2443956ed86160e94b765899907a1c1ac4bc465004a02f2c0ec5f502ad1866231981d08cd185630a805f0c31625624f80eb112d624e259862cb12326bc4cb588f894e149c245588d86f60ecac45c5b90b821ffac44c7af2c79621e3d7988583de53e2c41d7170c2d62060208165114561fe10d8238b0fb0ab41748098b0f71bf4243587981de14bcc3bc1f729f161d63ac8542b0e71ebc2a05637896258dac38c6d1049d589e07c816b2c4d61be144986d82e2228a3e3c7870f8d60560b89814acd31d843b48546ac1f583cb34586b864a048ac34d459303d619e9cb8218b0cb16a4bbf54f7a9ee1cc2c31c1c72ef1618610c88e3122a0be2c2fc7530ec20b62c2ec8f711c9616e01e80f109f20204c2cc01f08c9615e48a88e2b04b03c4c12409d813a026c3b555878b0e561abc2c6f50a52121ab3fc21b2cfe5e12c2ac30f0059614e27b86d308c96146a3180c6b09f00ac1265587aa5e171c2e295870c1561363be84bd0caa139ac25c30706d6513c1e058498e9e1d244b5886d0a321edc37658478f5a109c43e5845833206549e7556d8cae55b2c21c4bb09cd5bae18596ea8c0b1ae435b87f90fda1814c20c4a7090d60fec1f8ba3172219745d5583fb07e35643328d96b07f19ac3308d5c85eb036c45d80c885db0bd43b082ecb07b1f543a8583b998e4c646e3583994324d5aab5c313080a55aaab9d5730a0960de189951eb06b1ae435a8466af175e2cbcc864cb067163c3448646a7170e949c558318f3a1bfab38c15f2ce160be2fb954cb05b4e34bc587feb05705d41ba8152b053265c30d53798a7e27f4bf893790f4e150ac13c7830db1609627c80bcad47035428596a2aceb1214bdb848882230444b3a582389c6607e042981eb0431cc4999c7892665607e06c80a4b03b1e2436c42cb85961daabf4c50d2fd1606e10d8256b03300d424c941eae8f5d1c052581789520202bd2c08b2f495ce60fe9738b02b214c30e5813894e14ac2425811909a186a298d63d29a214c2c07c52f01de0352c06c6eb04b9602e46e8210aa7f0a8416c42e1aa7e215216bc2d70eb60b82b19c0210036004c0139632b01311dcc03c5cf0c59601634e87c8828305042a28476b00720f439b46f78dee1e8c39c580182fa0ecabffc4772f36114abfec6fd04e55fee253852709095fe62588466afef092cb8a824eafeb05f4bf9c4b70c595fc621c84a508c55fbeaed87ad27665c2417757ed810e0292bf5c16703a25f4abf4c49308e55f9e0b081c528be04fabf2c29501015f8e2c4864cafc31d642a357df810a5f7606c80c4afb75ad40aa57d986fa0e0c3ff57d789521212beac8df04315f4e07b977e86ef07bcb1a436d86ee0db43ff57d18b121922526ca4d14960202b44c0452d115f3e009801b01015f36113831caf97004400c808086870d0c19887feaf93124c2868554af5f07ccbd757c782d20c8c9b888c99192048abe2c4e501495f0e21d8464af8312cc29385eb09095efe198824eaf7b0a5439b57bb826a0ccc1a287feaf730744ba157b78f4e1c02bdac293007a)))) (q (q (ReplayFast.packedGroup 6 0x1abc3cb96dab41b4d2c4d85a0b86160e941c45a078e4a1f12ceec3e533ba542aadcc6572b714c8e0c38653264624fc212889b1416681ad04c3f7085d681e432874131dd6816069820ab407224c4715a018ec20b72cffc5490a35631626898c50c8d67f63b4875f04d60bbacfdc2dd2c7a579acf0c78729ca0a84cf059538d5e654acfcc70d2bed0f5e1f683d68de31e5c37859f787ea0e9421659f5833a5832cf9c30532695c6e142971aaa5311c4a9459f185425abacf7d34b2bbd67b60dd81c1011e06b2cf5c7e70d6a4df41a659e990721044a4959e78cae4d4aca6c31532996796b1e82f0b3c7064c34558cb8542632acf0d63d05b9677e266868f0c951a2e3459394b3bb50eca2059db860e6766b0a857933822622cebc4ad0a79675649c999b265560cec19875f27cd674e3b4864cb3a300ec01c8352b19f05ccc6752238cce5452875d223233e0734875542f8cc650bace0c9393381673e41e9490a6934d24a1659cd8ade4dcace5c7a32811029e04280d9014d62d63d198b4b3931fa430759c78c12181c2c88486b38b1abc25f9952b387215c3d69408a7cf1a249f343cf879e1daace0d99b13c966fe18683ef075166f688191bb039a492a281c55f0986140acddc4ad08d566e608a951f830206ea60bc18732553046608870d182d0ea620f951e825b0c2c09683a9069d66de3d286feb36b12bc235534da69a610aa29c88f02be514a34bc8370f5a1a5a441c3b913a11a5e34b8882b36700f401d86de87af06441eb59b18f5a220e2138882aa8315ecaa059338b2e55a2c64c5793265083633c86490fde1ff4cca8421041a63241c455b58af256d2cd7c56b0f0a66b62638504b3571abc3cc84bf13a166a610493a32cfa06dacd3c7252d0d57a635795e8b34b0a1ca1059a38cae194c69d5989860e2034cc459a184e236c2c66c3f931991076341841cb33f04540dc599dad0e2edac9ac80d0af264d2299d8b30a661342ccdc74d0fba0f02cc4c5793311666632e94b2b32f1e242815995806e00e40dc55d78ca6575ac77c65331dd54ce1869532b327113cc215601906658020d3c1a70835640e2508554883b1574c8143d9883a0f62c6cc30d31b1664620e93ee8f67113c3d959638d4206ec3089962b31f12ec4e8598d91fe096aca2c5793289662e47988af2ebd66264199352b30f0964480c90111c566163849686b307012c0268706b303095c48088d2b0bb617411d568bad16237ab18c8272c6165fe329997ab2fb5c0c6a3597b8cca50bac94c57b325165e625e84eaa8b7516c2aa597787de5552cbac19d2dd165ce0629971a8ca0842ba3c08701c25d1acb7c0f9023565b601880350b6164460c39910b26b1abcc9a596b899a19d432554a7805200aca5359698a9a610acb3c4cd280d651641989e6a9c7538c36347b38b626514b044773889e204435684bd0ca21dcca46896313a24e0c3d984e6b19309acc6459658842581acb1c1150b59658643689e0b2bf1dec361595dadaa58224ebc5ab1306275acadc1930cf21922cacc6af0f322742cabd37f29a565562c787feb2a71e649f156098ca25822ca8c67f02a2081aca7c02b08ae6372ca6c317005963063d784cd0cea631c15498c0ab6315e4ad8594b8e9e0f1aca4c2710711651e41e82710719635eb4398d7263141b61b982f2a0d741b426f906a834319e4b8084d1034165160508115037d650e33c994183265c02c9fd89d325564f614682ecb277081c10493a3327359f40dc5937927618fc3a589e6b26b20bc4f358c3861e630ac99c6130b5964c60818134b25f26844d389e7084a1d341e4592d895e118ac95c651321164a625f863eb24f49bc86c81e52325630e15198c2b217130cc855925ac7a06f2399c03b006e0b5a211c7ad08461ccac90c43d324156d641295b4b24755d4ad499218962118ac8fc55d09861412c8ec0290359646e08881acaba72064ae95071a5ba1384838536d8f0a4db2c82c651320957d641395f4a1df48a487781cd2341491625d84eca30f48ac8ed81dd22fd460e3c089d0a19f433c0f29186a197432c8c181e524896466084982aa36f10ec26a50fda1aa463c0f2926aa14743f48db81d5214543f60e881cd21f943d687a92392302079486450f5a1ea46b40ea90a0b22f02ec0e05915a23a44f40f2908cb227414480881e5204d64462bd8665097e1902c87c66513f564360ea909eb21715742a144fd89ea13f43b559059022113cc8299098af612f431f5907924627c28dac65123696416b6c86c6b207130ca0359018ea663fe3af84feb1fb10ec23458fb895e119a8dac8110ede1c4c2bd844f097a1b0cb6c863ea1f743ec92181cd236960de20c9836b1c36374c708462b1f310ec23158f7838a48a2c7ac17b026912060268481005963ce0bb8154ad5f09c4b575607907a581ac60d8c10c8d63c63888dbab1df15ec31f58ed8092011c10558eb9b6e35ac32e8da4b1d336c46cf865d1ac9639e06a952cb1cb4e1ca38860eb1c75c1439c86d6b1c3637403f84b104961b62162c7750589637e2bd89e4a7df1a0c9f758dd8dbe5c1412558db90da1bc220dc31308360f72a03c7af280d6366155841d07b9635e14a84ab0e75635644288871b15634e13898b307220e2401498d182ea0552c67c10102a953c633e94f0b19b02ec0de58cb8f461e1c3e282d90e12) (q (ReplayFast.packedGroup 6 0x222c403859b110a209c18383571b6a650cc999b09361a196c09d95b71d6a263ac9bcb650b9e15e41fa888b100e166c4428827060e6b9cc9b856b34c66ae4d86593787ea15e42e7859b177664dc3418d69333226844f386ad1f7636fc1f29ae2b4970f94a85593787ea6a04d214b65b26e2214d258c69100e209c9948c6516ca15ecd735a4b900e209c44596e7362a1a4cd6f869718d63144d258b68b62b5b9c4458807110a209c63e8c6f34c615ec33f9ae716d96c3e149834ab26f201c4428827326e222cd87932929de196c33b9a1d36271e7cd88c56b0f0a1f22d0ecb9f343a364ad87da9d1b4564dea789936b49b1dfcd265937adce221444599370af66c2ed4e8db4b26f222c4429b0b11160fd4b738807110a209c33f94a9361a0ff4c9b9631163636d41f29a4918196c36d4e8bbab6170fd4d3186a50d462d245a2856d0ad2189c04083af0865690e209842ca6531a149944c6598ca585633b94ee9b5315e44038827060e2e9c5898c092c2a5c0c4c49a431b516c261fa9a8108656ae6d5c86a8b60f19dca9086470d4a69cc2669b0580fa6be2d81c56b36031e7cbce5aff87fa0f22d7ec57b0af2365ad24c3f534916ab61fa9aacb5f7034c0d2534d89764d32d7cc0750ae96bde14d993eb5eb10941e35af3935a2252d78c8072706113ca8c87091b6257ec6ae9aefb0866bb62a487cab5d7139cd74c5490d4d6b9e1fe9936b5cb209c021804114d60e641b45ae396922d1463e9703183d6b860c98204b5bf19f4b6f564581ee5912d25c57b34956b7625188a4b5b710e423255f392724f54af95715902e5c52d6cc787291d6b5e3d08540a3071e6c8c155d1b0ae083aa40c7a12ba14f660b2948088bf205c2e585c708be4f62d6ac5c70b9618a423255f3abe61902d69c19303756b461119870b31f1df4cc75acf8ce653d2aabd5572d1d6b363c394acb5971a94354867f357363fcd5c862cb5931d7c2835ac7900a0c1c1cc82352d920f84d20893ab58b18443515ac385361dd44e85ac18ac66afe34186a4b57b5344a725abb895e172ad5cc17d02f610b4d5bc1f9037563fe3c2856b096e12bcc7f9494aa2b54544395349b516198c9a45ab5ac7a0bc41aa9ab3b40e4d8aab2c5630d4e10cca5687cb0eb25592d58c67b0d495596ab29699852a5a62cabd40f291e15c42b9829532ad6a0e0c9867933c65f44d415a65b4ca0d9ad57c4450b956ab61d88432b5570ec4a215aa98c3e5272d53c0d308261ebcaf35aa5882610c2d51c5870c3e5622d50c425143224fc44d857f0cbe21cc3a38640b53f02fc1785a9d8ad669d2d4dc60910764e72d4cc7a305e16a5e20982eeb52b161c30f86070c121f8c41d939d0b916a462c39a90b52719e4be85a918c3e5bbaaadc947109a556ad47c65b0d496a363578258b5171e6c3318872b5131e6c3348872a997158c33a86a4a6c31e8c339858f0c8e5ba435186a50eb21da4a6897890c4a189c2b9948f05e20a3c9b094cb1076183ad43d79d0f8a1caca215a71b4e269ec2195a8585420bc2d41c679032669cc351817b03756a06d39817d0d4569fe3ac875f0f8969f641d87a90e0169ee03b8075076569e6bfa86a6b4ef1f2cbfa86a8b4eb1e14a075a738d46624c3525a71adce19cc99c86a30d4a18942ba5a6d85421ccc3c387a3281e523c16c947734d969bec5e93bab4db0a4ca215a6b820663d2d34c56b0f951c0e3ce8702b4cf18443535a65872610cad31c56b0d4969863cd9a2093af1ab422789d6b467104c10358bd8eb21da4bb1875f09e651dc11f98bcab9319ecae45963b2c606f42a49a3286131acc18488ecb4bf02c40c781bcb4bb02c42648504b4b7104c9f75a5990761822d1dc17302ad580e1cc9602aa2762fc3309513131106a632281a8ab971adcae556e38f525b8ab6ec8072db962fe41386130cc2564298dc19d332a4c6cd1d81bd00320194c5f80bcb4770674cca81bb2636006cd1d5a57833a66540de931b00ca02f2c9bc307030e6864c9b973c842b1ac435982151e25695646e8212b4934ffc3b09a48b4a71e1c3e25a51a8760f02d27c787089e57544dc896509dd69361f289d3287750ec4325a078f3a681ad25da19322169263c387c52f3a12d41fb9a390865691e09a807b049d69163af82f0b4871ab44f2593382b64fd4c995a41923a0ca2d1fd6c102b5632640398c8b47b1eb41795a3b80ce04d2d1cc3b1075e02042b787c8b46f11f42215a358092011c1015a33814213aad18c18903160852ae5c58f2b9568be386877b136d5cc6148985f2e6154a625f9528842b224c10a55c7940a27fc4f393fd2b8d085647182138426015c10a5a2d8f06523ad15d6b502b5636ec6d898cb4530bb4147952cb3bf064ccef5a27ac7a61e42825a2582ea055ad03c783340d688e9b182eead870a84b61573dae7a0f22d10c29b230712ec8c15519900e5462d0fd7890c1d68761fe83070af6061cd0c864134371d3c3a5935126751a663d58699110168661fe8307030e64baa50d4a1298d685e1c98430936f08d4afb89b706595d16182829b046a0f1cba2832cb42b1004b645a138e1268461c988548e8b1004d0896c90e8a4d42d08c4010cda67045088872a787103c9e153d78ef6684231cc5ad27ae18e2aeac7792baa4e0c117870930be1f12d08c30507c25b2411a97acadbb113cb6e9382b41f) (ReplayFast.packedGroup 6 0x55e2ab7c2ab2add62f62bf865d28595efe9ec80011149590e32e87cc974b0fe40999575174a574c22c9642af4703dcb2a56d5897a2742b51c65b0d4559fe13b967eac631deccfc56118ff667aaafbc85b339557a63c4994ea6db21649b655cb81ba5e8aadcc67b3521555e40b9556aab720acd4454a590b2572aa15c40d33e14e0e40896108de320a437843d788120f5a281c7850a054d8640893828d1f1a3ccb3525b8ef657da7fbc4b72a6934de11397be98d71faca154c5184fa5a8a624c3af361d311e1fb8432981319fca7a4ba58f160fe4099957504920b7cae98459015e61525acc0770e75283e3bd95f7046a5292495c1672ca90c26227956c842b113ca07948f0a921c24c2196d52705065e10a88070b36209c1838197061219dc35195610c2260ccd849a8112561e7c9fb940b07f61fbc324864703021d6421983df2b161f1449d84250e1226d45058855073256e46239935189124ae33b9833141d191632b998886d310cc3e483af35550c260cb83090f3e4cb4d6f8807104e0c1c9ad841529de20d4d04865b085e0f7c4c796310cae1df44328a0506d269346358bfe86d32e74c9a8ba48613201c44581972652209ca78841529de196cd0e9a0906120f946048da916b10c264458807104e0c1c635898f174d08ce32986571a6d065e1198309299608542cd888506ae64dc1b481970cae2e1c68e892b18a234d20cbc357110a166c10a8233061264dc1b48197100e209c18386450efa2194502892b24b60fec1fe843117466a04d3b85790c261a747fb89e6a4b70c1cd2899892ab524aea6593608c8b2e1cd268bf086d3065c1ef83e307ca10cc52d8a5d17920ebc1d8995728861d649dd9a76832f1e8c1fb878734da0a84219948f355a05f40bc82dd05b21a8c0dd80af2e76065c322925a8613221410a99a30466201c1ab87a306120da469d8bab0efa693460683f70f0e0a84bce82d905ba52b42a480a12c7a693c1789ab31b590da610a8807110a209c183857b1b522e1c3be84bd13ae2ec43c19a07295a2edc5c886af0f325694b6d89a1140a64241df8864861308cc44282153346201c4138307082656dcc5583df07ea0c24d7e892b13ae1df44328a0513fe57a44f3934b0e9a4c9c0c093ef06d236b4d038db086d3263cc749a071ac219746cd4309846662ac1ef95b708261e8c4428215334619fcc7683091a762c64606877d0536542c50389ff291a258c9a59af1264e36b40c08783040e503c3e281470e5e510a184c67f0466104c218839331560fd41ef95b7042a201c4428827060e0d5c2bd892b0efa219450289ff12fe51acaf489e727fa0c24cb69ae50d6264240c0818b0312081c4478137028e23f41b483b304ea0962495cc4d17e2569c50295e913ce35143569a071a8108ce442888b046636d410a8d490cae201c2cd882706ae64dc5dd83fd349a307c1fb842f08660e4cc5e8da32c4a04ec75a892ab17b0fdc9dd98bd34e164de0c999e30cf2104cadb9b09327508ce442888b104e201c6d48bbb0af608546a48657168e2d0c18384132b6e307c14d83e52a16263cc9f8a0513fe196c0c0818b03122474a3595e913ce0c2410386b1026e223444a88dd1206084c77f83f518fa0e64194836904660962507db070d461a94d3987ef096601d45078574ad8719cc352492b860e15e409d892aac6308545c18c6b1a59556e14d8c0493af201c35689d7089e1de4aad55b787ee62aa5e2c3f52d852ece33f86a2842b6a7410a498f8af6194cae388650e7e1d044f389a126490856445898f07c62f1410a8807104e2ecca7894ef0cb631ac33b9a1c9b5315ec3299ae69767222c5e28215176658545d34bb391162f144c783e3042a201c183857b0ca658c41fd93b317665674ad28b59140a542a632c835336d2f169948215b53a2f1410a888b131e0f8c4428db517765b9cc538da31ad231463358c6a978b08544458807110a209c2bd865335ce6c3210ac88b110a650cd85888b131e0f8c4038885104e0c1c2bd86532c620fec21783f7353a194c2bd81c3168e2d0c60f841d2a1635a450289ff097e279c9fe863f0316062410a4b6984ce69f25b3c9a1134e279c212874d078d2d96257862c931f263c5b28bc50ca6222c4318da929e231945b38c6b0cb619acd3186a50aba31425b3cb6716d22f0e33b8bc29b5322144c78b65178a194c431888b16da31bc63e96e734c631a432d8c6a978b2d944c788850ca6650c9948c6e9787502c3f7952096cb263c5b286531116218c5e194f129de196c33b8bc518d66a746c94c6b87fa201c41399da978b6a745d34bc3900e166c4428827060e6c2cb739b090cb656dc5dd8da307fa67625b2c98f0b3622141fa86531116650c5b293291b692d962b59aca931f263c5b28579100e209c6d49329178a1e7c2b59a632f3a196c33b8c6b16ce69345e14c6b860e6b9cae39a4b16a52f162cd8da916ca173c994888b131e15e4403882716d20ff4d269ae733122f1463583df0cee645cd39993382f61a8a6d4c98f110a222cd4e8c7c931f2d944c783f5265253bca54865b0d0219dcd89888b100e64cc5d39a4d1b5164ce4458579100e209c1839ae7171a66644d0897f13ce63247dd811507ca645c5ac58ff9fee50e475a492b92560d9a4c7cb650b9e166cc9b898f2b6f15ac35498ff355a18b24c7c5cf0af2))) (q (ReplayFast.packedGroup 6 0x221c6c58cc30af6194c41683ff060e279c9a988ed127625844d083df07ca25ecb9e8c1d030262bc3d98d46876f2f0c44383e9076e57c468843e997861e5c3c98d051b850ede4f8877707722f0c35688010fd60fa42bd8653110e220c6a38b771b4220ac32f83b72bae061c6678bb8876f268444d89e71412285c43283b710e52ddeae48b771b862ee44148667030e1004c4d95d6910727c43bb8bc30d5a20043f588831b422ddc9c792231771220e25e882b0cbe51cc3e695151106268a9c7c3b9178627c43f587e90cf62ddc5dc866708025504439861110525bbc6e143e99786206cc6a43b99786206cc6a8bc313e21ab4400857b0eee194c1f4938f0cc61e6c25f94b31346226c44389d114120a6c4328c1d07be0ee4c559349341220b42068b6ea71f4e3c5e143e993e21ddc5e186ad07d24e3e4438d6687d3194c2bd86630f3612fca5989a3110e2744688829907d24e3cafe83fb08122dbc4169348aa9f567c677540b860e04ec4199592a7871c2c9814d0d8cc251ca5e1cd7d278627c46e48bc3177a206c6c788190fd2502c1ef83e5184234346a594171b6e113c32b8dc90ede4cdc6b5854d32d225844d4938326c2311c11787b9258a0b5c1d783b130b64b32a0bc1873256268ca4689631b093436a0583e51a1a3082a05cdc9178627c43b78bbd1036363c400940b1b8e1c2ca888d4b2b3a3084a0b8be7198d544632b9361290a2192a05c9f10ede206c6c788011a0a331c1fe95111a96195c4328a07291a258ca0555119a0a331ca0b959d1841505e18383fd1036363c4f886ad10021fa414d89d3264624ec6db95210ce665146d2540b8ede195c227936132d21c246b596872bf6331ccc48da497871f8cc238bc28f6715ec3d94d7f87ea06da5e1c81b1b1e372461f8db713e22f0c503948d12c636146a58d7f2787567c68a4d85889e4d843db984c9aff30fc6db8dc9178627fc9fe8a071036363c32989f10d5a10746b584bf0f2a64a4d618181319a30825e1c81b1b1e194c4f8877710021fac43283d71a2a0f94adb8c20964b104c5e198aa93e320644f88d7f1b562c9461fc7e932b52c964f888191afe36ac5928dbd110e30fc6e04b2593e220646bf8dab16462c94cbb8d8507ea1e1c40c89f116462c943f487e70fca1f8c1b4936d99ba0d0cc2f4d8593e22064683881b1b022ebc6c28d7f1b561fa460983e526da542c32b9a9d1a7d4db61f2829b07f6281c4ff934b13a65104ccd8cb903021044ab48dc11a7e460ca658d5e9aff35fc6c2c3f5085d35fe40c89f11afa37044438dbd10363604329857b10020fec6bf8baf081e102465c8d07105a0c1c9a493531abe0f943d085632f3a304a6bfc3fb103227c46be8dc1110e36f440d8d810ca6199c6c28d7f1abd36161fd857b269220b42068cb89aff1e842b1979d182627acacf8d069afb1f8c9ad4d0d87ea02ec0e0834905ad27c64f8881910361f8c6864d0f8f464db2686c88526b6360a685c415292534161d2840d19d533f625582930e7533d61c0870699d71fac3f1994899bb0fd42194ccf881e67da643d54f34ad30fe3f487e30cee5444b6949f1910a20643f1935b2b3e27c45f3c40d33ed2f0e19f843096ef0e949e149f19976065c68449879afe362c3868d8492fb35f4ba746d7a82e33accfc8b771a1a222c4428d0b1a1e6b7ccf48cf5190e15e44128613027625f436b85df317e196c3358cfd281633743f79a1c92fb34344428d0f1116342ca0b8ceb0cae194c6678bc319f91b5e4c4889912fa34344458d0b110a343ccf48c8733f22ddcd6f8cf50276505c6758613104a15e440698c90b56045422299f11a0a63fccdb86d7187e0f7c1f9950b17cd1b5e4458d0b0f06261c4f88989282e33ac4428d0f35be33d430988250af220344f299b7060230fc40c834f34261b5acf8d41719d634344428d0f1116342cd6f8cf50af226244be898d291a5b74cf842b9857213b2d38c9fb2db24e0ad27c4a909116876266868d0c8d51563c39454b2370274c8d59d9821264de04a81acadbf04bc2e25417b43a5b7ccec8d0f0cee33f433e8cf50cb667e45bb99e90f3e321c419813b1a1a64dc3548611282e26243e493d50f0a51cc667593790065b7ccec8d0f0cfa33d4cfc8b77190e04ec33b8cfd0afe64dc32d85490ad6333c3e6865528e60f7c9d689a1014206f40e093f502663ad4afa8c3eb26f1df4c9b8cceb497205c23085012e0a4d7ac9bc7710efe1ddc6858be71a0a15ac05d9936adbf676468799f916ee693c686888b1a165b7ccf48cf5190e04ec351862b02b2475cd259a7119f95f9625a97e4b4e36764b0a8d0eb49f67e45bb9a4f19ba19943358cfd306633d2d27d9f916ee1a4c9a78cf50cc233f2d25c65534c6333ad20c4cd35f5552635286a30a921844aa459f9b3f26876685888b1a1967e6cec8d0f0f3e4cb2cf8da9d199d67ae1ef98aa828b05141d6838ab3b71624cad59d9910a3432ce5c8170db162863c184c308c26282cdbc303102a279234ac1510d2a034ccb3c4210415277630f858713b9514613b9450ad27234447f9692b2af0214061594f89ae5fc2c9fc3f107b164ee22285c4b26f118428059098c22169cd7558a18abe13fa1ecc2ab03220f624e5c78d054a0fc44e580bb08c20904c508506b1d30674cb55579ab4e0f9c11a9a4114090fbe1f781331036) (q (ReplayFast.packedGroup 6 0x352c6c78db7057235ac3d085632f3a308418489fb1a1a196c6d283f52ac90c2622786570eee268c44d948d12c628249c196090582219215cc44f0eee643c33282b7134669c4a4689632baa58241608c20856f1994b9e4215abd608541fa83b70692206c6948bfb056e35e418483e505710c2640d954e857327c43bb8655100221944ff934b1036267c5928b98856f27c43bb86ad10361fa4ba79337317e656c6a78cef17320a6c3c9866f0fb1085618489f10eee0edc40d88010fd20ae449e89811346281c1fa82b7077e21943f4881b076e0efc1a48a5914ae0ee4aaa821517d10ee61db834917de302ca5989fb0ac6196c1dc434990321fa43f387e50fc61e1c399843306860ebc1d8922330be510c2b887c533061cda10ac7e910360edc1df89f10eee20043f387e50fc64cdccad8349042a2fd45658ac926d90856227879b097608545ad84010cde556c4398c030fae19ccaa442158f0e08521a4caa9154e2e145f78d1b06d210043af8348877f616c32b8aa9154e34e4cad8b8517de0da499b8c8708021d7c68d8349aab64eec69942b793e21ddc1db8819103620043f583bf0a9215c42b9856308d627b415b86a70ca650bc68d8ce113f60f5cc6642b793e21ddc40d8801190e219440d8c87056627c43bb86ad2636334c6708a8d089e1e6ca69934d06920adc94c4c878cae4c6c66949ed87ca0a6c32788650cae2f9c64943bf93e21ddc40d88010fd20efc432985b0cae34e4d4186a526364cdc3398b8519a627b468d43bf8566206c1f283bf30b6195c669931b1a710efe35283bf13e266243538673190e65249fdc6110d51321e3f587e927f6321a353c7eb1ab634041eb95f1175256ec65843bf877e662433a99b6877f1fa499b83b9876e27c435386112a3e34e4227956d2aca365215cc30912c652344f88777076e1ab43f483bf3086113c9c193610e122c94c6d82b9319665145c783b92c321d1cd7684e6ac33274425c84bd1ab6191c9dd865b2c32355aca2d48d13e24d8438498ff076d636e40089f1076e5234aea93610e12113cc6d8bf531ff158c3e558db92c627c43bb9aef076d0ae64b184bb0572460aaeac78707e65752c65c74f0571610e1df996907ea2a9c554948d13e21ddc1db86ad10021fa4c2198cb1a361e8499b83691a722fbc1f2886513fe4d2cc51899f1926333c5c258cb8f36274425c84bf1a72656c9dd8b8513db34cc200955a877f52344f88777076e1ab43f498db0cae2aa45538d3907ea656c99b9977170a346c66984010f36610caad89d11a6612e49dd430993e21ddc1db86ad103620043f48a1514224c84a4689631272226418485490ac615ac1df886531b627b432b8aa9154e346c69c83f50f36656ccbb8b8519a61004c2189d132ba0f12c21c29b31962fba4f6d48d0eee1ab46948d4f1af20fd425d879b317e4cac677829b31962fea1dfd3d513e21ddc356881b10c627b4694974f1a9e12ec6bc879b0cc618f4995818105320efca998cee93db0f7c4f88777076e2004c218d1b089e4e0c4f684ef045e2fd405089ccb0870f7c1db89f110021fa43f387e50fc650bcc21844f15522a9c69c997719a60f94c7f584387be1ddc3639843045e2aa45538d3932ee334c1f28bef30be0da2184c3092bd76a741db4309942a2844ca2948d13e21ddc1db881b10020c24af58bfb07ca553a184ca151422651443193d5142625fca4689f10eee0edc40d88012bd60c22cdbd59f1a01662632d89fb17de0f94cb4d59f19a5547e1ef89f110021fac2bd85ad0b5604542278bef07ca334c1eb8b850cce547caeb430987be1a94354865b0c220c24cb4857b2bae66e42d659699a724d8438487ca86130f7c98d867332920f945f7830918056526669830919f1651644c8939291a27c43bb83b70d5a20043f4886531b66514ca4865715522a9c69c95eb266e656ccbb8bef1a362e14669879b053610041e2932b32bb060425c864cb29352344f88777076e1ab440d88010fd22b8c5708d291af257ac99b997717f6353cd308ceeb28b69d41db55eb87e657aaa59cbf51816198ca5955ebabd6488ac7fcbef26db4db41b4574f876e206c5708ae307be1fa43f387e50fc665dc67783e517f64db4ba758db876e206cd4e985ab19b199c3318b8eb17f2b8c5709976b13704ec22791c2b0b7194c32a8d2886d31e1c1b4574f8f0e2b8c570836987e60da2b9ed4b30ca65432ac9c40b292554562b586a8a71f20b4439538b8e6e1f2a9a8c57b089e19442d852238f0e617c3e44bc38fd21f8c33f860e8d1f158c34747d98f3612ec4e8893d142a1f641e04883889e65749c143b797860edc3f488871b664cdc4418bc3110e0edc6d9881b31aa27c435688010fc6359c3cd959f1a22488c6d085790cd24e3c60e829b07ca4d446618d05081a370c9c59a0b08e204dc12a98db0bc54d4618393510c9d4e3eacf8d1107e662ac5dc840110e6284c4f3830726b2330a911d59f1a221ddcb738d470cae488c503886507be0f94d378c1ca44712ec227959f1a221ab4a46896334424e0c2768c1d045e02841f982d696ef152435248839786221c1db8db313e21ddc40d98d510021f5c4158da1267219ccb738d671a8e195c22784bb2a911e4e200954e87d31c2c5da43b98802567c67043b7978627c4400881b07720edc1f488872b3e34421f4c6ad0eee) (ReplayFast.packedGroup 6 0x187c6b3955b1b41473e336866f1b424ce46b34881871207c41c64427a96613346b3875f0cee5b4cc1988812ac21fbc41c8da11b864c5c3248cc308e2109c5dc93f50cd604ec8e754b38cee191c3f787ad2da521fe33e887ea9230ff4aca486faf3611da28fc4bf317a52f428f47ab8f56151a435c0a1333d0f6640783d91a220c1418f959d183a1dfc1f2829b08022ee41ff8cc310de21c44359943083a36cc6b3898f097e63544ee8da10afe5b6cd0786ad1b8636f4c5988172bd10f6615583ed2bfa0f6466184031771515e98f8c7a878b362cacc83c507ca515a1e2c3c528af567460e43c5913224e414d950b28ae194c0c08db3078a064c2008bb8a8af2264a2b8cc32922567460e950b0ca636ccb739943314e36845dc8d6708024df45f38c7aa92326cc5a08b3d07be0f941f18c1d18f60e943c680bb042a0c2cb7696c1069a36f4117823f0eee1b1c9e884450a0d515e49c8b41167a20b4183864f250a0f8c60e8c7b2e0636f435689e531be15dcab48db28793197c2bf9aa12be60f24508874910e551462538488a83b105421853fb860a203cd284d59905e35629dfc82910e54ef61379898a6fb5b249b6d3312ab54d36332863ca6370fd499e4699b07a6a2a277c4170d3113a6277874109d14c2e35b86b50e6d4bc63be865532f14b66503948d24b54a161f298a2941b1de4506443f8e0e1c0421f98b099fb0a8467e523d852a0eca8d8c293049943de87b923d039a46c26bed3fd264218f431d87470fae21ca6acc7992779353e0c895589a0b12fcc4f4cfd8f5a0bba643c08f0059320e42c995496ef10341774b25845e4e0a4f9c4010cde21ca4f8c79908e21abc474932b277e259cb7b89e093db085401d803906a1275e3838cfd0e01206e02194509003113438c86c287731c344f04349830e577c3ef863a868b15fc0c38640843f087c32042158fc64d6c10a433f911635da10fc9a711b607b210ac81b13da0cfc10f8d2b042a222cd4e8d8c843f567c40d89ed067e08541a28aeb15ce087c4008cf106920fd45f38ca3355a10cc4138393075e2154a2193fa869327c440d89ed067e1ddc40089f3113224e41a287e907ea0d245fe83e510ca19546bd995b173633744e983a519450d1640d89ed067e08544458d8c867f087c4f6821513e220043f4877711160cfc32b834513ae35a499b83b91b69275e400821513e20cfc2278657043e4d844dc89832b6225941a2877713da275c6ac8b2507723572592c673277612e45bb84e693af200410a89f1067e113c32b821f26c226e44c195b113da1fa42b1933713ae6ac46cb49d78af60efca7588438cb6699a19fc33f10866a744f6959f19a90cfe4218215111627b419f4843842a065c4458b2510862f9c5b74843b53a08540cb89ed17ce325240cc19707ca2f721dcc57b26c212f41dc83be8b671e1cacd457d898e13fa1dcc9b90cb653ac4b2898332124d4219fd59f1a25087e2d98c870e1227b410a89f11032206c18f88010fc60cfc1dc879d2922660c37f8c8308da5c3410f8ae71086213c4268b25173615f41d8836926fa275c6b9862725b21b0494249d78c5e588c33095271a1915f657387cb04ce510a10fc44f0af619543bb871b108621344eb85ab130225ec4bf948d12c64ff45029383309a5824c958865043e0394160998b046d0ee63bb870d1a8a3624328857b089e21342d5898112fe52344b18a05270657541dc9608867f27c410a870d13da0cfc6d887e90afa4cdc6b2457d93e2085438689ed190e0cfc6a2881b1b12195c2278db10eee1c2440084bb109a69fc9dd8d9f2ada26044bf948d12c628149c195d509da0ee643282c118350cfe682833f13e21f8c3849491042a1c344f683b92b3e340a1dcc197334232ca19fc79d077215f41dc8c871906195c4f8844f1032206c3f1879d0e121bfcb869983292227b410a87e9109e213432392db260a1d643b4833f051a05f43e192e528865d8ca2b457d990e320c32b89f1089e206440d87e30e121bfcb8689ed042a196c339857d19f6065c655884f074a4b6a682c9ed10362b9c38487e30f3a660ca488cdd0f960a34d554cef8ed213fa643c5b30f4616cc38494948b6708544f6870913e21c4c40d8d8d0e1a3714b43959f198a065c689459d898e1e142b584fe8afb184c41285dc868b20044f88215068a1f5c42294ea868b27c4227881909ae206c3f4877926c226e44b29993190e5b3c2a484bb09da0394a4689f9130620041a293fb29d50d1610a831f100215f41a285b310aa05a408d88c311be086492b4345842a21442ce92db068a4562643c549261663f4234846b297e1aa2641cd7d13da206c69582152b3e33540cb8d0519292e4e20893b293db221410a479390e24bc2066c0cd0a7d1cce3998b950cbe2e4a399c6670cda35b2161c2c701c60b0a353cc810cae320a1dfc9fb2a82268c426948d26c10ee63f4819d33a654ca1dbc7e90fc65b12184c16d043250741ce42b98f3a1e1c3999a86842b35f44f88777103620043f582151b1e57ac6a58657076e308415c8bbd07ea6a0c1eb8db71a2a12f418483e531de21940c08a07140a258c4bf87b2876f0edc1f983488573200440d89f1076e35f410a95eb0572363c6a5844f0cae2d445a6877710320fd4a6595551ad6345425d83e50536693443292e513fe5c34ca9983a8573))))) (q (q (q (ReplayFast.packedGroup 6 0x67fa348c4a92e2617cc01484848c3b047c006823a89e70124026860e88df2b1c562802c87b30f64336866917190f665cf866f1aa90f163f898e4843f157428041ebaa0603120cec8850015061625393890aea14843b5418386ba096a096c1012b59031e0269816801f0a14a37400b96822cf40ce8db3078a2ee41ec86670016330c0c28d8b018e003c68884010306194c4f58c7b1afa307410a83a507ea26c4b7596c1025a2c9411f82451a8e4d7c9e8955c830b002c6619457018e003c6888183860a0f641e28bb9080206746d9866707c61f444cf893f084a218444d81830e921d3c4a087d70c81060e50c83d9078a2ee4200800b198606746d98667030621cc1e49a8b0f2e36846b393f91b85060e0058cc307b206746d98869105220acc1e8dc31b4212fc9fc8d66801f002ca848cc2801706746d983c517720f643338b3f1676100c416800b1ace56ec25f8a13142251ac4c593d503d63444279821f1b4215fc09d95910c82178c0c08183030a11bca918c7b0606203c2f1849506ce2794a1886b30c3a266c00744f387b20f145dc800b1ace56ec50893d5033a65fc6d9421f9b166a8c0f58d1107b20f145dc800b1ace56ec508889927aa06746d98c7b043e3414ad38181183a0fc49ee421f9b16187c0ce8db30caa351c6c581eb1a222d0459e83ed2ab2557c0cc89f683d70f641e28bb90016359cadd8a1127aa1e6c4168403033a36cc0c38307322225041e48d8b09e63682005c3d9105a0f145dc8403033a36cc333800b1b42031c0f58d112b560c1c10f8dc30f2e4d5c4a08a112be615ec6c584f3b5460f8c63d421f878a2ee40ce8db32b9256e46a38c171b1507ae0058da107b220b41e28bb9080606746d9866703d6226c50b88730f2e370c241821e83d7002c6d0819d1b660f145dc83d90cce07ac6e195c92b72351c4fd8d8a83d706746d983c517720f64333879726ae285443681eb0de211b410fc0c70016368433d83c517720f642018357033a36cc333840707da47fcaaf87f10ffa687c9c341eb85561ebc12a840705dd031e0ce8db3078a031c5dc400b878a2ee40ce8db30016031e0c081872ab23442005c3c5177204ec0ce8db30afe0f642018667001607b410f88db0e8e60e2005c7af078a2ee409d819d1b6615fc28583d9105a100c33380bf09e619044d189a1134e226c4b1898b11b6285cac885e303d621cc308816f08da036c39e87970d22351ca958495001611d44a98945132222ec30e96410ca213aa005c495001610d406384e711761944a33861c8d23130c2ae854089e71ebc1e28bb9027606746d9857f07b220b433384b90e8e12f49ab8d47142615744c5948887b337241ec8d67084f1a04a7743d99b920f64a788da087b306746d983c51772199425f83d91a223724aed8cc3060e0ff40c3857f0c8226844d3946b084a524499d82550536105467e8c1c87b337241e28bb90816576ca7793b31986196c33e95c11b4204ec20f819d1b6615fca0a961327661a040c08dc31ace12fc23889c30c810f161e28d4f1a2206746d995b7183a0a6c1f2877f084e351c20e8d670f3612fc1ec841309e631eccfb83f519863eac348928489e7353c68895b7183a1dfc1f2819d1b66198c407937d2e7a36846048d8a87b30fec1ff8cc333ee0f6463d44279a9e3444adb8c1d07ca0a6c0ce8db30caa109c1fd83ff198667dc63d880f060a569c4ff934b078e0604ca89a5b1b42590c6b34427833a36cc32a95b7183a1dfc6a78d1107ca0a6c9fd8c7b0caa0f9420983f525c50f169948dc8833b109c6e4819d0cf22ee43398da1105619d46b3879b1ffe34444f98a11127210041e284f3183a51049be8181263631ea279c4271b92067433c8bb90ce6368441586751ace1e6c7ff8d1113e6284ca358401078a0fdc27983e318f64c7c661830702766992279c4271b92067433c8bb90ce6368441586751ace1e6c7ff8d1113e6284449c83f71426247420083c50b1236f40c0864d267a06ec63d8115060a203c196822f09e536f61e1958b060a515c66143c5884e37240ce86751ace19cc6d0882b0cf22ee45a08b3d1b1636f432b8d47078a554468843c58f3627cc1e28a109b7b109c6e4819d0ce619e433a8d671b7a34447ffcb41167a55426decda11b1615e4acc879b10562ee420089f3142a284c508948d28d63ffc1ef83e507c6307463d83c5042a351c5928cc3060e04ec4f283671d6a0e4cd1f4b25842a5bb4b758b251b793ffe44c84012b32362c5a08b3d26aa2194a8583050eee1df460e8c7b32fa36f20cec19d1ffe2ee20a2c7ef0ffa103c0a24fff8326650ccf19a9332d6322635186a534e612ccd7c419d884e37248e7819d0c965ba432497d12e0265ac3b48da10aee165c6c595991a8e359c41586570f363ffc97694291a223224d848c7aa5db36840e18cc302b65bf20cec4271b920674688840125da5b9cb478da1078a2844aad95171acd4bb60ce819b0302351ca5e8d47084e37246888401167a2d04c6386bb09a21a9435184b325da31ec10a98552966362cd84865726724eec64194a533ba15d43ac875f107e533c60e54b3842a16240999ad504860d4a976c4271b9210048e783e3060a4bb4a5983c2a97b1df42138dc9033a3444200818107be1a8c1fb83f5183a31ec14d9441101e0c14d2894b3884a195c50c8d8b269e) (q (ReplayFast.packedGroup 6 0x36ccb880c2823f3dbc08f80e71e01047ea448f91029a0c847508f6f050a311408f8913167a0bf208fd4891f223dbc1428323082604b4736816914d6299c35a892f118a0e5c45183a31f82123c0cb930b023e01ec07a8eaa872f299c63a870f11450c860a694891f220c8c3fd86b50d6e1aec3f3835d1ea209cc9b1828f069a2ee47e0414da9123e4441883230d6e1aec1ca8397029a3d4413982e726c601ec1478e3d1ede3cc4bb68fc106423a844878ed52e42382415e80852dc9243e35a808b03b2243c385841317610c860808eaa829b52247c88399072e0c7c19186b50d760d74750814d1d5601ec0b9824f0641053618f94891f221ad435b86bb0d72040408483211daa5cec1278fc100fe1bac7da84870912053499a8bbd1b6e061c68a4eab82a6070c0f881fb1daa3c0471e80db1b1765c4bbc48318092012caca4819a9121ad440c883125f229b4bb683e707c650cc54948319032368441883230eba1fe43b287fb0d6a1d5435b86bb0d721f9c6c597632ee2557c16c93632e76093c1788ec900fe01ec046963d005a3aac63a8c4516da202c05d84651da206bcb8e85cb18de36a46314ed196da522419187630ff23b44096864d1d12061c6374ed18d6a2db419187f90ff61adc0898159266a31bc0c38bb91dd93aaea4486b507c6342468a870d1d2b0e647d44d8b8ff6564240ccda129121fec3f3834d29361aec35a87e729121fec1a68d8b049a01fc8d8881906461adc3f394890ff60d349b1834f13da1d743b286b928625b049e782f134860254068812d16fa121c7448e95038a539274ace951d7e1bac7554ec98eba1d94d4b4819a9121f9c3fd8d8b069e0ed419183e5026620626c5d4890eca1d546c582dc9d133b24744835d1da1362e3fd89ed0fce362aa4dc3230d6e4d8c3ae8765008e0bc26d0d48906461fec3f38da11f223eb4209959929360d3cb08959b825a5652a4dc6b718361ad46dd86bb04a2526c63c55998d6e2edca448f910ff6557c36b8b3516720c8c3ae87650d6a1d5435d86b90fce0b6416e93631ea20bc41ae963d011a3a84016812d02120d3c76a824f030e01ec6d8933502b1368635b87fb2abe1b5c59a8b3929121d943aa87e707ca0f8c60d8da118f15656750835d1ea15646aaf947caadb523c6de55659b1a52fe4458d8ea9135224aa88dbd297e3f044319006a97f0c8ca8f875d0eca52faaa8d489267554ce33f812ca9cb54cc7844dbd9b7a5392aa7c497092a3ff2aa4c2bd13dd54ce77a86eb1e4154ae24e84a31fa9548e6e193a2aa3f1adc35d9708aa07121c7e754e58d6a36fc35b8dc50e1a002aa67ccc50016344c0d1c1971b19067e0cf81a3279d50ce3b287fb0eaa0f6c0d79432a8df2044a3754bf88520bba6becdbf1afa31f2a18c7650ff650c2a22c75d0eca1d54a2282f0903330845f5881917f9522635b86b50e620a54a4454bd921a0b1aa59d25b341a5b22a52c29518394d5670684e31fa10c8e63d9355052a0c8ca44c755183a503aa3ed47d07ce0f9462254878d6a1adc14a84b10e6d51be3bb9510a8af528c52d544581de1f22a20cdf71df20af4778543385be297452d9844a86361141ed4405880a10c2a14c281050a3ca29a6c4bf2699505e14280e705fd505627c8464a7bb1adc35c85f309114e262de8dc8a6ab0c8c99dc75d0eaa1f12976cb350e1a2d327a3c3e7293534166c4870d1b1d330e0fd94d68647330c3b286b50d6e0c8c1d287311b7a2cf468295fd1f820f8c4458d149a0b330c19183a5167a1adc35a87311b7a5c947a383f7267608d44458c208647330c1ab86b50d761ae4b1d92ed271234149ee93551f523a140b483232e5a3d1c63a8281073a5ab449680f501f2516446193cf1dda048cb8e8199031e023c04a8c6f188a2db470f8e51282e607a191c7650d6a1aec35c824f04a23e3403f83f71f824ffcbe3832308ca3134bb98c74a7bb1ad435b803b14d22c9cb978b34a7131fec3f39486a677330c35a933aa5db341401c963b25da04a49e78cc326aa3ea47908fff200e05b49c4888b1b6e19546a553898106135c0588e1f01c24e1ec3380a4a6af00cc1409478a6ab36f466152ed97ce1fb43fd93a325d93ffe35d86b91ffd4cfe0fe97908613039c184533b91163702976c40d07154b8e0768080a3ff0c141f18328a39f195ca754dbd8d6e36f27ffd71d2865372625798349b8706c409481b529ad36f66de87130e16371a6dec6b50d6e63c46e04db387020bca6bec235183d355600398a899871ad46df86b71b8a1d943aa86bb1aaa57f4689843307560e946be824f1985368616e8d8bad8202bc9e74d7d87260e940058c7d100a1c341f08305141d359e34e85469aab1adc35a87310d6a36fc35b8dc518f60e94005972518fa1c347a382351a8f0fdc60f4d1182125dd2682c6b50d6e1cc2661c2d9183d21be437845098f7103421846f18f461bc260ec4b526152ee663f8c750e1a31e25a0c75b0ec21f1259fcd8d1b1e1c4c6c14b3d911631fa59dc0e1164b059c1074a19910a221c00549f7896651124e1d21924520af4827426f805609bc243499f8ea661d220dc191083526464428b149283653499f48db8fc61fa427948998ea65f82439ca8b11162a3a434c8370b1e13ca3d5c4cd0f551f463d2883533051d1ea03945135f51cf634094ec8de31e1ca7287c9017e) (ReplayFast.packedGroup 6 0x1d743aa8fe081f73c1417d8fdd1d923b744878e4101f639cc06d81d5036206bc7d88e0d11aa02147448ea1ac8e028a17dc0fb1ce63b2476e890f1c820becbd78f051d4e07340d78ea09d93243c72082fb1eae1a74b9a8f051fa23f3c0e38ec92f493d5e4878e4105f61adc35c8fdd1e0a1a942598f570a161454a814f5781b607847a3d62b1d93518cd2a4ea19c1a243c72082fb1fb21a74b9a8fd126aa3f3c287963e921f3f6407d8e73008e243c76e8ea11eae3a9c78281611f223b2470693552e8d3b267508ec91fba3c1402380fb1ce6243c7ab8ea71f221d543b184ff0ff219347ec80390d761ae4046967d005a04a45c1820134113b267508fd11e8e3d5c7538ec9008e03ec739890f1dba5f9c7824f579d423f4402380fb1ce60bec7ec803902023dd49e78fdd01060234706935501ca029445a89792f923f3c25493dc9d431fe43b1804701f639cc487864d1dba0bec7ec87ed0eba1a74782887b1fba047c31981cb10e23f147508ea703f63cc64428ba89d430bec782804701f639cc4878edd0d3a3f740e580ff1d925ee4736c8cd34a90bee07d8e7305f606d47d888631fb10bee99a8f0501f639cc01c8e0d01c23cc475381011cda4cd43f387f90b863c1470680e11e623a9c3b187550a0e193417d8fd91d421a8a798d3351dba1aa47828fd51e625f9a750c1fd17050bee7828e0d01c24cd40de8edd0d523f540b787e70ff2170c07d8e730d72070c0e58f9103923f747538fc52cb205cc08093a302a660ac1c08fcf068e0d5c7ca8f57092a0bec75053359faa3c140b780fb1ce63cdc0d881af1c823ec470680db11aa0214c3380a297072e0c32b865517292e0e5c1865316fd3cc62e785d71e613f863e1884d0f6e002a7e5c0e12fcd3f063f687f91f6b0124026860a9f5b011cae24f9181f639cc0e281cd1dba3cdc7204f7582024cfa7a8c16104213cde023890e9e633f3c74ac6b70d725142643d4592ebd235615f8f7491a31aec35c8037190d200604380e3014503ee78280fb01ce3dd217dc2851ee903ee17d8f9502d2086417d8f9502d200c435586b50d6e237c47088e3118624bc48a800d1e6e3dd414280fb063e046c1d18005109e228c7f0848f26f503ee17d8f951eea0a1435a86bb04a20acc17c400d91c224bc46f88f1118605a40188281064a61ac08d83a3073a001400680fd01f6209c40388a3046e08ec476877b1362200217dc2fb1eea3c140b3947f11c22344a528fe088e7142c23948d19eea0a1c78280e702ce235401888d111463a547984ed5850e5a22755c085014523560218eab2a3e3d5a17dc03105f63d5c0218ed51eea09e478281671fa21ef446a951a9db3138c0554ed59e8e3f4217dc8d51fa23d1c17d48d5891e3b6217dc2fb2a3e0de4753815f1d5600c445189131daa3dd217dcf5111aa245c7ba828d0d6a1adc35d827f050e3cdc7f0824d0e620acc3d882fa9ea3547c1bc837306ae3a9c7e29769039e3c127a3c0e91e093cc675386b70d72123c76c94a51fc2125c7e784870912149c29585cf1fba39040f289da9db31ad435b97bd2eb13b5607587bd05f93b4607482109d93173c35b86b90baa176c7ea9a4f1f9d3aae02180411eae0de47534ea180863cdcbad821b2a613a56247952b092e4f747e74e89810a1adc35c97a72fba3f44285851530823f3a736c04929ad38f613d835d04ad38de0c793ce9b671d743b28db3064136f606d80e71c6d368601c952299830a3c60e4bb98e1a1c2c00548319b4207140e38e2686473a640808e64823f047c1fd83229033011c02582f686475224218411f86461ad408f8cbb29121d743b287fb0eaa1f9c41888190f8a1f2460e829305b20d345ee8f47186520c608f881907be0c8c35a811f1976331c40286b719821c343ae87f90eaa1ae43f3933b0f9212d441887770ad6325423295110b86328a418c75d0eaa1f241ef83230d6a047c65d88050d6e330438687630ff21ddc2b594ad0d3a325464e86472a2232cc65196430c3e32aa40cc323198e222c662419f93da29a208fc323023e104c0cf411f8eca1d7419187550d6e1aec08f82f1103209cc1908e5100e201ec3e28f210b3e071c0e68eed2ede3afa2cfcbbd11162eea08fc323023e067e40c8830823f047c0cf87650eba51dc1ef948906461fe435a86b70fce101c40c8dbd07ea31145e48c7918ea29a45b683070efe0a6c40589d334a224f449d948d2b4a3ffc361859f18de111463181870b9604b45dc4dbd87ee047a6d0ce8d03b238b20cfc19f063e047ca4486b50d760fb41fb8d0904a22fac11a8f2d073234525dcc90f1db20b9c744490f80721aec35c8095020600b2418c75d0eca0bbc1908fca833f1d943ae8323076a206408f83f7033e0c8417886b529126a9448794770eaa1adc398940f295a511460e80d529f201c403d802102a63a240c38830833f522474a819e90633ffc418490f96ba52cc5d84831981a52cc6d648198eaa1c24ab6470f860e0e5e14d9a5086431adc35d828f04e5067e35a8755291e34546e08c211b7a52ca08fcda110323eb4a448f911062047c0cf94b12861067e1919489033e3e444188a692861067e3fd876507b63e4441886b70fce27b41a6834f033e4d8cacd411fa9123e4441883230ff61f9c1908ea1023e27b41a7812d0202070c0fd93cf1e0238f4041816d029b))) (q (ReplayFast.packedGroup 6 0x135c05486b704ca01740b78ec31c923854bab837908da029479f8f612c5222bc10d998c84cb03ec01e86a9121e1fe43f384ad306a171c09781291b86033c06586b90d76012401680830d6a119426b95890b362ddc1328f371c6e39447248de7319e128c05285cf1822185a132c6b901f600f402486b5095a119426b87f90fce60d42e3890f01521d743b286b729ae03bc23680811d6609d4302826505dd181635a81c30c0a0d546d99421008a3b84ba38e108c0b1fb43fd83892eae36cc7649420819f1ae435d8049005a5dbc0a9815729ae033c0fe860496ef012407d84ad306a04a4097890f007a2ddcbb78cc302a52dde3ae876507022dda065c0fb0d5212b4c1a87f90fce171c09486b90d7600f46e18049005a020c35a846509ae04bcac4859b121e02a43aa86b7017e3684a6b977134be5dbc12898cf0b9e032c6f98eb3323e4e726f9cdb301b600fc6f9981f115e22ac451946302de3b0cc8c8fc903a6030a065c0490eba09d4a4c80810702032a6f9cdb31c3e38546fd816f1c61370e07d86a9095a60d43fc87e70b8e04a409795890d6a1ae4232890f007a1d9435d8df3017e389c12892f91b8662b2713c0a901b61adc07d84ad2e7e27f47598e452e8260d42cd890f1b66389c70f8e151bde38446fd85d71c630a0c4524e2781f6243c6d980a901b61ad435c84ad08ca135c01e875d0d6e1aec042981f115e22ac451946304ea52640258273005a020406180cb039a50a41b98e9c9be71adc07d86a9095a5cfc4fe98350ff21f9c2e38129025e56242cd890f01521ad435d8df31e6e06c4713977104a137ce05480fb121e12b4c1a859b0ff21f9c2e386b72e7e27f47598df3007a1ad47188e2725f2535a718c0a901c200bc35b80fb095a5cfc4fe97410d6a1ae423284d7121e00f435d804701de00b4040808304ea38c26f9cde71c2a37bc7088f370bae37cc0c7c1c5031d3bc607380e11c0138c67228e309d67553c7f384a31fe139160b781611d6538c6a0f889f11c6516410880a51bde07146f94e279b665d047288e491c62379c7138e45094605bc14180e11dbb175c4524ec9808a010c7ad4c4f989e3faa16dc07f00d20b6a761c16f1b7305b47cd4db3806600bc6fd48b5838e362a17dcffd2eee3fc216dc03d0ff21ad43aa86b90fce60d423285c734ba04a49e7418f81fe4f62090c047007a1d8c35a87550d7212bc0be846525c61412054c18f01f61fe435a86b90fce38b40238121095a243c077983508ca37dc2cd84d705f63c8445a8db305660b6c78885c71e6e5d5c7618efd010e02a4c0a4c119162265a16dcdb31e4200f43ae87650eaa0b6c6084db39e421d7435a87550d7609341488c119df21f1477e87b9182122d609084ad121e22d4a2093890d6a1ae423284d7306a166c6fb803d1b66231c45880ab01c63be26d9ce5b008e59c47468d11037122d609082fb1e421ad435c84ad08ca3c44426856b00161ee477c40a98152264a17dc90f1bee00bc35a86b9095a119426b98350b363c5407780470ff21adc3f38ef901c60bec6d98f110b8e3cdc761975f115e22d44a188630cb23c043198f1b0a5e4e7478480451b723bc413f8e731dfa3ade14a937e9b730d1cb9d4db3921e12b417d8df71df2038c35a86b908ca135cc1a859b2712529472d8efd02d202ac45788c502460c7cb9d972285f71ad435d82b323625102090ce0d1e1a011c01e875d0ec61d5435d86b91e420bec3e187b7271212bc6e48e5b08d214142cd80ed011a00b407a81211df13046427800a8243135c7868f2109421d8c35a86b701d60a1c2ad8973118a255c090811d2ce205740b48e8d01023bf49ee828d052253947788db90e4608d4aae8c1099b31edcb93446d8a564e720c7c0fb031e11b2418c15f2c89063e35b850b273a3c2428785151e1a3c6c35a86b9095a119426b890f1bee607c45788c5306a166c3fc87e7031e396c2e381b92ce25ebc746418f921e37dc06c802f095a60d401e86b50d764e240998f11092a063c746988104ea093c778930b05063c820c7c133025204bc47f8df701b200bc05f86b50d7601246e193cf29ae5dc40c7976f04a233641ab8ef11e4236cc77c8ef504fe606a236c0fb0d6a1adc35c846d1e124e7425284650aba1ad435c84a508ca135cb8686b7273a013405f875d0ec61fe43f38f0d0a865cd4788849f1d6e171cb9088311d853ade3b187550a09390635b855d273938de0c68e3688db03ec2368e409d4f057cbd14e89920622f2739c49530d9390635a86b91e1a12b448784651bee135c04280d9014a61444554cd9892e23fc01f87f90fce1844c3785c71dfa5d5c778828331023a34096835706f2603477a446d88da3c52627cff90bae3ada4b7c3e510c915562bc85b088db124c07d846d0aa911a63fc86b50d721f9c2348465095e171a2aacec30aaa037c6fb808509c6516c05245558366218c780446d8ec611b43ae80bf0a9215042aa87f90d721ad426b84690fce119425785c700d600f44b78dc31e0125be3fc8763030219343b287fb07be0f6c32a8cd902660f8c62745558926037c045855530a225ba45bca19023d20c606f80bf0eba1d8c35b939d13fa142c2a185550bfe25bc41888b69c1b1d7435a87550d6e1f24398490f8d6a1ae4256941491ab40047f585db1d6d2346024810911a10bee7908f111e1a) (q (ReplayFast.packedGroup 6 0x6ec16a80bc88d34e8c2db85bf0ffd0f7641c943c86130a1418443c98e165b5a1ddc41110fd04f63bc96fa80af032c02b8e8c8227149c090405781960c8c02b81b51e02218c78a4057864600dc065805700b602a40898e5b1e2a03dc2d4811d1182254c77c80dd01d638b47868047027a61e471b8f091e3658f421a85db08e5044e19180cb0ff21fec08983bb1c5a037477c43bb806e1aec35c8fac86470c8c07180cb1df10c8e0658df6827b14ac0904127905a0c1c1e441218d6e1ae4c2040fbb30204f2065c0e71f06039c0748f7b015203ec2d18f7f1de236f402380cb024e00dc04693cf01ea048434e8f8881f73bc46de8047006e02349e780a9088a1fe43f380fb0252172a07dc0e71de236f40748f7b019603ec093c1c303a258f42978f8881f7032c09b8047006e02349e780f50eba1fe43b287fb01f604847c4987904023b3408983dd1ee20bbc3b286b50eaa06d40938f6f06aa0eec79482d9187233a411a8bde8243084c46e88cd2e86173c2ed8e951ef103ee01b80470fda1fe4b1e8fff0a5e14acae18f890c1e1ccc08f40cb808e00dc04693cf06463a6446897391d9a3e240e580cb2f66230c46f82128197011c01b808d279e0c8c05485a91f0502a6054897702ce00c407d80cb271211a426b8dc90b3604844878ef10c0a23144b988df11c2150c7008ed51c2125ce05480fb0242243c7788d10918b048407d80cb271239042344605815203ec090890f1de225dc0b388c50c0a5f5405480fb01964e24778897702ce11a426b8dc90b36230c2a181231c0a0c7c192973b1bf5181605480fb01964e24090890f1de225dc0b3846909ae37242cd8604918b02a407d80cb271204844878ef112ee059c23484d71b92166ca5286059c3e5f542a1d45911863554052412181f6032c9c484690ec61d542828b1f1c1a04842a18ff51f1a18141428fa88a8704842a188c505120a1c7b5454381f61adc25084971b663f8c470804d0a864e72462cb1f01f6032c4bb8dc90b3659cc05441218eaa383458f80fb01964e2423487630a0a27bc09088c50c0b25cc02284930c09048606580fb0eba1d9435b86bb04ea3d9c090906d04e51816054897702ce03ec0658dc90b3618147538eed11a23afa462c9ef1b42124c02280cb02fa1d547068b1f01f64e2423487630a0a02a44bb816709ae37242cd84af007a02dc9b98f670c0a3a9c4628ecd11a23a626d0c9ef019605f43aa8e0d163e03ec9c484690ec61414054897702ce135c6e4859b095e00f435b8973016e4dccbaa88c50c3e27f47bc497392ee03ec0658dc90b3612bc0548ff12e6a4f746d048c5806212843dd855b12e62314bd549ef819605f43aa8e0d01f64e2423487630a0a3724257803d0d6e3dec7fa8287016e4dcc7ae80431b86125c4f78fe29b8702a407d80cb27122c7c3aa84690ec614144bb81671b92166c3028ea71dca23447574db3963e02a4688c97702ce086258fc0a901d2039c7bd4543918a1d5407d80cb271211a43b18505015225dc0b38dc90b3600f43ae97350a8602349e780f5023925de07d80cb1b921adc4bb89ef8c3e27f24bbc0fb01964e2423484d7015239940738e7713de39e42498b1f0ab625e44738977122e086402e82fc963f03ec06593890f7a39924f7c0a901f6032c9c48e6501ce11a426b86b50d76243c6f589ef1d0a5294734816d0432237ca2c80ab05660af48d88e5e93df03ec065938908d22c7c734856d13dd2c7e24b80fb01964e247328287121e37ac01780a9008a039c58f49ef892e03ec06593891cca0a1c4878deb01520114073846909ae00f40be8db31c46011c4fb82911cbe0af44f781b902c2344472a4db381f6032c257817d007a4dcc3ae8765353d22de3f6875d0d3a21ec45b4da1a0165fac75f4cc381f2071cbbf4c118926507a5bbc12311865f5258fc16d28f1181607c96548643128c429828928950b6e14a942485770a247cf42658d6a1adc3898711163d033e40989b6819703ec06584b1019e243c16d930a819f032c3fc86b901f61ad4bfc95892e761f9c2e38129025e12c423280a90ec61d542828db31de209943028f7f1e5205bc15d8321019e09dc7a542bb81f612c43aa86b50d7211943b185050d6e2ddc2b59538819f12c47bf86b90d6a5fe42cd803d0d6e0c840678f4b2e7e3a6402189fd05763de25bbc0fb09621ad435c846501523bc4bfc812909ae00f435d963b005a020c9c3460584ca02a406580fb09621ad435c84651de21fe4bfc87e70b8e04a426b803d0d761814024802d01060294a2c88df290e3b0c10c460581f600f406584b10d6a1ae423287f90fce5fe42e3812f2b125cec3aa87630a0a2ddc13280a91de236cc26b859b0d6e5cfc72289fd0c0a3cfc15e80ab1166245c17c4b778d6a1adc13a942904fe09e439a8f2d339a3c92302d7410c0a0af474882bb1e751816c3380aa84cb02a406580fb09621d5435a86b908ca1d8c2828ef10ff25fe4ac4973b1b661f9c2e3859b0d6e38547008dfb02de09fc132973f1bde27f40208e110577125476e42659c025cec6fd827f015205bc7788db3009209946d08e0905766182132c0a902de03ec77886b708da3844022849528f1032e05480fb0d52243c77880fb007a1aa448787f90fce12b4c1a85c7025e04a46e180cf06ae032c35c86bb009200b404186b508ca) (ReplayFast.packedGroup 6 0x1dac3b6859b31560f7c39a8aad164e4bb4b1091ce8e6b1cd432b865315391cd64068865140a27fc4bf93fd0b561cd454e844f16111cd6c95866315290e2e41f838b070e1ff413884870c1d1a3e3b496ae8a07087c0d381510842196cd024489843e107432d81a50102069ca5a84232dce12246888663145d122658c888716210f2641f81510c12671c3fe9964834f087c0d28081006e00f432d8423034e1d941e484890a062314347859d16311a3e01b803d0a0619a42ce8ab889132ab432f8669153a1a3c54a43c9834a020410f81a707921d9400b865b08461cd4556865f0cd22a7454a9a411446122239ac1a50102069c1e48765002e196c2118a273166121439a8a2b146228e43348ac10e162b1251ccb450e162cd2518c039007a28c45668b3508e2457c97f85a9261d28c63348a2f910e2b12515d4470cd22af2513c41d043d1d9632d84230eca2a62511c73b2d0d27b692d83e129411d963b28afb110e2c123b2c037007a140c462859d15d90f260d280810cb6108c51181a50102069c10f865b0eca197c3348b1f13da00ec01e873907921b6c3c48a9493db1e0ccd987e907922ae4a908a948ecb00dc00b803b007a196c2118aad0f1266cc36d87e90eca1ce428188c52a422c623b2c41d3165069e10f81a50102005c32d8423034e1d944f684cd0e8e5a1c3928a191a2127b632d842313da288e5828a1f910a2c024f6c017090a62cc26b865b084627b45668b350cae11c450f8575168a15349864a1f8f0630fccd949ed8cd225ce4428ac88ecb196c2118765118a2c64576866915712316462865f0cba2b32462c97316091d9632d84230eca0f24b4387251a211e4e4458b448ecb196c58f83c981a6005c01d803d09121d1ca5787590e721b6a0d3c21f084206940408017007a196c211876509120f240d388c501a66bec25c89ed0cbe2c2458694af089e1cd4588870b0f2527b632d853f0a922bb45788af70ca2113c3bc88112dae1c2ca578afa918b069c32d8423034a020410f87650792231457689738cc62ad20d3c65b034a020410f8765002e1224d2088c5156a2bc457b84bb089e1de44b994a314a2069cca989b12a322c020d3c2990536069c543497395ee2bc455a84d7007a15d439a8afb0a9a4f0a462c65b08460694040821f0eca0f242108669157a113c56080170912166c01e88c50ba218b456487370e1a4c1a462c44f007a21c497743c9802e122401c8037160a2cd459383c91632064c0dc43c990221de4227865b0ca212f432e8acd01a614fc2b1854907922d123b2c421002e09c4c5980d305d9087e0d280810cb6108cbe7876512e6293451587af099a297c51788c526720554518882b0af2087c5138a831472113c51e968714461c2450f9361061627b4a468a45072627e43098854947b28e45188017007a196c2448a3d0a7a158c52087351b65288e35688c5107a5a1c138870926c226c44768301060a0e4420c8a2295071ebc5418a3d163f5a1c3928a189507005c37084890a7a158c5b44a5f899a196c4d24a2b945619a45188a5f19d228ba52fc669146265d43348a312dce289c51196e903024eec3b18bdf143e21c455949738eca0694040865b08465f2c4b98b1f01aa2a0cb738a5f152a19bc5564a83950619bc3358b0495072b343368ab494bf196c6aa866f277665d43b18a83272a2f7c200818114be2ace18288150cae1df45594d558cb6108c08f8bdf14d220549dd99750ed21d7c5489395060a060432b877d07c621944ff934b07860fec1794bdf907e08541858c82963f1d9426693bb163e1d94be781a5010225cc0aa8bdf0cb6108c58284cd10b200ec01e86470fd21ff43f78d550ac62d146d094db166a1ce436e8b27089e36ce38592ff0bb6471a6d0c40d2c0d35563d7859b002e14f4244968734f2651a58fc1a50102087c32d8423155a19b458f8a98843f00dc01e821e97bf19b4266865b0c9663a40c08a8708022f7c528865733b92f7ea51888715f52c7e99c876495a3113c9974ab387c650ec1e14973834a020432d842312e62acc5738acd0cd633a45824ab38cda19bc55a8ce9156525ce32d8423034a02043b284cd269e2b9c33693bb15a11d960d280810cb6108c4b9876517be199c32d84230cca2b349fc8b1f1a232d144458b4c97bf196c21181a5010225cc3b28a4d0cc62f7c5154ce9807200f430f85c497bf4fe458f8b69910e290258fc563295a5a5c3e547658eca199c3308b04946b0c2c1d289ec92e7196c21189911631236e10a830b33a123164038a44834b196c2118049008e013498c8973118a2b3c29f81a5099a130c3ac897716362ac420c8421152629343308187160e181c41f860f11b6158c30f956331c62d245a88aeb236a2ca2462c65b084625cc0238049118a659c52649778096011c3b4875f05ed25ce02380490cb625cc4bb996713df27bc5198669145927be336866f156d25de026804b0092196c41f860f0ffa163c1c8842112ee199c3378aba92ef28b43318a3692e7013402580470cb614fc3d781a5099a59a417b842112e622262b18a43111229224b9c65b009a011c29f8667121f158c5898889162d231602680490cb619943358b1b160e20fc9d44765949a28d432f8a308c0b03bc3024733894a6b6a302c4a70a5615d2297c02f007e5d32236c52b08da2da4aa644738372)))) (q (q (ReplayFast.packedGroup 6 0x498c2709256818312ec2a780c10a352a762719016953340b427191c0952b074c0e790ae952327ecb6c9360951b157c3c284c309fe111405495f68a770df43ff45358a7614d43b54a8784f25a4a1a8c21506a12a0e2f7943894f705bc1084a778e5652aa534c0112fc9298e15e9797001208e252fc1c5027d296e06d8cc2916b036c45a4a5782d20c941ce4a51886a1244229434385221ffc1a1966d0d9e1cecbde879d277908ae199822b2ab20c72525c291068257fcb4e4a45893200d4074816d113d29060ea8210947b14ac06a4a398b7a05ec5b24a3590b60c34ad74a3180f201dc39c49c1904a1e5423887110ddb1bb44e08518945f19a43378b9c937705b410b49b781c25fb2486c49909424bfa458c4bb0f2a14623dad5e705da4e84c2f42b59b0608d4409877b0d5a0c1414d83e1145e496c4f689b7141e26c44dd8169050a4d2c48683c705860b1cb2e88c7122a22c4bf682b50f6a0bf2517cd831b1e2cfc682879d0e1208d44098a2f07c20a6c11a877b123e2474a46890b140a4cbc16395a709ca52546954a2f909e47fa515c0110fee4f4ca044a2786060e6426e4a23838e4e4a50fc1f13231277610a831106a50346c339760813f0ab4068809e93a3004402494829323037c28780c892e72034329950d31dd236e0088133042a0d3cb6087fd18d5231639487c285bf1d4c3b082de8ea30734807470f87ee0702347c1d303c645fa306c325241117362bf863e89bb204caec42e38ef60b8a26dc4e32585136610a9342834b0f9c3be86ad046a0ad499784d92b4e281c48581a513a1136626c84e5297a1d4215ac3e70efa26c44dd89a927c6243450282c709ba569a0d2c4db058d01ce1f695fc80e30c0c3c9406f8ca620343be950d13f501b62278657006d00f63dc94c680730ffc1f2870e806f569ca42932e802f0fb4217401580823a9a008c011110a004400a8a572946286200ac06f00da01c40398017034a005200bc015002e28d45314017856a2a3414d801715c2004450c9a9d154e195c01e950b13fe4d2c01c8037060a0f1c0c081b8856b005400b8ae100222864d4e8aa70cae00f4a8589ff27fa27eccfa8b14802b005c570801114326a745538657007a542c4ff934b140e52343d1801500e229dcc518a8d0556567c20382ef14c609ccd038ad1164500f61f383e514c6567c546403b8b0e187c2e440178b9a18340088a192946264452b868f002e33a458040179646202c4028b150b124d3c564879b0cd22c8c40586ad0efa135c01c8017007600f42e29ad5042a298c11a88c511b6219493d8a07056a663a402c65f0f991a3e01c803707be0702306c0110b9a2a9ca5a8a188b9b2214008419f8556583418993f904e220f4c5285cc802300443478d1100221a3c30680110d1e26445938973163219544ee8a69033e00443478991164e25cc58c865513ba29a4a2b877b169a201401c803714f6567c54883e512de0a6c4ff934b264e06046bf49dd80221a3c5a68991164e2014a2b95a7140e523492d870925da5a1c53d8303073255e24c8c03b007a205c3c186de92e70044347858928ae00e401d803d269e2b342e28ce90b962c1410a8a69046a656c525866b118a236c94c92a309c21a7495048db807600f427284e325361a7494b48c5806e00ec01e905920aa416c26f869d20ad1e4e35694688d1f1a3c9ad47658efa547239ac1e103b2464236dd0d703ba4262347c039007a16863f187ef0b9512268ef961d23090f26b8f863a843f530493640118792004410f8489063e067e1d2819e891300445a6848928ae1e4a244c011169a0f2410f94a9152229a41ef829b0efe12242d08b35334e1e4a2d0c305169a01c403986af0dc2168439c8783281e158cd4e8acd155a66543cc84bb03025d4a2d0c03b007a1b6c3c1879289130f24a54801115ce2d3410f8a9114d20c143bf83df100e00ec01e807100e62c9c3568235297216843478b350e6e4bb4411848925391a3e593877f07be2d34403807100e65a1c384873b2a221836a5a8aac8b4368bc4db99851669140e34e8500833f29a4185819e80234ca4aed87ad00da00440388415084e4eccc7344d588e24ec2244c5a111d90f2601c8037072f0fb40e0421f94f62b9c5a681971521082e3bf8396834f021406c8ea132ad069632d81a50102087c21081a701a60f240a8820a8793196c00b80d30f5e108417982ed0ed209c43a3438b81a6108450c85632e32503a171c6ad27c6241ca6341a7834e087c0d280810072196c171838b02a20f24d4a8ad4879306940408017043e10841c593af090e1a3c0c993cc87170b8c0d2808112e619a450f42e3834e087c0d280810cb6108c57382e3118a676c58c42e3834a020432d8423034e2b9c4ee821e834f087c0d280812f96069c24485030cb6005c210815127e6108c17193c10c1a121c180830b2856081c0c9818107162644331897287172ab45488b1914b651f4d7b42e38cb60f2400b842102a20e2c308883f007600f42118271090e183c5e193af0aee1fd43fc969b0dba1d941718aad164e4bb458c865105d32044a7542e382a2196c210820711b60f7c01d803d02a2005c13884871786196c1e4842107165a6c36e93af09aa20fc30787f90fea15dc308818104160b8c17495a10e691d9601d803d0dba005c26a865b0416081c17182e90302) (q (ReplayFast.packedGroup 6 0x19dc6034bd5850a51e25abc57f17e612fc5ab866517aa19040c081872ab22f925eacc1310062f544d0898b182620942bf8665027668642f18be508e2107c9d98c0e97ab576c5ea4e118ffe170c22280a89c031c2c92d4dfb889e53a49c14deb8cea379a6dec293052a0d423a3c74708421da46c1826b31492cc6cc18b308f270c143c9414b84e2052a599dabb0b8d2cbe19d824a965720fc41e89fc963b0af4bb04b0b896210f42334107afc61934083813495eb0a4416b436186c2517256dc4f908c52afe01780e3283d2a8e3de80eb0ab5267635784711339144e02582231bcd0d36185834c81f700c40b380e7112d002613c96931176030c003800901f5032628980c888ff0364cb88ad482971e9cc4c847f01a6108417b82ad055237dc016814b32c929c66838c4324b62fa2530c797277d294e32984bf12e664a43a1989c94775ec405e426984d21cacce74a1b8df64d8a46dc87f1d12095a3efc0f10ae91a1e25685748c936c14350455f8ae61aa21f7c77707de30fa261c03509864b922aac31b1b0513fe9c898f486bf262c2bc993506be178a274c217099b273c47344c3805e00d4018907b036a456222dc32d296e0b1a1f7d48509850c6618c8e1116550c6626683ef10c6116c18c8abf09d26a7455144e9805e00d4922445b87de218c18c8abf12c2257c4bf93fd08b62ccc4428b2e88b700c4cf49adf0f3e4cb45388af514762cbc09d98bd3192116a1f7c4cd07de2cbc4428b33353a2a8c32a961516151336597877d154615ac3bf8a53110a6c0459943ef86322afc01a83ef140a27fc4bf93fd165e221459999e935be1e7c9968a7115ea28ecc5e88070276116e3358b0b15b6162433b95770c910c660178035063213fc551877d099a2c2c32a84bd09da258c22d44cd899a4d3c56d44cd899a13fc551877d0632384459587a1005e00cc01a80310b3620346f58865140e2814a468963121625fc48e86c709d213b42d88555163a15243a787df15ea0b1c196868714a6298429e97f12ae913fe708939f1655116e50383ef90ca200c59743199c222cac3d08a1b006a02a46de8b0b06322b6c1f78a5308b62a8c9bb86d707c63804530445b901a194c2bd996d1302258c01780350efa58221f7c31915b620346de8b0b0ca615eccb6898112c638445958035005e1dfcb04939f15450c666de8b0b005e00d41f7845b15461df425e84ed12be4ff418c8a5307ca0f9c36b8a61061a0f5c51d8d0d35462bd218cc45b15461df401783ef006a36f458584bd09da25844d484c3163a257c9fe8e111656286c18c8ba50dae0f8c53044c3806600d440586c686331e1c50d803501520c64a9b8181032218fc31e8a3b0afe199c57a9adf1665116e7088b2b0abe1e1426183ef07be1e8450d80353142557458e84ff34ba294c01b845b14c237ec46d43ef9b7a2c2c7088b2b0f42286c32a8aa30f0a62bcb638a5308b60f941f386d714c237ec1f74deb90b238445958a1b0cae2a8c3c28dea9b7b38546de8a529c2b384459587871c2252b45954dbd87be286c1f28dbd0dad38464458b2e9407038c13c947b1001146641784710f32197425f857f140614624fbd30d09c241fa008c01113ed38260088ffe818f0044063494180222502702c01134950da60088368939700444e54ba580222e9222fc01108bd38060089a489bf70044d1c41a9802206a26fbc011329937ce00898c4834300440d04481802212026f7c01126bd37ae00898c09bcf0044c634add80222b726e4c0112885370e00898549b7b0044aaa4db380225c726d4c01129b131ae0088c6a9b430044a694d8380224fb26bfc01127a1355600893f09a2300449b94d0580224dd267ec01126cd00b6008802c810300440404ce982ca3b7226dcce909b64b3427092c489b7139426d4ce9a0ca418c26f906099b313848194cc384f20a149544c518ff26abc0544c3f90164d1218cc0110fee0c6c18c82a5290130463fc87ef0fea1fa4d154abd80fe13e4bd0824708d52a1e0228abc86c30d845434a6384fe298a511c16d1445034607080d09787037417c454381c2150a01cc77f00712e760708f5096d30114739451f8cba147a5a6c3e327f50f163fe83c4903700cc40d4b458ef2664a59fc16d04310ade40682b6966b1d0cc654b27901e55e2591c80d2e792c7e4068da8819f1dec06748b18a9a22c241bc85b2add0eee41b83ba93db0a6c4f64b19901e47fa58ac54919b125be3bf896e887f1d7c21f49f38f3627ca403c8072b612c46408935091071de44414ae78cc2563251ec3e115cd133e3bc99048237057c08d441981de28f204fc4cf013d067e20c819e90ff036cc3147ab906e21fa2c8c591346d1a3634687aa961b105467e4ad581b2655a434c41515a90d3610a834c86a708541a9434f842a0d3a40ec21510391a26344886896130854b364b058fca1f9c3f487e30b7e5eea580c3eb31712bee15099fa95ef125c62841f783ee689a578c80d26452bb641e98d28027129c0094a0f9026283a573c8132e8908360c9820c90132024afa4ae1887259e256ac2a13479046e07b811a959b2b14564c6fd29b52b1610a979295830de4a9d4abd81d23042059c01108c216349f893d10166141a1c8c39107120434c684ab9838e42b255ac7a3281e1d6ca3b4aada132143c8c44aa783a6078c8c5454fa09e) (ReplayFast.packedGroup 6 0x414e01f90aca06b15fcd73502d838a40a27eed7df2c5640da197c32f1fb93f8e01f90989f1302540fa81ac9ddb05a40b3815f230138f624c8452865f0cbc0e381c521110cbe88e81d92119086e10d8e3c837f3b9477681d3039e425a058c133037e02c41fc95a9065e3e240e0432f865e12cc09980b107f20d2c0df95a9042a1ec40e080bb016a15d4315856120021fbca1e8dbc865f04cc05883f9069606fc197831f0b360704315862909b20d4c7f1434b848a0ebc1a54f89815e02ec1fc81332b1217142c5858d1f5211940358f88a003172c599985901013ffe87687b721e53fd683487b720c53d767ae80e101d2418a7aed04101ca489a058c13301623d7239dc73b218e036482046598cb23ffc7fa4c499892434a7ffc0e501be40427fad04b01b2434a32cc0e101d2036c80d424d8c661962058c0b104993de686987b721b102c603b806902660fd47bc80b11b413126553924893bb07340e890f0849b04cc1268f5c88ff058423f46c982da058489044d9808e03b40404353ac5a4514876424d837e0fd409981bb011e0934624832f063e166c314862b06a60cc4364808101ae03c47f1435382660fd4624862b042a0d4c4ee84d90fe21ff42e583511fea1a94c23867733d93fd6624862b026608541fa83530ffa172c1a88629037e0cbc18f859b1b7a020406b8fe39efe2ddc7f0d2270f6e48b27bfd1530f6e453a126c133042a0d2cabe87fd061e172c12694e108b240046d04f7987ea0ebcabe4f5d87ea0702624c3f51ef21aa21a8c4ad06a12326863917f03ca48aa3fbc68f039a467a39dc0e101b6404a365d22d22a643cc52d91f48d9304cc00e80652c7253846d04311924626c20dfc7b1062212dc099821507ea312439d8739037e172c3fe86ca837f0c4425b813307ea312439c87a90e760854628966b0d920d4c7ff87f71fc202740df435181e23dfa197c3f5065e23243d88f5d06a25a147fb87fd02661b2e1a986cb04863fd26dec7b11432222c5a848c99eba1ec4188c3f506210cbe7ae8351052a562425b930b0f625a1409982150b961b24464832f1ffe0702464c7b11eba59ac09983f506a50d460998fe30ffa0d447ae87b11b7a232425b873b04861b2c39c8ff58ff21fbc3fa87a91fea3554bd8809d0371403e9d9887d0e621d4cc71500180ca370a7f1c3f51fc53ffe3f887f70e761ce422c87a91fea5ec46e14fe39eba04cc3d88fe3069539260b18e489feb1ea4cc14fe382660854b3585ca91931ec44648f5c9fc31fc425899831b8610e422c8cbd0e0d232609995890b8a1ff4b358350874705a446483a29fbb422c89581cd22350266156809905e131ae06e90d2862304ccac485c50ffa59ac1a940b186221ff40588c6a9fb313e4bd444a5809a12940404fd5839a45d27e8c1751fa13ea60258fa89fa30de40ab4fcf8eb60bba055c2bd01550d860b083609f9300fc8544fb1a0a6038c7d84fc581ba038c8084f5d87ea3d727d8d21d2326414c13f82bd2c1e0052242d54d090a110622085ca99d301046744fad83aa07348ec4fa99b8600b411183529f3707540e691289f2b073481a4361839e0d827c8c4a3092e456a7c6c1cd03a646fa7c4d8c3015e35527bfd7cb30493d762cd8f7f063e3d743dc926d10c6491a7bfc1330f72459443191569ef304cc0e081bb011e56242e287fd0b1612b427c98252ba611927b8c10902ad11fe0e6847e9edf05b4bae892f039251727b0c1f127e93d760738b7782ce2dda7adc7bd21053d5e3de91629e9705a4b5581229e7f5c64a474f3793b6587cb384f29910a356a792c383303914ee23482150a753c8610a83390ffd3c1678292b71e1b09fc9434f0585020a1493d4f019e023c14143827925553c1678092a504fa4ae2780c27b05120a149534ef986ea689277ad68d14a117e62fc8c10878b05b49ab431b86360f1241bc83b0c151556203955f106e0f542aa4ef1860a0f84d0b8a0e9ddb45bc8ef81cd21713b9677281df0392076c84c4ee58912071c0e290a48a7717a429d47358db61cd40e281cb215d1b6e77287350db53b96859916703ca47a2770c4e309c2442a76ec50f0ab127de2a48edd13ee4bf276ec4e309be41d276ac7530eb60bc2766c45500593b0e39884ab273a638a4f1c79913c53ace2bf95273179049e0c381269d5f15fc330863a9d4f0a8435a878b0ed528ae3fd8a2a8c43194caeb93a52a1517262c386210b91004602380109d430894125461d82d20c9430e4e9d8da2613cbd44e9982de518274ac6d11a6e1ffc2c38b0a9d2303bc023817d14d13a162c494de9cf32dbc1cc800a8e6b071c39a4e73a16a476c0e6916a93cb11c44f2898927613996c2489f0863b008c18e4e5f826e52ec0e281cd2181395692984e5209539260b4816d2239391618283071865390699898a29c6f1b44b68431d80420c72718c04b051e0202609cc0f31c2118c6094e2d8e66675c2354e27844e0942600c305180115862b2856101012056408881518e9388e71187bd0f724812711d1ef0f6e47d215acc6317fa0ad46784e1f87fa325240cc75b0ea6206270ac035006600bc82a4c15ae0e0bba609c2270dbd303e014802b0639301e8bc81cd2185300661e830319092fce646830318892f9617294d10ed52d5e5ab8c15110a304a5abd4ef0cfa53bc6008be529de4ca43408b5697cb))) (q (ReplayFast.packedGroup 6 0x206e85890e721c6058440d4e23891206c41cb4c49a1f207348d94b658ffe0f44c8d4b3386720a4cb3743e99892388c1f48f78872f10541cb45439c463d6c5c183e90a9a4c4a1cbc489072e06cc2174541895e1cccbe18540872f12241cb868130ee466c0588f7e872f0e5c24487b10d0a150c7ea93b303820f2c34e8fd5106a1e9435b88570a022ccc3fb86812a992cce28087890d9a66b4c8d45438d3a12241cb8b330d0a215c0e08501088a02a433b854310ee0f2c89098fb0b7602c48ab81110822416a2a1c3970a021a04aa68677095e12240e086852f5e10c40be8b650b360fb42a14fff895e1402599c39709ae538434e8501095e18b40ae8b329fc340c40e6901a966719647f08b330432237ca2c981f223243b27abd5db04e51fde25b94f6872f12240e0869d2f5e0fd47bf8397082a1a1433b87b11eae444c7f08b831ffe1fda7bfc68130ee01dcaed8415300210c21cbc6290c56166c24483970cee1a1434091212fae1ec434e97af1efe150a88dcea10da61daa2a1c6591fc22ccc079914904ea44ac0b396730432237c46185432ce2154488d4f57896e3d5a7ffc7bd0f72447a3fbcc490fee3ffa553d2f7154e444289cc7b70f7a4afa624cbad0f6e3122894c3f520b542fe08790bea027039407580df202542fe058905a8913105424446cb887a1662244c6850d9605ec34e8681091242fcb1e85010b7a2d927bccf7924c2143c93250bfa17e16f428081b5085d42fe8ba82d29fab12dc8bc873905266082365c4150372122434086852c7a1a749d987b108623fdc58a90bf0b363f5436585bb22b606fa85fc17d03760fd48ba862d076612bc41c90bea2331ef47ff42d3a766576c16950bfb20206ec214887c931f20344c750ab897e27c27e2c0e71f893f56c8085a110f931ae3a99ac886a70d4c6354e5f9cbe42ac0e38fd4a15742fc0e290aaa1b343648f581d9232512262448415085d3fd64458a489c47222c5c7448989121ec434e86851c463dfe25b84151ead3d6e4458b849c47633c0bd8f5b0c5a12bc7114f5bb19e16f4711c1b51fc2388c7ae8f5b28b2237c10982191efe10a48944f5b9666021c88997c5136e136c8b887b926052cce7fa87b91eb512263d8869d091219dc340868526b606e441a963d22f2444c7f08b8323a61ef48e744898912166c3d8869d26b61f8c3f7887716661a04342915b1eae3dfc365963d03713dfe88c8fe09eaf4ecca9a84308d97388c7f086cb0f723dfc52d8ffe8d973f841a98e230d9644e47ab512b9efe1ee47ab5119a2561ee488c51718f7a136a889d11322e142ce8f090b3038e071485351d39fc2388c0e390eca39f388c0e38ffea2271ef48e750eda1da1ee488951cf8f6e4b428b8d2cd0f724c4a898d2a122624582869c2932aa539ce73990d3038e071484f50d3a18e07648bf4f7ba34263dc8f84e5fa316434c0ec91e4957345c472f8ab929752c56b938b150f723dea7f0d3651fc146fe90381c523ad455e2449156866b0cd4aa9515fa31e078c86a5119a2be48040e291be9f5b3eb488c90b08013058c00451c983e258d28e3c08f017947062808025099255ca21fd333280a5c1c21f51b5812e03528d7c0412399469e6bf8ecd2281467e0809a3aa33b58f40df400986ba00227e4c0411f9144660e89118a2eb01fc8ba519b80f201d4316517b9e023b944515179896e1ce48bac07b0c5945c672f9176a2d712bc21e8618a2cf1344890516582ee3dc284ed09d03a207148f9515b82ee456a8b1d18f2496076c8f3515f8392073c8bd515b90ae0554a1c88392d6945663ac958e9ddb1d4cd0046c98d923bb2254c4a909150b4616482d0a2af5a0c2805153ad2a1eb42119a22a29f0a6cba9514b844a09428a4d7cf2f9606b235cc8172d4d025e01180972e510b4e3d6952c85970b4c16544658b6a1ae42324be987c62fa28a2c03102ce50828a0c02d1aaa110a127d7f7102e093a89ccb2527325eca898c32525b9447688e91388c1b44c43069220a27f0c947a55133a29e4ad41929278a23b48cc1929214a217008c885511ba236474a825c4b7283540960188035005e40927aecf5d20953f260228fc89ddb3bb488e8163226544ae89581c9038a467a895d1ed039e45aa894d0c302c205b48ce87bb235d3d760738f5ca0973d7407580e32095408e0188033005e408a7d8d21d247648b489f83251f614486012991ca237237c46188e1006259c4b4491c8975b436488d919287d30fa45d787111759447e8e981cf25f5446e0f1924e98a317ac38344898fce31420dfc1bf09110fa638983e8a217009c0d650f18b1a1624cf64cef8eb633ba861c16102da469a85dc08b32e51ae635c94a6a15f3bb485750b9b36258f285ad7072e2a0d5282bc04120ad42ce85d81cd22e1425e0ea9096a15f595400a80f922cd418607484a128f12436074821111c2238c4518a871219416601a80e920c13b960209058843745248a591410436447a1a9c0e706a512262448ee52166078c8b34c6b98d60d4a84ed16b0396468a845d1ad039645b2841c0e730c11b260b386c8a0eb09fc142920a98d703ac6354b9d83a22e72836d06d258e1244965506d893a125c9605069813a00b2831c281051249f2830c49928f1416e18e81aca0b30114021919aa0af010c01f909c8ea307143a84fe380823f8a82ad61b207d) (q (ReplayFast.packedGroup 6 0x562ca27836a817f11c4357857f285a147c8e789a3017e0a6443691bd05ed36ae4428daaa3e722146804b678fb61f543ee8b670c7d47be4428d94a3db221466951eb9a9634ac0cb8c94a3d3221469951e594ee02028f1c80b0071358e4428d62a3c3222c6d251df910a35c23c6c7a904da1c1a059c78d016547766b4888b1ad5476e6da888b1b6d476620b93f6a3ab15fc412865d08e250b475989a310da21344f045818d6216044f351d396ce19028e7c4bf277262f28dfc80f0ec91d1e389925a8ddb11c4376414b82961d1a6accd5913c2095438488c9291d1f9e3f687e68f8f1e7441e87290f8e129cc1851bd84aa3562586c255161946ee3d1979ca35f0284ba8400981ba002283ad05b20ea4a2413f92b88883693c4fe8440a35b08945845075850e41d28d2d23722760c9490c47e78fce1fec3fc8e1090f310e4bd444a58e6621e4252518980fe01ec8c451a38522092a8ccc72f0e5a0202661c27f050a330cb839282a32712b4ab1518d895a63e2863d0c720ea4b4a8c4cd112ce945e62e284ad2b0945662588e3086170c2c1a7510588320094c0950bb892a45e284ac1c72175407e7cd90949f2b41447ca901e9d4f44148de81cd249910ae42d84072abe10ac16b91591dda3a9c69b515fa8ca58aa856d0ad22be66f236ec78b0db9461e1d2823f069945b60b2916ca2f3128c930517785125a228b6c171230143860b6816123513b368709199039a486a153c7ef0b850a8e3c6915927fe141c15382a31d99458e8b1916c96b301e45ac517196ba2f741fe8beaa2db2dbcad18bbaa2c72dbc1ff9162870f09c41c3516b842a5b2a8b1c40316f1456e06d9972995732ac0cb8da4a2af03c48e3512b82c6463262dc80d1016203c62d511f9a6a04ec64a511984aa524288bc2ab080e50fa84fc77f213d445613682f0a207499c8ea81cd222943f605a80f2a1f30eb41d58080977f0f8c1f28bbea17f0aa485f50bb81b642ea879c0f11475435e86b81e3232143b65de8b7d16e6065c5cd41a3910a068a875d41701ce5742873c79d21cd43a62048206a1cf43049c54f0d850a3c32871c7332dc24e72834d10b2242042483450db8f4668a43e250b7a2da42dc0e691dca1a31e7439586fea197432c8b150ada15a073c0e69102a15b46ec0e990aca197432c0e781c523f9432e8bb81c92375419e07380e120cd431e143828525c14196832922901c6413a832c0e701c24192860c4b709661f2a85fc26105e10f4625783d0a17b02a424e84911fe142c60d6831a8a7f011c026853e8c7315ec31c50a9a22e071c90350a38eb21d7c3e4509f8eee2d5a84ec79b0f020a6cb6487d9084a1f54a735097970e01b45d8447d88fa00b27ffd0fd1ffe475c0e69116a1234d0456a5081a8c62b526c1cd83292d41f64a98476980f1b6c868918903b2478a36dc6db217a07348b946db838e0714854431b86361b6c60381d1212d41d614182891e020d549394ed991ba237c46694592ca604fa52fc0ff14bd290606d8a4087231ff41c84e45a146432a600c0e51db11cd62da916a8157038c055431b83021cd2093c3ff024d0c4e189831a97e739145f9422b863e3002064c0df01910416082822a94bf058452f4a2f8cc628ba52bc28114ad2f0e13c8bc2a0d709dcb24506383de676282dc28520c50d2e1f9834a9d3b0a4c74e4adb895a2b6a823c27730fd2cbe1488b2e8b23132c2c847b38ef21eca80dc1652f7d1bb63cc86ec87970f2c218500f919a276a347d0eb0d1e427c0e790c69fff07440ea90ac9fab072c0ea90c09f8b2a1c8e64fada56e0c9493d4f8d81ce03a49664f7f87ea4e8a7adc045235d1d9e3ab87670a0d3d5e149822c9e4b1f8cce44e55a04e0af48be4e23a12243a419290da926f205cb5e44e1926e4c4484384e126112d9683a92090502488258acb1531d513f622280a905d60b9427e4b15962a198c32f8d56962b356c3348d94954f59f40de487d82da05848d6454f90fa153a4eed06b09c6139496b4937926e41f426f9080926f138c272930091931d4c7e7487d9eb6395243cc2470d7121de1048f25040921d60b681612355206e0b391548fef0b34b3e478f806224da39dc73b237e072c0e891768e77479c8c781dd24d51b7e91284e5208116fe25985be8a07217443185030d850fa61f4926a8dbb090436f409d813a53ba32ccfad324d16fe07785748a8703bc352450393624d2c1e1441188222322280cfc50e75122625e897288232774c8691a287d3497c28a90d4872f42748c3409d89120e5c0d7809d072e05ec1f4862d31263ffa1f4c5bd0a050f46259850085bf48b48d281cd21e502762448397035e0274127c75d0fda105443e409d8f621a741cb8489049e1a14340919b29f21964081817b026a085418f862d095e12dcaa1848f036219dcb8791752f5e215c9ad887510ee10b4b4e86dd07d2150ccdf81ad221602747ab878f05660b7c3db8c4910c62a9a16fcf8d1035093e33b869d049e5cd435a87b10fee2c52127c24f10ee388c217424f872e16dc2df85bd0f62122442b87ff0d0a18a412783d1201d093e24483970b6e215c2df87ff03621a142de87b1049e1b7416f95e30f1e21e45b242df89121a1416f887d07a30f4420890be849f12241cb85bf0b6e16f442b87ff03620ce4113824f052210ca7bcc49107893d6e27184df208d) (ReplayFast.packedGroup 6 0x630a3aed01f3229068e65081a319d915366a5854d1ad51d565b68bbd07322dca39ac3a506151aee5c38b9b28de2ec22adc4a10ab51ade14a9188894b1294bf846b58a7e360a17dc10f05f51aae1839afe88570fac215436181ce0d821c8c7ef072113d604984f48c3b1ea4716454787e6461a279c7e90e6904161b7810488cb13c48c6443f895e11921fcc8110f650f36a7d843e87471fac609435f805e280a191c83306bd0bee1e69128812f025ca9642bba2963052132c2792dc9093e2558acc82431e24702411f8cba3aca089c2810c3902a64088dfa80af41f444b400d8fda1d7400682bb00ae1a7443d811f0152032e2b58a188153003415d80570d3a0484065875d0fda21ec08f804d0ec6011c2a387f909e6191c054811309ca093c1fc8e1a849f0aec006805725321d74032804d0ec6011c34e854700d615d400c9a53017904863ae804d0ec6011c2a387f90fda13cc94c80491d7e39447f894752015032e3fc87ed09e64a64026804b00921adc8038f631fd6235494d4057a532013402487f31f821f9c09080570ad6032c54d82fb0cae006c00c86b515ba2b8c3868ad880af04843f987e725320134025804901521fb43ae8b211ece015c4be82650b4658a45984057a17a015c05480351ffa3afc6748ff082433f0494c804d0096012435b90071ec63fac627929a82271ad435b8aa9154a1c3455040cb809a012494c87f30fce3f0454d82fb00961adc5548aa5049e184cb14400d801a0aec089933b116d0036191875d02260aec3f6869d10f6047c3b187f90c8e1ad43aa86b70e62529460e94ad00f609d41498121001a3c6c065861f07f1032e77e875d0fda1a7443d811f0ff202a4c49860f19ba4e8c72d97230b5222141d1400d8576330435b86b50e621d5408994ad02423b2460e82930eba52943f6869d10f6047c3b187f90c8e003430f83f9019602a47f68f431ef23e921fcc885162900360658cc11d923074149827500f652943fc87ed015200d4355989307f2183c1fa93a31cd251e410c84911e763e5c0068e7686471d7408982bb0fda1a7443d811f0eaa28642b187c5015204847f58491008a1ec478a80cb006a529460e8f831f3e09d40b6951a857738343f6875d0eaa1f0c50c935b023d093e35a86b71a45044e12786a91c1226542b186a302261fcc3f387ed0eba1fe43aa88d105761a6c3058f7f0d750aee46886a9132a15c42af86a302261d743aa81c305760c8c35dc7c507f3529421943238eba1d543e281b50d461aa40898f6b015200d43f687fb294a33041fc83230d7636e4a6a8ec91cfa3cb47888f0919d23a3215dcf6b015200d435a86b71e2a3fac7fc80cb008a05bca1082750e6e4dfc15d900691a31aa470489950ac61a8c08987ed0ff246c434d85cf0c16261c0dd88d10381261e4c38af30eaa3f9ca47498781523c547fc89871cfd46c64ca955135493f9e9528f6b294a33041fc8db91d9239f47888e5b1dfa5c8c42883a2932b2864127811e930f169c4ca898696433f0494c804d00921ad435b8afd16422cb45dc82fa930f02a42d3849b019659ca4bec6b50d6e25f44c34e7d815200d40659478930f1ad435b898684170f941054ce98b4633a2579caf3015108ce1198d269cd3059c0b68e6895e7168c2d48e7c953702a435a8a9b15a6113c5794f6b9fce02a2796d533233d36e67b5942904fe3cb235dd2a11b723c421fcc6b50d765cec1fc91b0a54b5d9cbb552a182e205bc77e4f6ba8523daa94ec2cf165d4a6e3758af8a07f00bc81f529980d601a4985438d851e0e32944c1ff319d436eb8c90daa50f1e7c8955283adc244aa93ed0a335ad485e3c187852d025ccc3e5518190b24dba85bc325242d20b685b8827105a2ef285bcb7110422dca850d0b7214243240ec9180a143071c0e290a0a4f7078c8135273a45a5ec427a5271957242cc26f8e5ea4db01f403f83b2a46b01140209172a2571f2cb4b87c89fcf124424d8fe68a071ddc28150e1a0aa4384895923496b72d744428b5aa4cf3a849e38252a4cb0b9429a5261970e22145c25257801622145dd5139a2724bac3dc92baa4ab28646a45253b0ae0bf2659ccb31a052a8e20783b292f325e45514bc389f25fc2489c2791786096447f8912a49f2864a67475b8eb6527a926c7a1133e1f22909c325242546de28a962a89eb13d48db481ba49a05b440d524da46e05a489d524ba44e55fa924c9c3043e2d5a923c7fd0c1549162c3860aa47b09fc142827924e148ee0bc923c879f216c1e752338946127492a522d859a0b543b552278fc61fa4304501b8082406a2f8c491092a4c122f3c5f10bcd4876a8089da985730ac636521ba1aa487c8c79237001248a2897c031006644ba3ddc15132cd156e3dd855aa42b0af411c516d85220eca82ac16f22d934de69b83daa0430a4c1254c5da0aa408261ec49f0c35135641784d4985b317436b8197185930ae62c8c3d032e30aa904c29b32a526f641289e1137a2152778cef129651236254848ca3eb0c148fa448da7ca12324eac9d5144d39962388e64a40f15ac3c28504817f19743cc80bea40b203c63f4ef187f63bc2659cdb7032e32ca900c8851af147fe4428bee9a37221468d51fd910a2fd28fac29b35e9473eb95955aa22b466c2ba4b678f9e2d9a716c2a9222926ee46e89ba8a3f63f4716436b860e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5344618911935090a8e1518c7f14320da41ee42a3854653c46334369877a0da4a568c5286d314d4621877d0546319cd6f8c7f0cc612f4355850b0caa0ef4532885f16d6061c4f587d3178e0f7ccf0840d06d1217ea479aa5099619fcbfe86a28d5714d462183bd14ca0ffc200885e854714d462183bd14ca0a8c63f8a190cbe20ac3558c4b28e6226c50b940f0ac6314cd4589f307fe217e5b584cb18611aae151869398fe6a7450c43ddb53a312a151d32916d61a4c29a8c4314ca1aac32a865310c2312c63080bb178e0a6c1ee82a318610f765c983dd33d231dc62990ab00151aae9948b6b0d2614d462181871d5e268c1e48c3117260f74cf48c7718a6002c41784bf0ee239921e4c1870afe0c1c1fe8d2f10be0f22349c6650cc2314c3498c66854714d462181870d5624ec49f898b1136575c6308d3510d2319c35196ff0d0212fc62940bb87ee02ecc8b8129054514d629a955890d3184430f8ae718cd14d61de95b318fe06442aa8a1885b3215c3d6841510d20a8457d853522a60b62886c62b2dbd329e92c910d039a47121c1c607244e161cd4d8ca686fb0e0c1be98cea31305b48c3c0e717a9460604c80d4a2f346740dc4aa1954217d4a1c44898efa1222585c6d1067237ec5908b0aa2d70d1cb8350e98202055cc0e90e8854f1f8c1534ef59dea04728afc493284124ae07b892aa2970d04b83453b808654921bec37d0a751bd60bd98cf025a04049d1938d0bd2360a29bc6f50a6e5a422a2c54514bd44a6a2f89daa2370d740b0962ea1e705bc2519420a1d317a456e50bd81b6457c520509d896a38c2240c58722f107d604a852b273a1064aa681f5031a5ac4240438f8872604a172c207040a0b94175838ea0fb149caa6501fb03a407a834c4392cb140d60968101319e0dec1b88b05203f17a43ff500b94761e0cc4b50078386173cc674ffd89ae5d1a7fcc7a31f3d3fc632b96169fdb15ccbce4feb93f626844bf9a71064e2c427f3c34f0cc22e1a7e0c77d18b621927d2c56329393c462d286169cff074c0a64d358cfa53d2699c399235134c609d8ec89a5f20cc81a4aa1954251c2696c6930d02346604e86a298a3158c34086a48f4b55843d28c50999720345f64c8f8a4e610260ec04929892fb625f86530c712e0630f8d8e968b4eac5a246358f321abc25f877f0536453c90496db13fe18d44b747b5822a033a1a7cd331cfe47a469a8d3117da0d3c2138d18869f1ed4665829b0efe47a469a834f1702307441c8835191e34bc4e9893d335658546964d31a3d234d442b834f082a3c4260ed1e926b634d23dac3ed23d234d43da8d312b261fc41d447b5911634ca2aad117281e534460e442b880e10ac3da85552c790d3e99491e91a69042e0ad810b069d0516cad8597028a04d4d694f9f9b921f2212bc2571f2f3a2456a4ba7974e1f9c5dd4f83907a5eda3fac79527c51f963f287f50b8d2d662b78b589ef313dc278876a9ed74e742ae97f09ecf059407b89db0b4a595a7b1c75b05e13d0e18d859e9d2b39a450c8e950fcd3ceea07840d1e6309c44644f218f965fd42194d93ab3e28be20397fd08611f9e51787e6974f28bc5cf866d0cbe2e9a5c4c18134b528be333866d1b25047e238811e87d760fc1f5983f145e197c3338b889e3747bc6cb434f825a5bcc1a74f158f9a1d940c38ce48d6b1e0ca56459383226642136c59304da1ad21b4c787295a0fdcc5587a3054216cc1b49ab505b13c468dd9abd171533fe6bb8cff0016065c6574f09adaa281a77ec3e1213911f61f18d1487ab064487483ed08124d1cc6c99a88627222c6bc4199832e2d7a0cac3ed080e5564aaf83d5032a066423e83129d93209cb014ebf830e203418283e310ca25cc4ff874f33dd3ace1f38c209d2b19848f04e8d8f8a3522265daa51d1a503a0a5c6830996052a3c0c7790f022d5a0d1c1a3001539067208a609d1b15cc2b890f89cff222c6984995905e1bb2243c4031d4d05262c785630ae220fcb788609090e05244ca43eb945e0faa73ecf31175539de1758be49cd328648ed4e5b81de53e21e5c3cb0865003600691809ca300349324e2d801a5a7a70dc00d24cd38360069272879f00341e745e7801a179a704c00d2459381600697d89bf700347904d0f801a343a6dcc00d21e5360e006916a9aa700348344d37801a5f6a691c00d223533a600696b68597003416542d1801a0b4229dc00d0a75155600685548133003404c4be5801a2f92660c00d1d2928ee0068a3a89ff003427f4535801a14d21a1c00d0685320e006966488d300342344bdf801a2f7a0c2c00d030925060068940989f00346414c1d801a57da60ac00d3385304e00696b297170034c5a4b31801a61f2590c00d311514960068524822300340884af3801a60ba298c00d0a610db6006836c95bb0034bdd4ad9801a60b2566c00d2e152a8600696b495370034af2438f801a0e3a501c00d272117de00685f6938300349c2476b801a1daa3ffc00d0ffd26561348dc8930f1dfc3be8bf092fb22145bd48d5875e0ec46e447c38f86002a468c43508ed22de401880d1b1d21ee03a80d48ff712fc4e047f988161eb49e247f3935e60a23f6c1751a211f9e6da86611b451f164458d4a87d7354c3368b8a854b2c041f582a51a6e10ca3e1c8851b69167e50c859e8f6720bc73247639f52) (q (ReplayFast.packedGroup 6 0x1a32026c65b003a011c0248aef14ca1a3451983cb1ffd00760268049003a181c0358047110a187c032858f15c6656c4f989eb149101960268049003a181c03588850c3e18442e781d9008e28645718b170ac620343298acb1ffe198c5f683e923ae39b44ed401f87f62bea00ec01d03b2006c00c869d0cfe19cc55481ad07da557a00ec06b03b2013402380490cfe1c0c34e867b0ce62ae400e9aa30b0e20dc7da881f107e032c0348067076601ac21983df07ee0fb4442885d05462a9458b8acb151e29e452c83030c6900760238049157207640df806b00ce006c00c801d0ad6007c21983f507ee04d42cb81b8803f07642b5806700ca006421481bd34da02f200ec01b0032007400f888710c2218c589846f056e2b7a381c06b110a2922346c06b0cb629944f744ef910a2962205c2a10f4651da1e9c65f0cc62ada1e5c06b03b215741e583d30cae102c577934f15a5102e99c886915ad0f4e0358a9f13e647a21e5c6550e0621a48f4406b80d60764026801b0032011c02483d30ac61a0439e868d09de102c0d683ca87a71e9c1e947038caa194c54b43d38fa207642a4801b0032011c02484150f561fe499494ef0cb619dc0d681bf145a28fc51b8a4914861fec51943cb863629244458a4280d707643e981d907a6196c1e58aeb00ce0194034806b1562195c38887bb149a1a0c33c8acf0aea1c0c58d47bb9562195c34e884b0c262d42388c3cb15d62ac432b83d300ce019400d8019008e0124034806b160e19cc33f8a4d15724f840d643d387962bac0ec806700ca011c024806900d60f4c5838b511b7a2d242b58ab10cae3ffc52684090f762a4a1e9c3cb15d61c440ec85630ad62b3c558865707a62c6c32e870396a20efc8ea8b290d122ce21e9c06700ca01a40358a650e0629321e5c1d900ce0194034806b079653d45838dbd1692158c5678703149a0f4cc764703803a011c02480691ffe0c6c33588631c8a0fd41fb81b314ba092c7ca8ecd057a10421e5c3cb03b2019c032806900d61a743e98ab10e06293442588190caa2c6a40cc3cb03b21a74033806900ca01ac3e98703149a20649a79acf0aea2114583484b808e01248814845959e019c034806500d629345a880490b9e1a6cb5f8a6d08e22ce442f8a7f076604ec6994819809a011c024925d239607348874689809a012c34447038d3a1524032804d0096007c03586830cf219fc5678b1b160e146459c87030ae91f4e2b587119b7a2d221e5c61116a2213442281d90a920134025801f1b7a2d2435185630ad6196c5678ab109760f2c58d9acf160e1bb459c87038e061e7439287072e660a9a1e5c1d90c2236f45a4856b15621a8c5a8884b00ce0194026801b0032011c024806900d618bc32a87110cfe161cd518a4d0c162ae441f81ad07660f2a388c1d90ad62ac43178563159e2c1c34d99eb2c851bae3578e65128d0da63bc83688d131c94381453f8cf2299220fc40d14e9076620f8ab503b228645a4441f83b236f21e9c06700ca01a403584131499076655a86a907a6076420f87d10036006429f8b2d0d4a19f433b868515fa290c0d684710fa514fe04e86890cfa105c00d8019008e01240d6831b1fe90f4e29f801b0032007400f846f0d5253c404e41d9883e21cc5e387ab0a7e1f4400d8019003a007c024806900d61ce40ec846f158628b455b8acb2bb61c441e98a6e83b301a43e8806b0e721eac0338065009a011c0248b6b1032295437591b9220207640f291fb25e619dc8a446eb8dd625da52ac7ab0fa2006c00c80490dae2be4aed94ed14e619dc09d81ad161e061c8b74977a20e143c97d481980d201ac39c804d148628cc51f8a4908e21c4497a441f883e2062439c3fb10e620664bb8819182921ce1fd8977009a011cc398ac710e60fec4bb87ad10ae20643b582a12bc6207caed87d114aa29e41fe8bc7149129566038b9307ca222c52a4c0791162cb25c9c80307f6222c53a8a5507fa0c1c521863517262c4a563cac711162b2a5b5c04d0096011c5b54bc78d0a1a9229fc6810a7d2ebe3d18f62954b2c3c32a8aa49727064cd1a4409808e0124204819104052dae87292ad0a1e4aba57dc04b008e0bb2554c04d00921fc49234a939526065c53f4a65808e0124d7049f3adce221455449eb8cae3ffa434c61f1839217e026804b0f3a62623e9c04d008e012460347a7b3d21e7c3e8804700d21054a9646f1902e1cca377c1bd34d60702355cbb1110a2eba349d0cf03aa07448534561a11607440e291f6819b57ec25b93eb051e20ec3d399830c4e158406680808b2f03c405e4535894666921eec2151b861ffa1decac50ffd0da62bd84bd2a950a8e1518c6d06d219e4ca0995b3506676c0c98c4b0b2e1a8c1ef8c610d4a192c3be865731ea3fc42a484b9037246bc5034369854631b4b0a83bd18fe0da4a568a1886d331fc50c83bd291e0a8c63683692dce312c3398c5318fe21641de8a650e120f7463b879d0e56543c7cf43dd8f362dac3378535188610043578a61142a21b4d1086ef178e09545c587a323765344d42436998a631fc63383690d26312a1b4ca1916d614d462184012ab6284449c82a318da21641b486ad0d5e666c6398c7707ca1e743929a53178d0da625d8b6b0a6a310c200955b142651ac50a896b0f3619bcd108bc717161e8c37891bb081a) (ReplayFast.packedGroup 6 0xc1411a877b102628f422d818b01490d1638c8d4a832b0f8404384c10fa502a635e806d056a15ec04484bd0ef2113c3288195046a2b44d3880a91372196c308896535d506560368beb027a1af415a8c210e121c340cb8c1b2d0e2f72036c19507da04f43848089102601b45fe83451fd6196c1ea8b5d0cc219946028bf72bf6306c3868c20868b19443bc88650912281c502818112c625fc1fc406d81120f9c0448235032a0fb435e865507de01b401b8ae908964a3c92196f9257a462496a419581121af46958bf1046a0fb432983e7032a0f5c713928e832b0fb464c86532b4e27fc9fe8b8732f634741f386210cb606547f34237a7b6335209ec13d0f8a08da152c661068904f6044813d0549144632d86a0854b52fc11b40cd8cf60334b774237811208dc6c682d90caa0b045fe8787054a0f8c678993f0aa90a9632a82c117fa0fdc3c3877910262194503948d0d8a08bca9f4237846e3524044865305822fc42888cd50f0e194c35e8b01054a52b411781811a3a1b14b6c99288a23022432982c117e21ddc35e83e31d7e56dc35d42c1a5b2569a11bc089027b19442bd881315220ba425e813d043b152442140898d7a313463184bd0ca220542bd82370cb60224174813d0c226ba2044cc4d0ef212f46318651089e0b042738961135215ec044898104390b066318c4d0112268cc95898116221af440a83bf32de232c4cd88c712ea230c227857b0ca216ac2518a6714d60b0444f87170e361564c5e8c3c8583318c626844f0af6194404489810ef20394b04896113520876b6e82a28113318c3bc8651089e12f4a4689632706139cb04828301ca12841608089166a597c10e42c198c6113c3bc89632c1212f432884e701ca52349c182370d7a20545338a6b0d5a5b543b985110ab251244b89459077e25ec4bf93fd140a63bc43282c12ebd0efe2bd8651089e2c440b585aa846f1de46318651089e12f45338a6b13f62a44aa09a711346268414184a312c625fc2739609162203940b5889f00c623c44e7821d0ee65124cd583bf0e45087610e8b35046d1f4e2bd829b060a28f41e3893d127e523444d932f0b5218fa131c26304591f46a1c812d2a5d1eeec928ab8822367b408881ba8f4f203c40182a30162002a388d8cf2872056c0ac8c110b8e1714014807d2b051c0e20a93b30dae1e6423889c51ab11bb6314801c88bb01ac2be99ad08ba1a5605b801c8d1b15e4357882f13c91a2640894e30b5513be6438992867f0a8421080d3287d0b6616c888b1a510b6619f8d251a52208c69387a305b234ac20a9adf265a109ca778d1f16fe345c33b879908e235644e281aa867f0cfc693448788be31ea19fc2d91a5620d4685431386261e74243807709dd0c4e3ce857111890b664428d28831b22145fd414b8842158c341869527de501c0c6814a83571a3434482d9035667a464f83f506250b669008d7b0356339c19f8c9f060e0c4c16c8d7917f2209c4458d7726526b7c5ca8d6d13a60ff409d893b28d60d9c1c986ec867f4804aed8d7a85b335e416c833e8ddb1054acb42d9a40235ec994878705b106ae90083ed035635ea189cce706261a269008d7a86273164344831317f25b2449d946b0d1a6b7c3cf8d6d265a2e5409d8ec91af10c4e38183131a4235dcd6f879f0f0e6c04d298d6d265a52b42a4870910662e546a684bb0cd61bb4aa38d748e076c0c346c3131aed1a261fe93291729033633d80cc8cd3019c895466382c2517c0a140cd890603321eed0672456038c828401980320f7205dc019017510ae00c842a8cbf00647fc44cb8032132a0a5c019029514fe00c88d4829300640a444ef80323e7a0cac0190329121e00c91e488df00648cc445f803243e220fc0191aa5102e00c9140881300648d343e9803237aa16dc01905b502ce00c80b287a7006451543cb803229a217bc0191d6d0ae600c89408533006415c4121803204820ecc019139506b600c8ba48353006422f41a1803206a2093c0191bed032e00c8df2810300640d0406b803237ba034c0191bcd019e00c8dc880cb00646d9404d80325092025c0191b51012600c8d7e808f00646aa402d80324dfa00fc0190059007600c8080803707448664019803201a40238409222e013452140198096011c176806900d6067420683fb0032019403581d90096011c2b1856b08161e8c178829916821c2400d8a15142221b449c801d13c2012400f8a810dae460c34486ad15110126277806a803f0fec0ec85630036284449c840d00d6274c4428a78803b2a1452789d314dd006e03580652ab62214565401980ca01ac0ec80190ac62bec1fd841300364db4516401980d20064521853f1625006e034806b082610345218a251442102c9428a1c803301ac4338dbd0032104c57d4019803201942bf806b1056076452185630ad6007c5168a290caa4d2200cc62f00ca01ac00d8019008e01240e18069003a01340d68a8b037e049c20f404d83860134035804700920fb4c1b840700ce121c53a401d83860074035886703b2006c00c80470092158c88b869b216101a603588671b79019e00e806b10ce07640258047286e101c155869b0a5a0bda032c01d00d62214581404d803a01ac0ec804d0cbe0f4c2b1888715f9013603581d9009a19a43368065121e2aea032c65b003a01ac0ec8a651112))) (q (ReplayFast.packedGroup 6 0x5847358fb91f1e3a7c10e835706e20de41bd84691e9e593c0cf421d9dfe058474f81671cd604040b68f8f02de3ee402f815d1bb61ac435786ad233e43a4b8985cf0b3616f47d997ff1f5d067e35986ad063e0d0411d8f2e832b1accd46418b863e0e7a0c4c93913a504f6a0b985728fd03f634b809d26b903963288b45285d02a69cb8ed080e3100477e406d80da6a7401bc0e5006e02a403680710ca6344cace8beb05821c4c68a407180da50043bb80fd01ca02a4aac818100e2307c5fb888b027901c60c086530eee15ec35e823507ce569c1608973140e281438484bf291a35a47008d650f525a1c2038c9d05760c0c0388b2706b64a5209ec4bf1d6625ca07ec85b00da304c15580e50d7a02a440a80fd00e615ec356888b1842331c11a83e70ca60c0ca5c82c12dea1c2409e95fb1b4903f62bd86ad183e002c32995a705821c345028dc51012067c66240e5967a31f201bc0a900da039401b8c7d17920a6c3b783b50d7a2054356862f28fa194c43289ff27fa4d2c07e8c550f5e06240c38af10692196c0eb81e73216479c831918e831310745b640fd897e1fd201bc0e5015215ec35e88150d5a0c1407e8c1f1afa2d1c3bd83e10536194c43282c1006e2c9c1058117140e2814226828911da242c48e884906b60b0c3c7832c81fb0394036876f060a0ed435e80a9102a51f407e8653023221945ae89ff27fa4d2c0c4818103163014209995117ba065c610418bb33210745fb40fd860a15ec356818b269623b4b6483050ca60b0459380fd0e121c2c1ad8a7d2d0e2cda0c5c235060a52e20c4d94b12e504663298ebe81fb1dbc4328a05123a281c485948d060a08d414d82c1164e082c3a382c3065a1c5438b835b0f1d02a605486bd056a0396ace806c8153318c0548bfd07ce216c409806d0d7a1ab4a848ca3060603943c280fd1b1e20743868a27104e362448c88ed0f3a15dc2bf83d32b9a35ca07ec30307ce283c1cc8d8e81cb318c054950919460c0c5fe83e701ca283c1c983ed080e10b2072cd8d0e26363a054d40100db022403680a927b633c2044c06d0112204c2bd80e5089e194407e81890b56184408c96a313f506261f8844f0ef22604a4689632706582411780a105ad04f65dc8dc681fb01b4072844f0ef202a41fb80fd130252344b193832c1208bc0508d85139a344a07ec0e5011215ec328806d023264ac0c083f7089e204c35e85b1027a25844b189a9140e03f49c1413d8ca20fe208cc44f10261af44d189a1113652344bf8a09270616c407ec3271f810396054823700d902a609e8089102618bc05486bf01ca27fc07e8d2b33460f8c43240fd81ca27fc04486bd0329039609e80a90d82022411886bf006601b415986bd27fa03f425e811915d2087432a83e3032a46fca368a070312062c2c180e4843b04645748089027a01b405480fd26961b0411886bf00660c1415988130d7a1ab4110821d11da160c2c286370c6212f418283e3032a0f1c503829f01cb258c44884e709da22bc07280a2843b2ba425e93fd0fae19540ca863f140e06240c5896309ce13b425080e5043a5d7a110c11915d2022409e806d015203f425e93fd0d8208c435f8033060a0acc40986bd0d5a15fc4768655032a176431f8a07086e06240c589631122139c27688af01ca5d7a08cc089027a02a407e88130af6194436086bd023216ac4bf8a05032908764578945112210dc28686e708f10466044813d01521afc36080fd27fa27ec32884bd0d7a08742738963140e065207ec8130d5a34ac2bd86c10d7e18bccd183e310ca28144bf85ab060a15ec47688471a9502a60448305027a204c356862f01521d0c08c80fd1a5615ec47699a307c62194502891d07a903f608c93fd01520a7414f874f0e860224182806d056604f440986bd04422ba4572865507c606545038a05291a2474363832d0652111c0b4825d01fa03e431f425d91265d92110c6ad0af6113c32884cf2706220cd3888ed0d1226e42e9884712ca260c27383bf01ca13bc61e40a981121af4054857b05b208844ff8194844302a42bd82d90ef212f45728ae90b0a160c0448305027a204c356934b27c619541f18b4d10ca0f1c502818b123a2c64196828902d2047446088fb111a229c372835904b902a6044830510261ab408c80a911d9046604486bd13fe04640cac65507c63f0208ccd2b022f0c141f194b881530224182806d027a204c317934b022e34ac1f1877733460f0443280a9140a0d6c48e8b18822f207c09e86ad097a1de49f186e30ef21ab425e93e30f2202249fe8305027a1c2440986bd0caa0f8c7e0863f07de281c50281890316523448e93830d8e0cb41948ae91b12111c0b4811d0e02230412a8221111902a63178d2b192a1ddccd18ebf170e1c24b438d450e1667146a4833f1a3901b609e808910261af4356806d056a15ec0548aaf15562fc466a877b046a0c141f0829b068a0f5ca6382c3058e0a1c08b8195014a0464457832d147a23fc48f8919031252349a588ed0d8e5b242248891114e0d8c22543d787c20c1411a857b1026242448e879307ab0ca44248d4a822f0a6c1f08305046a1dec2bd88131146225c45788fb07aa045c1eb82c71212241c4d4891d0f264d2c19483c72d92062c1ad844b0d8e22a4224888c88971ba412e43d7832a02921eac29b07c2) (q (ReplayFast.packedGroup 6 0x2060638f4f053a3db414f830b05220d5c35986af018e3d3c12d88fb11ba09dc735803104423ebc1ba8fab008602047dc819f312a3edc25689d11dfe03c40778e071c76074c59d430b86ae1acc35780c71e9e096c47e88f104423ebc14f817501023ee43568f2f208e0acc185849f09463edc7df82951eda0d4415e8e06864f23c4a2c86ad17865fc470384d714c50c2e1ab86b30d5e031c7a7825b0d5a0a7c13b8905139e240c735803104423ebc0ba804301023ee40cf88a101ae0b6c7df884d0e4109de1108faf053e0dec1b880c71e9e0d5c6ed86b30d5e1ab40808b2127465a7418f8f2f04ee5942110c29f018e3d3c0408fb906ae1acc35886af0d5a126c1938e6b0202088413b8f2f2d3a166c1858452864f02047dc849b018e3d3c1ab86b30d5e048c185c94f1206097a16bc6b30d5a0c9411d429f9f1e0d5c35986af018e3d3c13d825b11f6237477f819f28fe3db2127c4b1069a2c2c14986d1300508861ab86b30d5e031c7a7825b11fa252c0408fb90d621ab40a8c49b0227114c2d18fba818f02047dc8ddb0d621abc356837906fe0e147c780c70b36044c0b98b211f5e126c229894f1292252c4d6895311be09f47df8151158a1ffc2c38d37049e070c7d984770ba23ef40fe8eff1c76036c53d415181023ee41bc8f8f018e166c35686b106fe0e146ed811316423ebc24d8453129e26b413e8fbf1296237c4a8803502e60e047d5819f1e5e0a0477f815101ae018c107804503ae08847d985ff1f7905461478cfd213a3ecc7db80451489044e06383791f1e0e141bf80811f720d5c735830b022624b44e481511f5e09f47df9ad114ae3cba13ec6af0d5a214c14484a30e410546040993b018d044e735859b1f1e376c35688c311e2044c797822306aa205c3ff80471cd63ee47dd96271da6023c0e040c786f23e3c0408fb906ae067c35786ad018e3efc429828909461c844e789350741048e35886ad0b4e114a063c3791f1e0e141bf83571bb61acc356812304fa0e141bf8ddb0fd20a7c0a88f6d02460de47c780811f720d5c0cf8045092a0b5c7db80eb018e3ebc21e9677069a3cbc9d180331cd60c94b8d42d781023ee424a8045033e3bfc07380c71f5e648421e967709ae13e479795491c0d0a7e7b6812306f23e3c0408fb906ae067c35886af0b9e17ec7d98045092a11dc4ad895312664dc418f93a31cd603ec77f427d8ffe360c56293a31e5e39ac192823b11e224b452b41519f6612ac56440c781023ee424a804506ae067c35886af0d5a00d4bbd8063126225744a8847708a6184c2d3839f1cd60c7c9d140818102031c7a7812386f208c2063c0810246376c13d827704fa031c7c78f2f1f7e20fc2f485f306e212dc1a140c784f609f47c797f51f7d020609180c71cd600c40bb8357033e1acc35780811e9e010c12d88fb1dfe054414f8e3b01b6225c247862c853f05440638377037505461ab86b30d5e02047a7825b120a257406386b10b9e17bc0a885f31f7a3eccbf4847b1f6e142c28a8e3b2c7a396c0db40819dfe0e047d580c706f20c2c7c781231cd60d5c08680811f5e12bc15d85ef1f7a075c59288dd11c2254c4978a571e5e087414f42bb82ee18b2040c081018e39ac155c5a91f7508de02297111f6508860e181c92c0a3b4a086c0e71ed902061bc8f8f018e0c2c1c2837f024639ac0bb83571bb61ab416b8f4b064a3cbc04087ff158a1b54b888fbf1f5e3ecc0228a511292252c4a98a45043a624c7db40818516088c0bb87e9021a17a469b97f32fee12bc21e956301021662091c0c71cd60d5c6ed86b30d5e166c77f81230b7616d46418e051f1e0c2c7d582ab1e960c94797822104b608dc7a7829fb5a23efa110c8fd11f6230c46e97b31da65ebc7de81d70425048e77f859b018e39ac1ab86b30d5e1ab47d7812306f20a7c7a7829d04b623f4461894b3152294407a85091f65048e7d7822102463bfc2cd80c71cd60d5c35986af0d5a3e3c15582bb0fc61fac40b82d71e9e0e2412d88fd1186252cbd98a511da63ecc2f991c885af0d5c1aa913f1e5d0aee7d78221018e172a155cddb04f60a241408f4f1f7e3cbc1bf83850779088608685e931e60a7c7c782210bd20434c79829f0b161fbc3fe87e91dfe166c0638e6b0062067c35886ad0556114c4a5895111965eccc548ed3000a07bc44f80db1c750aae1ab86b3093212742488fb71f7e3ecc22098130dfa38ec7a7888111b63b4a14fc1c31dfe166c0638e6b06ae1acc35886af0d5a0de47a7829d04b623f447f88c3129622ecbd998a908a63b4c003805b03de030c71d429d84f23db2091c59b018e39ac1ab819f0d661ac435786ad063e0c2c1bc8f4f0246230446388fb129a096c0308452846f0d5c6ed86b30d5e16ec2da8c831f1e0a2412d8f4f06fe0e143ff421d8d621abc2e785f31f66125c23b40c7818e087477f40c7818e08c67c78221850a3db210ec10106ae067c6ed86b30d621abc356821d2746166c2de8faf04423d3c12d88fd11f6252c46e845314a2016c7d9820f03861422110c37f070a11a210ec0c71f1e0d5c0cf8ddb063e04cc1ce86f5125e070c4708212818f05dc0cf8ddb206a0dc41bc837b038605442348f4f14720e9c1a081330086466c7d780c71e5e5fd4c49803504ee3edc4868efe833f376c35986af00ba3bfc0b3816f02da) (ReplayFast.packedGroup 6 0xac2e7978106ae42440a1410d806a020474f894f1292252c481946311be3bfc086848f00c2016c24d8499093a12447dc8fb71f7e3ecc0918e6b022603bc0788e3b1c0e073456a412381023a7c02086b30d6203dc592888d0386073404184191c75044e0408e9f0d661abc0bd82f71c623e3c0c18f4e821b3bfc086803512a23bfc075894b11be02047a88e9e82131ac4357850f08e903ee6ed828504f20a1c13f8f8f1e9e3efc79797fd04462b14bfa8a1b0662011c3ff40eb81023a7c020819f039a073c71d8fab1eda039c031827905ce3d3a069c1af1c0d032604380ff11190206075808102263b4c0f98fbd019239ac8cf81090b9e03ec7d940c981d6044c76981f31f7a07bc71d80c91f5e034c7dc849b1dfe067c091894b11be2902089c0c91f5e034c7dc849b1dfe044c73585a702465a34bd9411381923ebc0698fb90936020435886af0d5a467c2e781091f6623444aa894b0225042677f810d0102467c2fd86030b9e03247d780d31f72126c07581c31dfe067c6ed86b30d5a031c18f82151bf62b3479783331f1e0a04c2e821681a703ac77f80c91f5e00d4040819f02ee04247b88ed301a63ef40fe8e3b007e036c045829c81a705dc04081091ee23b4c77f919f1cd6055c07a80eb038603247d7819f028e3ecc348850b217a034c71d4147833e1ab41558ef4821305dc07581c31dfe03247d786b10d5e1ab42e785ef0bea17cc7de8fb3092223444aa8945129622ec4d5845109ae03ec76981091c7607ec7d5814710e219c20a3cfab1da63ecc357850b0a1a3edc2df8011292643447dd868b0c6621c46d8410981b646da07dc0c91f5e124435788d1128a03ac77f81ef03e238ec7d5851505e903ae77f8081025a03ac7dc9789037503ae040812d1cd603247d7819f0936169c091894b12a2264c46586172f66173c9fa8ed281933db40cf8eff0192238ca3f40c9819203ec7db80810d62256407594391506173c2f98fbd2fd23eca075c959010203240968e6b1dfe00c407d8fb71eda067c35886af1f72127c0758fb3069211dc7c785cf2de503ae07d8fb71f72127c4ba80eb010203240968f6d0212173caa6850b13bd04267dc8e6b1da64dac7dd40eb810203240968e6b00623db407d8fb701d6067ca9e978927ea3bfc7c78fb90b9e0a1424f833f1332265c47b89ad150e507c16b827d1f66010c7978fbf1e9e088cbc040c99eda03ec7db80eb033e070c08481ef03e63bfc71d8fbd32e20322084c1c31eda03ec7db80eb033e3b4c0848fbd03fa3bfc6c58e3a821303ec2888f6d01f63edc07580811bb605dc77f81091da6051c7358101233e16f49d19713303a17a48748dfb1f663e3c797804509260f12084c1c301f63edc04086b12f5e04248b281ef1f7a5c4c2e78e3b1f665fa445f8990828f00c477f84af02ee070c7b680fb1f6e03ac0cf80f9028e000c04580871c76381c26c827528425dfc2498220828f03e477f803103863db407d8fb701d6067c35986b11da25dfc46e859b046e223207dceff01f63ee40408ddb028e5e24a388aa1025a00a42dd8adb036d051e0e18f6d01ce03ec7dc81770102067c6ed86b30d5a051c7358101233e16f4c0e85e921d24e8c7c7831f1bf60a14108985d1e5d051e0e181471f6601147b680e701f63ee40bb8081033e00c410888dd12a623ec0ac859b0d3a3ef410e81571ee20a740148ed315b6021c703421d82ee1ac435785cf043a11dc23d8fbf00c214540ca8e3b1e9e0a3c0084159833e070c10888df118623744a9817701021ac4357977f2f6603d476981572f5e07bc2e78fbd1c76145423d41479eda039c07d8fb902ee0204b8985f315c203d408081590b3639ac0e1977e81f712b47b68081033e3bfc07380fb04ee051c0968e6b05b605d47c78285068a13e41a48fb31786166c1a096731e5e128c43c8fbe8693039c022849517a90d1625680fb04ee051c040812d0381015e35886af092a015a16dc081025a00749e480f1036d09de018802f1cd6381c0b980f10039051e13b8fbf09463db414381c301f63bfc07384ad06923ecc21c82db028e00740778e3b007e43ca16dc19f302638ec01f942084ef3bfc7b680811bb609dc16d8f4f02a63ecc1a28349050a09fc7c78f2f02ea088c5848a1b198233a21a2cddb0d5e00c40198319068a39ac79786fb00562c2cc384349808a070c0738081033e1ac4357941f112e238c4a984770b9e467c5928e6a868b00cc0178f2f1fb2381a0a9c4392f0a5a840a942db84f20b6a13bc1c31eda3bfc0738081033e376c03084951f6610e4bc296a102a609dc7a74153af021bf411494cd0ed503ee7b68eff01ce067c35986af00ee01ec13a80fb03860d147df909d02a63d3a1a2c1c304ea039c0cf82db1e9e0a347c784e904f90b6e0e180e7033e09de35986af02a70964480821681f709d403d80771dfe12b47b680810d661ac49e4815302b204b4769802101ea173c735827700623e3c16d8d111f7e3d3c2518043068a03ec71d808b11190d16359841915ee3eca13bce6b0d5e1ab41a28fbf0526427479782771e9d0d167358ed304fa272446196271f750d0614082d72c9661aa19fc19f06533c447dd430b90a6128c3f9827c853f09f4c489814853b1acc358815702b203d40e1888d301509de192967e84433ecc2cd9710818f070c9d1859b1d31)))) (q (q (ReplayFast.packedGroup 6 0x23ec7b680e3114226b40c78fbf022600260778eff1c76031400497df1f6614540f5c69d1f79063e09181598d5e1ab40a14151824601440408e9f0082067c44b814781c23bfa091c0351f5e04242de8f6d050a0a1c13f8f8f1f7e3cbc3688a4a82133ee408481231c0d04260848053015200d47d780811d3e2f0c0d78fb31dfe3b4c24a85450219048e08480a102463cbc0a381090142048c7978151006a3ebc0408e9f1bb61acc3578f8f02b2063c7df96770da200ac21e84391666691c5848fb30ffe093c24a810d1436256c7a789030305063e029819f061505660848051006a3ebc0408e9f00821acc358802901ea040cb3b8ed31f7e021cd79827c82a308c40a3d69d020606f2091c12304fe3db2091c053033e048c7df84a3028e265cc08414781023a7c020819f157e3db2091c1231f1e3bfc0298051015200d47d780811d3e01040cf8ddb018a038402b86631f660d5c1ae81531e9d048e084805300a200d47d780a9095a020474f8041033e0bdc77f80d71eda031402b82111f660c9c46f410980a602a401a8faf01023a7c0cf8ddb0d661abc356859b0246381c77f80c501c2042474c866304223ecc03084a306ae237446f8ed908723efc0a988fb11e2135cbd48f4f1e5e41ac11d8f8f063e48ea091c59b00a6020474f81af1da6048c77f40538b9e014a091d7e700b6063a084c4953106043207dc0f109f210e4aa698530a5214841658a3a80a702a401a8faf0102042474f4051815200d47d780811d3e00c4019802f00a601540288e6b1e5e381c77f80c501a63ee407d859b2036173c084c5d50bae3ef483e8fb281f700d47d780a9006239ac0198f2f005e381c0698fb901e213e43578319095a020474f8bc3157a464cb1b8fb3005a20dc7df85d71f1e214c57f40d381e212b40bd85bd157a0072054c0351f5e020474f8fb701a63ee42578eff01d202a4018802f1cd6381c0bd85bd035e3b4cc0397e681bf20ec31640a981be02a47038fb71dfe03a401a8faf01a63ee425780811d3e067c7dd84e31da23b640e085cf02f616f431640df9f76037c77f80811d3e3db40698fb9006a3ebc0e88fbd0152381c7db819f09c603ec73585bd020663d4a3f821501a63ee401a8faf0b7a05ec7db8eff01d2376c46f88e328b225d4055855b1e5e3efc19c89c12fe503ee77f8e071f6e138c07480351f5e020474f819f2b7e237c4719459118625d460080ab0236156c1598f2f063e38dc7df40a981be02a47db8eff01d2034c7dc80351f5e020474f80411bb606bc0768e6b01f6070c0e781d12c7a3eac7de82e709fa3944ba58f4f1eda471c3c58fb304f266d4249859b125503ee7db8eff01be00d47d780a901a63ee40d78e6b01023a7c07b809501d2067c768977f11ba237c471859b119a23c44ba97432ed2173c07d8fb308725534bf8850b09ae522cc8180611f7e59dcbfa81228153037c71d80a91cd6020474f80f71dfe38ec0e68fb701d200d47d780d31f7212bc0cf8ed12efe2374471859b12a623344ba97430b9e04247d9954d2fe2142c9bc84d70aa61a0434187b10b3d0426249810881533bfc0408e9f039a3edc0cf81af1c0e3eec054982281bf3bfc7db80811d3e3b4c07f81c5028e38ec04580de828f3bfc0408e9f1da607147db80e9006a3ebc0a380832fce5e342e780fb1f665df435240fb9f6e3bfc0cf835701d2034c7dc80811d3e01048af80fb1ed9051e0408e9f01fe010435986b1111e237c77f80811d3e07147db819f1da1034e0698efe81bf037c01a8faf01023a7c020819f0d661ac444780eb119e142c287813f1f66173caa640eb8d661ac40f540d39f6e127c0408e9f01d2034c73580eb1f7a17540e8815081d700c40a38e0701d605642d28fba82b30204be98e9e82a35e547dd40eb81023a7c0e181cd01d638ec4ae963d021a14e47d9414781023a7c018819f02a2266c0ac81cd1c76051c194415981023a7c07b80310082067c35986b104222374466888d13b602140a38e3a82a3067c47380eb0421034e7db849f01023a7c06981c51da63eec7b681af1c0e00bc271897901d5051e01a8faf01023a7c2e785d72efa3eca069cfb70c221a84074849f006a3ebc0408e9f028e166c74c85cf0bae3eccbbe954d1c76142c069946311ba29ea069c0811d3e5e7cbef80d2828f03a424f80351f5e020474f819f042223744a9810d1f665fc426b948b0a1655342e797e71db2034e0698ed2821b1ac435785d708ed00d601a8fb90d5a1ac40868150806b00d477f41239f1e0b5c797403582463edc0408e9f006a39ac07b810d0d621ab40628fbb0b52619402d8452818b02040628e9e824700d4735810d0d621ab41558e3c806b00d40918fbf093a3bfc0408e9f0082067c35786ad1eda0a1c0738063139e050e3dc871e824700d40918f6d02863e3c77f80811d3e01040cf91868287050c7db86b10d5a0434091845102f60f2c0788fbb09ca381a0a1c6ad0d620434091845109be3eea091c06100b612642488fb71f663bfc004c0811d3e0024062c1c5039a07447698e3b30f23ef2004c4b7001238ec74880ef1f1e044c47d89ba801305ec7b684b701023a7c06282f71c623e3c0048f4e818b1acc35780f11c0e03147a78f9704b103160788e07010a020474f819f0dfa048c2858567018a3fdca3189bb1f1d048e37e987b0952) (q (ReplayFast.packedGroup 6 0x26bc46088fb119a0d5c0548f5501263e4c1a0827d1e6a3f7c1119021063e3dcc14296ac81531acc357825e81270d5c1bc83731d4a3f0c0ed976881231acc35786ad05660b3c7b98f3504fe0d0411c8f9311de23d447d88c72ce2047475280f502ea3f440ab804facce3d52002c009006a173c027800501032b6c01280c4800b184427c84ad022a1f9400287f72cfa0b5429885250fbe676c27a8b8a800b05ac07881b3095a1acc3568005304a0acc167808106820244003811d118e23d411c827f1d96022c71a409181d600c435986b10236097407a80f701f23b047148e871df239fc76b40058c2204543f284f9004a008c010808301260244b99881709f25ccc0b580f1036612b401886b30d6204240548113253a03ec08d800504ba011401f8e42800b05ac018800501f23b047148eeb01b60c8208dc0310d661ac40758ecf01f20972084c4f9095a00c407886b30d6208bc1a0819f0d0e03ac12e80f701f23b3c7438ef902ea4f2c0aa40eb8086010401f8e251c721fb4719404f81e2002427c81b3095a00d42e780310d661ac402798252cfa4e6cc4b802500460084041809108c6054440b8081068203ac08485b503ba09740ae816702be046c745845f02ad0776020803f1c4a373471c81771906055a0cfce2d304d013e1fb8008806b002401a804f024600c435986b11e0606cc76d80f92f66230446188cd11be297c752819f1fb65ce471f818f807e063a0cfc1cb0425063e045825c8247059c781404f895a13e40d980c5004a008c01080830126024404684632e66013c0a88113068203ac091810980621acc3588e4702123c3a091c0210126024404684f9095a009423197330106044c1a080eb102e045401880f10d661ac42da818f024609740d497830235063e27c84ad004a118c2da9733011a008408a80f10ea65a843c186870d3a06a430f862b113227a40c78ecf1df6296c71c418faac2344435b8f8310ee055c7a140eb902e13e407880f701f23a1c6e88ee701d63b3c2da99cb304e320c3a986872e26359a0a8c4f9102e06cc01886b30d622cbc369811b0246097407b80f91d0e37447608ee71c5205dc06d85b50d3a187c14e8155028f38141044123808a00fc7238dcd1c861dac294967a8237059c0b48efa822700c435986b11d8a38bc77780f9021300fc0b3825c81533f64040cec51c5e296c777404f89f203140129733095a118c046808301e206cc01886b30d620acc16786b9009e3b1471780f9007e02a412e404f810223d446388ef00621acc358834101d603e408e804f111903ae7738ecf0c560f2a062c3f7304902a615986b30d621abc356815d00ba017c0b381691dde3bec11c83cb11de12944a984771e0d020635986ad068208e4823828304fe3d247b48f8b1a0a3df2029c6b30d5a3f5c0d98f131dd2059c0294035801205ac01a8fd70d661ab40d98ee91e26014e07c97b3118e23d4029982505660b3c7c08f4100b709fc11c405380621acc3588083011a097401f8e4a806b002402980351e063f340d98edb01f24dac52d805b1c7e5dfc04681c30831014e0b586b10d5e125423b97171e2100d600484f9036600d4232919305b2193432a81aa806b13e425680090c220454a9787e5006a6b1404087df0cf614b429386811c1260946dc80252d421bfc029408181e2002427c81b32fc61f9425686af0d5a01443cf879d00a6120422c8d3d0caa369a029c6af1b3e22146ce40519c12402a01ac4f9095a10ecac2858909ea148c3514009806a3ee402980811d3e002473580511ece3eea01ac0091cd602a477f80c51c0e038402880351f66020474f819f0d3a08447de88dd0bb6403a028c113015100d60628e0701023a7c0048e6b01ee014405480351f5e010435986b108725f047de80eb2fae173c0848e3b010a0794a294109823600d47d78439018a381c05497c11f7a03acbeb85cf01023a7cb3d84d70212070c0ee8e5b1da5046e06281471c0d04260408e9f033e3b640f840eb81023a7c0048e6b01ee014405480410a1614ac71d80d9010a079407540d38d621abc24b8474818b031401a8faf01a6166c05484f9001239ac0408e9f0d3a3bfc7de85db2fd63ecc06d967b0a5638ea062c0d30b36002473580a901023a7c77f80c51e6d034e05480091cd6020474f80d312ba235c08489db0227031477f4109815200d47d78bc31f6602040848e9e81a700d47d780a917863ecc56d802501a63efc24b80811d3e1ac435784770213176c0f540d3815200d47d79825056603c40048e6b01023a7cbda8f2f01a623d4463811b064a3e3c0be83ca81a7002473586b30d5a411cb5c8f4f1a0a3e3a004c0351f5e02a425686b30d5a04240bd85bd0246002470384f901e2034c56d846b003a3cbc01497a131ea0accad482392c9a044a004cf6d02a2016c01a8faf021216f405480811d3e00247df84971f6610e4bf897c109ae3ef40c7945911be07c65ce8efe831f02a401a8faf014a607c0438e3b03ea3b4a004c123021205ec01a8faf015212b435986ad031e22f4004801d02260a4c47e8f2f11e248520c7c15100b602a40408e9f1dfe03140c781ef91ba3d42004c10902a2016c09180090151063e05480351f5e12b409181091206044c0778e3b1dfe031484041518246042402880351f5e02a425680811d3e01040cf815128c6) (ReplayFast.packedGroup 6 0x12b435886af0d5a038c14280531cf639640b680351cba58dc741849700c625744e7847508ee1c7c28585cf0f62445201ac28501c61acc35682bd006a08e2029c28501c65fc473a8045005e1acc356849502e2227c03188f1139e09f47419637002a08e472e400380a237a473180031cb1001e02085d700ad000e26b800328b2237c0298e830102399c14a80068103038c59f405389ae000ca2c88df01c6020426b828700a639741488007800e3a0434e8e7b02de51fa003cb9d1ca605d4035400381c6119401784ad1b9e57844db80ab303e02941598e571cba3884001800701de02a474180c51cce0cec14896f91a465c1c4e88e611ca60d841758e6e818b61e474080ef02da462410c88dd119a125c73a84390a56604cc4285cf2f72394a054c2930da2613cb3b409191be2cfa040cb3f1ccd01466f48051012239d406e8e630102500c73d84550b3600bc6e780e3018a3a04293907d2cb22bcc2e78e53008205940549add1d0502a626b8dcf2f0a02a47bc40c581f20204a01865b01d6157426b84ad1b9e55349ce95af2d4a398407d8e2101de03144e840fb89ae1acc357825930d223f207cc0811cf6115426b859b1b9e399c731829f1d065e147bc855d2a9a55fc054d1ad015103ae925855d2a99020622a80eb0102399a075c0eb1d060a1c73140eb89e25e147318dcf04fe09e472e8e6106760b44b8340dd80a2024473a855d0c3e5532062c2910153014c72e409180a2118427884f71bd200bc35786ad008a396407080a90122399c0b680c51d06125c14480db80c6273c4278720818b118427b84f101520244733816d01c2011401784ad018a036c73d849517aa398a06dc4d71cc60a140298e5d0526034e315801c818b11845ac409192a6038426b84ad01223a0c06180ef0ade3884b42981f1cf651640b797d481870a541e589d102fa394c73d8495021902a626b88dd115626dcc0f8e571c4261e40778e812d1e2e747299887079e418a048c8fb1cc60a1c35986af00a6397419d835504b23982029c6b30d5a014a040c2851cc5014e15e823911e622bc05540519bd2398c01784ad1b9e038c0288e83010202440298e75087202a4c29850b0ac614ac29485270a4206147108e8105a208945978e671cb202140b681d522b5014e14380c30aea142c3dc80528187125c02286af0d5a1ec438f89cf00c6057403382911cce05b472c409180a20204741828701c600bc6e7807700ea03bc2b28e591c4200fc04280a91cea125c0489189115e22ec73380a306760acc8d1955304a6009c40b9641018611fc28a81c31ca62b6474040a988725534049c61f090102464a280ef1c42396406996890a2a05bc740869d1cf50206741828701c61acc3568e5d057a08e447988af01020166077805881031acc3568e5d047223cc45788f9139e23bc4a98e830d5e020473a849701a61c7c28587b10d0d02063998817304e181402cceab1c41014e35786ad092e034c9d3871e80a300546e786b30d5a014c72e827f00a208e2029c4ad1d3a1b44b35878705925f0c3df876a80a3038c01ac8f112220be200ac2b3057a3a7472e4005801200140298035002a03c427c81b3036a395c6e784ad00b21d4c3ac82d509f6014471087df0a1639640e380db1e8d01660da8e63036a13e40548e5901e212b4c4b88171b9e024c71081b31cae016473d85b503525e0c733816d116901660da8dcf0126388407884f90122020402c40a981e213e40d98e571b9e024c710808b007e024435986b10d5a0acc1678e631cba016413f80331cf608e42dd85b511de223407a80ff1ca605dc30f869d31e6051c0ab409381e213e4048967d0a62149434399db0f463832048c761059a28ea040c1b509f212b407882cf1d3a3a0cb548b2f053e399a02cc0dd007e03c427c81b31cae373c25686b30d5a3974019827f00b208e41599825312e36e401299cb2f0a396473a816f038e508a02cce5d006613e407888f100b210e473a84951cb205bc44f405991de254c4788e5d00661844a9794031b9e12b435886af2e66120440b99cb00b239d424a8475113e142c0ae846f0d0d0166a6d87250309014e2cd8035810200560da8e70800b0024002859b0102014c01a8fd70b4a3f4c091859b006203e478180591c7e00541fb8fd71ee63c0c07380912fce3a92048d67d03025aecb9c85f51fb6698c2ae8633217239a202cc6b30d6200fc045888d11ba016201ac123006a014e0d98eda806b00d434e8fdb0b9e3c0c01886b30d6203e40298e3f007e022cd018a4080b3036c0e3821080a7166c00a80359fa616947eb40158d661ab4781805305660b541678f73006a3cd400a827f2d15014e27d967d096606046ef96c72c7a1a7415d82e4806b377c0e181c931122f947e1401581ce0842002c009006a173c002801500a63f4c091809103663b6c07c811d1196250c02c8e3f2cfa135c126869d1fb5016607c80310d661ac40c740158b9e00c435986b10d5e05ac04881b31db603e408e88c1118623ec46f809301523f3400a8f5500860974041808b1c7e106478181c314f6016412c401581523f34253816b01f2047446389af0b9e03c42fe8fdf094609f47c9828d13a23a947818f73050e039c00a40a981f205ac01886b30d6201142eb85d104ba3a947ed808b2e7238fa049c16b03663b6c07c811d118e))) (q (ReplayFast.packedGroup 6 0x2c7479a40138012001400180131c3a37fc0228dff036237c470e82871bea05bc07380511bda21340524051afce173c2ea85d71c3241f47074045850e002400280030fba1acc39f87cf0fb61abc3a686ad1c2616f40d884650d3a37c43258df51c2e386407387b90c66072c10981ab11be238447185af11e2255c48a8981130a1c7417f890b1242213c163832b0475004e00480050006014c0098101008a01447cc85bd07ea63d2028c10103620cf49d185c10b7216f47878de11ff63df47738c832a76467c0e180ab00be084c2e78de10d621abc46e88df12a6516423b9761163a3f9415980511e7902ae14380e11bc200bc108974911c20acc15e96891e7a3f94028c291066a2b32022c17300a206c419e93a30b8216e40228de31f163c7c7758c8302de51fc46f9459163a45b47a24045867a4e8c2dc85c10202128c0228dd91dee320c070953b233e173c063404589460cf49d185b90b82166c0d886af0d5a0a1c022816f1ba6320c8cf85cf109a1c84c488614808b0a1c07184a3274616e42e0859b005e02ac6e98c83233e173c452804500863c1c7798105159902ae14380e309464e8c2cd802f2d4a51fc47088e328ce5a2429d852f0c2e3d6471985cf071d01467b48fa71df6038c02840a589461abc356872112ae26bc47089970422401c30d40518c22014414384a30d5e1ab442681130e41004e009802f014a06c40bc80ab023a038c0618ebd1d163a1c251828702de5d24a1082b3057a010c747914b1d25030e071802f008205940618ec10a6a3baa061c1650082038c01786b30d62021c02c80ff11ba223c53d80c31e3d047677b8ecb1d2e038453d810980b22372055c0ab1dee3b2c0e28e9681933a2c74381cb1d7502ae0558e8b1d0e07242148ea28157038c01786b30d6201040b280ab010e071407f8f1f111e030e2518287113d02ae0b284ad1d823bac0e682871c52001c0778edf08da0072052c02f1ed23e9c74d90551df6038c14384a30082225ca10805903a207347678fa330f238e2009c0a503621a740098f691d363bec767856102c2016446e80e30421004e256869d0b7a11940d8817b067a63d4014992d08ce13dc903856d00d65e0c68887e335023c947b580130f4a08147a140a59efa3ac478780e302c206c4773808180b20714c054053801200140018053014a1844040802f1dee038c74580410211020600480a501560324004802f072605c407080c302b2135c23286af10a2481c2ae8081023a19f483e8c651b0e194c6d7411d81c205c40178009036204742e7907d0d36070c108974711c23bac91a986e823b05c41858ebd1f963baa040c00b0cee19e4443811d177a020475e415988ca464c428816702b203e20b3c2d902a205660d8864c82a3194c69c40f98caa036e32b81aa8193038408e80e102e200bc7c58ebd2012036c04085d5173a3fbcca78ed88157038405281710b360a7c75e80ab0431030e0649004814b02940d880f90b7a030a07cc0e11d623b9c06ec059038a07ba061c1b101c21abc356869d167e23844ab80c31dd63b2c144884f0f721c72061c8dd0186016475e40c382da038401788dd11c201648bb80dc814b0e4c01781b11d824e0478f8ef71e1e3a2c043805901c616f402081631156225c052849709ae5fc4783405380a6030c075cf0f0b7a3dfa061c0f902e600bc256817103623b0478f8ef704fa038c4e480c328b200fcbaf8e2b057a03bc777828b0039036e02284952311014e07c81b100a6036c0b680e10432237c470945912ae054413e8eeb163a03440758f4482a33b9c58e80d11e7a03ae159916a81b705b40708393005e3df47c580c310a60a24022830b01b63ddc2e7907c80a703840b98101095a16f49d1831f042a0d1c19b861920b613cc0758439003a051c7c580531eed051e0b686b30d5a0c2410c835711be607447887ff0476375207cc0f91e923d940718ef302da06c4763811d1ebe16f49d1834701a2048e15e8f22823b05b413e8113899a086207cc3931e0200bc02180f9068e4e8c2de81131dee038c084411381c2044a08dc1fb1c0a04b2089c16d021b1acc3579987043103e60218173072600bc2568297003a035c07780eb01f2042678f8f0f02e2030a07cc043005e1acc357816d01f6030c7c58f4501f2393a07dc6b30d5e3df479e8e4701f30af448940eb81de04042de84f303621a749d1856d042a0cdccdd86d90eae1bd443b87fe81bb3aa475d97f103963ff2029c02f04ea03840b6805281b7128c35786ad0e42255c4e788e1126a036c0b8830b053e173c2cd919f27460d5c0c540db9df63e8c76780e1039629ea062cf93018a3a92064cf9d1d6a031602080c3894600d2055c8dd00b206c4775408183a207140e690091dd661e47274059808200bc35986b1019101460b6816f1f3100d6144973704f9005624b80451c163e4c7e9802f051205c413e89cf00c6038478140039ce237a4256805100065fc42318e75005200d473380151d06398c01780e31cb20a1c02286b300b239ec0b7800700ae394c2e781751fa2055c73083572f1d016624b86b10d5e05f402c89c712a6602202cc28702b1005673880351cce5fc473a84ad0d661ab4b1b8e5d1cb20384731801504fe08e447b895b116601640614035806a398a029c0450d5e1ab424b80da806b5fc473a8045005e) (q (ReplayFast.packedGroup 6 0x1141bc802f1581011602c953b03860fdc71b805f008a37f40088f2280bf37940088e2e80b31acc1ab8c831b9a372c6eb81c704ad014619e93a3052a62340d881051c2210a46ee40458d661abc12c8e892ef1010e19e93a30b72170408081b11ba6320c214953b005f467c33f8208802b12d435986b10086010400a8ef71df606c417b8ec101de37d404380ff1c5600bc44888bb2b95005602180151bfe12d40708f6903620bdc0778ecb1ce601640f740158d661ab40738045006609fc00a82bd002208e447988af00a2014e0d88ece80a312d40d882f701de014a00ac041096a1acc3588e0303620bdc6f880ef01fe37940458014808b12d40228e031bf20cf417b86d130e200ac5ac96cc808b039c0b081b1008a0acc0408ecf1d8a0cf471b4045836212d40228ecf1d8a014419e82f70da261c447e80ef0056516471496cd09ae029a028c6b30d5e3b140278ec7009709e412c404580b222acbb04043896a3a6c6f681b1067a0bdc74380ef1d163a5c71281c700223a3c71b82b3034d004635986ad04fe0af4b318b1c800f00d400380111d163bdc0b986b30d5a0a146fa8045063e03ac02f817100863bbc15e82392cc22002021c4b50d661abc14986d130e2013c71b801d00563bcc15980ef2d9a010c1af8e2b09ae596a022c6af0d5a011477783470da261c41138225274631c401585c10b72374cb6687ff0de63de2022c0e3050a05cc35986ad057a08ec47788f311f622bc0318ef322b203bc7558e2a802305b40088ded02e637fc02580631bfa45640778de5008a518c0d8887f1be1012e47d804591ba51fa008c16d096a1acc35786ad005e038400880450096026c7a4827b00a23ddc21c90691f0e06c476581cb04225d24ba388dd11be238415984d711f623c4a338e9d08c6096c793859b06ae08ec8cf83990b9e185204dc16d28fe237446f88fb28b2018c0d88ec701a22c744db82b31e46135c74e4063850a065202bc3471c6d014602186b30d5e125402b88a10b9e240cb33919e809705b4749827b01c20432022c011009e012c0228e97009e3a3c02586b30d5a0af411c88f3115e5d840d88e86808b0384017816d0d661ab40b9915901de01140d88051057a08e447988af2ec2014e7558e2880a338d401f8ecb038e29eca1088dd092a518c7bb8fdd0872142cc3d404582e64564077804f1c5e01440428dd501c200bc0b68a231cfe23847998b690702054c79c4011802209ec031804f009500460b680530022013c04d85bd0089026e07086b30d5a3ac479e817322b23df407782bd1c8e08e4042965e80a71acc35780450b8216e42de8eb102e63df40d88ee7010e014c04d82931c6e013415980ef1226391a04dcf7d1e7a0af4132405383623b9c6f080e1063e0d1c7b780fb02363f1a022c1b108ca03840228e871dce04049d1869d063e08541a383370c96014c765404582da011475893a3068e3df479e8091857a0342022c46502da1a7432580451d2e0324ba3974909ae0af4b1b8e8e808b038408093a3063e08541a38337008a3c9c029c1470bd21b2a022c0e10d661ab411d88f1012100467498dd71ebe04042de81b131ea1bd476383471e92070c0919748800f00d402280070022038402981b11d8e042459f4063850a3d22029c035000e00440b1804f0096014c04d81d1039a0294031947e814b3b2c7c398791c69026e0b1804f0096014c070821100c7237c47881b10d661ab40318eca80a70384040405183623b12025c281050a3c9a008c045000e3bcc0278eef0502013c77786b30d5a3bdc15e823911de016402f40079bea01146fe828f026e001c709817b0b7a0044035846503621a743258751040a2e0c70b4007808a37f40278df9050200cc6ff8dcb02c6039c003804b1c1e0d5c0a9404f868e6b42025c6110d621abc0258e0f092a001c2eb80010281012e6e5813708721bf4bc281532d4227f4a668c8f16565e343b586091be2026c114804a808b058c02288fb11ba013c028947f1be90146022890300a2014c02f4063a42a3b1202fc1b11d81014e01780410d661ac404380ff1129014602288fb11ba058ca3f404f808a23ec46e8dff1dee038459f40359c1600d47b9404584f6011201ac0351e05011635986af030500d602780351f26014446e88df11f65164022405182da51fa022c0351f260a1407186b30d5e2c74baf8f3505660d1cb8382591ea900d625a81b1067a0bdc14a8edb01ae03bc7818f731c7e071c01a8ea5311a0114a31887e808b377c46e88ab14f62c74baf8fd31e6a0accaa98468806b00fc043802f0d661ac407f8015911e22e443f40138012001400180131c163dcc07180151fa63c0c01a81b1067a3b6c02280dd1d4901166ef810127462c142db8c830c3e467a01acfdf1ee63c0c7c980351d4a0114027c1b11db50116080816d050e038c01786b30d5e011446e88df11c223eca2c9689163a5d7c7e68f3505665c4c1a39707009d01160b68a23272638fc0e58f751fb500d67b98f031f2605b407181b101023b6a00acf031fbe128c1438e0b0d5e1ab40b780151f2606c419e8edb02863f7c14380e3005e271c4e489cf00b251640318ea5163a010c9d18f35216a3d5200ac16f0946184470580e3005e0e4c13e8035002a03144e48043007e3f340b994591eaa38fc25380ef0a560074c42828b1db6) (ReplayFast.packedGroup 6 0x258c9fe84eb014207d468a81fb0cb618f43e681871b4a19fc5de41fb91161ec401b804b1b6e07cc3b88655097a1e9c43289ff27fa53d46d294731a1a173458a8b89177907d63d383ed037a06040c887650b3e196ca7a8e9483e7222c3d88037009602c415183e707c605949ed8d1483df222c3d88037009602c415187a71b6e1aa4352861f0cb636940f780d10caa1f341ef83e707c6059468a956b08665ff488941ef8f62222c01b804b0d5218ac314861f1b6e1a9405882a3017605941f381ef01ee1a6c3ca84bf1a9e345414d810f1b82205c09084610f125c1434a41ef91161ec401b804b01620a8c05d816507ce36dc35287710d0653f42cf8dc1046a4f8468a830505363bc4aef805b8f72227201bc88b1b6e1dc43d8880d0af6194c01b859f00b6219415b8a0513fe03dc4bf898b27fa07cc35486a50c22196c33d85ab28da18ec6d2844503de03420f9c5490aba03440c2806f0c225a8a02dc88b0f62016c068959d02ca0f941f38d152b3e0a8a0f7c18715ce33bc68a8073198d016e1ef888b0f6200dc2cf8db70ca615ec406859b09ae12f402d85490f6e153435486a50cf6184432d8da523360ba4a368639281a37044d08115088a262c6d08ae72aea331c151956b08f9016e4458db7097a0f7c329857b101a1dc402d86a90d4a18440f9405b89ae0f7c44587b1006e167c6db86530af6166c3b8805b0c221a8c32d946d275a268c050948d12c606f40e08d851b8207bc68a912102320f94151992302c907be4458db70c221a8cc3c87b1006e167c329859b03de03dc33d98cf080e42b20f7c50b360a567cc98405b897a0f7c44586530af620343b8805b1b8207bc35181f38cb618e49d68115014207020f7c88b0d3a07bc0f8d3e11a2907be25e84d707be222c3d8859f0ca615ec406859b0ee20ed408c8c1707ca0a8c4d189a102ca648c4b1897f22ce658a01bc88b1b6e1dc43d88d4f1a2a00dc07b8683357e1a8c2a4855d0c2203440c283e5354e05920c2c4bd0ca615ec406897310ca06045038a0512c625fc275886b0b5900de44587b10b36353c68a8db70ca615ec40687710a161e5425f99eb12e621945918181140e28144ff865b162a19744b1897f0d461a9430885490b5a16ac08a81bb03720fd41fb80a1346600dc0b292f10be66b0c90481851fd107ae0d8842e8317062c33b8d1883bb12348dc410f8d5a1dd417188e90f7226a492d40cb8ffa0c5408780ca839712fc2bf877108e21ecc4c685e2839319840d3c833079221740b7418f808e06a40978129102e007c02384590b865c143764185892210d443740358ce6678cb7481850ce601a42c7933732ea062c01a86a53066063c927419f8f960a3c5d741958efa200c1708864831f15cc9dd87590ce6134499c858f031e189c03381950fe229dcc20860e832b1da4d3f909d1ead062e339818b0b1e4cdc9dd875f00d2678c3d896e727ce063c31296c30b7e15d42cf84110f72196430e8a30831f19cc26893390b1e696430398410d3d062e3d899e30ce65b9c99c96e92f1219249e44185af121a8a0c1c83f189d05be18383fd0afe686c152857f343105ae87b8bad03a643fa085d8cf0e6a042a0b3c16726c60e9422f872d06a9059e394872502360d520b2c88718410406080901f233d056620184011901054e1fe8d30829b3604a598bfa828f5be42194143910a34e209bc7a30131048e4428c0a823b04dc6528123196e6b7c08e8cba826f04dc65c41418f3e19dca794137823a32ec09b8c91028232b432a94ef0d02325c8ea95471969050608e9615197504de0919b13196d048e4458cb8823b221465c411b87620ebc00e41178ac61a6a045c08b209d044e07182fc821b1da415882af0815042642087fe820b0414428884d20e50416837884f21090266156809916620bca07fcdb500da36fa07dc4550b9503de50c91dc81d764547cd908903a21d7206ec1793261034650c8e8c8083010482940c982de5132063c12f00cd031680a902b039a4112061d92d08c612b434f40aba4a60862054c3ff1c81029ea9785c70b8a1bc437f40a5910a0a8a04dcbbd319a2ea2046c9a9123a496c42784dc811740cc0e681c5203a61e481e40898cae51bc1058b56810f425c5ae40818d5a203c182857911da045a031cb5f16c22d4c183820a80bf166c044405d8f12117202dc65106d101660e2911a80af1d2c5b340538b7610fa028c16d21d5013e0368bb0809b013420183fd188901365b083ff16d9012e50c9564808b1184a0287892e0a01aa021c833309500d630f8382805f17dcbc34015811a4702009c049332d00463c4881708c25c14a7098a1284e12d439c400781520b24716966a800b021401f80310d661ac407b81cd111e22e456a4003800a00240018013096a00d40038015002237fc77b8f6903620cf417b8ecb274603bc04385bd1c6a3df40e3816f0299004600a802f1c063bec0b980431c7203bc02682931e56004402940438086038c35986af010a028c45788f311fe0114795804f00963d32022c6b30d5a016a021c2b3057a015c795402f896a06c419e82f72746035c07785bd008610a40178ed71be238a4773808502de39fa017c33d274616f42dc85c1005e017413f8279008a072410788dd28c621fc717804f1c65011621480511ea500be19e8429274616e42e081010362))))) (q (q (q (ReplayFast.packedGroup 6 0x222c5bd8b8f17522dc45da8307017e12fc2bf885d0dd500f6ad98002806f000c07e885711161ec4a7794f1082a4d6caed87ad084e19dc04e95b31b2a207c6548ba119f22c7c6b8952f0fa20a9c35481eb037e12b4c0780ef0aea13dc04c40078fa20772001c8870005001614d84bf2d9267542128a110d31000e44587b1006e2164a1b8d1500060f7c43183e307ca6a0c15181650b3e0854058959d0096034400286a30d4a134403480c30966648c0118027318608fc18785471b823ea465e821f0202113ca6181d123850016445803700060f7cd4194371a2a0f8c15183e502ca567405887b10b3e218c33a86730a9a042c3dd80050d52498c8e8919b039a53e48884005911600dc001886307be6a0c3d8859f286e34541f182a30ce6042c6d283e502ca567406880b100964d645e28cc71b8266ecc4d4003911600dc3d880050cf219d4339859f000e1aa400182a301620fd4085804b007a5674068865721f6396c3dd403d9116000c15183f500121ec4058804b006e001400386a90cea03dc3ca94371a2a1dc40b2829b007a03442b4856d0236337201ec4bb27be3fc2001c88b0f62001c3548037000a19d407b87950ce6369433c859f0cb650dc68a8b4b169e0c14001804b00ba05940c8805b06ae0ff44e98833027624f449d890b12d651ac1b38395007a3704aab80d10e22688445880c11d160324758403d853600f47784191911600dca1b8d150f62001433a80f7000e1aa4001804b00ba059414d86731b4a196c4ce80d12a0e37045dc8ef080bb0c7c05d805d198e043e2069a0880bb6c141fb8357188e0ecc93687df15e9000e4458037000a19cc6d287b10cf2167ca1b8d150006017466383fd0c8a5674068405d8006222c01b94371a2a0c1400286731b4a017449d9935021d017600183f711161ec400386a9006e00143398da50cea03dc33c859f286e345402e810fa856371a02ec0090af20c1440785490f2a196c370882f326a11c4c47894712d2612428e923f038e0f1a001c88b006e50dc68a83050f62001c3548549000a19d407b87950ce6369433c859f0cb6059414d805d0006016cc9a8471127625a428e83c703be5b22001c579060a203cd2689d3106616942d1842500061f8202ec88b02ca00dc00286731b4a15e4a1b8d15060a203c3d8867501ee19e42cf865b0d1a016c4e988330276573c49d405b9116371c00386a9006e001433c8673198e60ec2068271220a0bb2003c88b006e00143398da50f6219d407b86790b3e196ca1b8d150c221a74003957102ca0a6c02e87bd0f6e043c1519205060a016c4f6804b1b821a343c499ad0afa0284aa682c5120e4d2c4e9983a821f222c00280370c2219cc6d287b10cf2167c32d94371a2a02c41fa804b116e00242bc940b26b2331a02ec88b000a1a743d880370cf2167c339867500ba0a8c05883f50216466c92091b318920714c3b91f880bb222c002869d006e001c30886731b4a1ec433a80f70cf2167c32d94371a2a203c182805b009645d48cd85790d1a371c087878900ba6974cd6817701aa397c0d98c492481043e445880f0c2200dc3398da50f6219e42cf865b286e34546e095f90d5a502cb438cc680b7222c01b94371a2a0c14002869d000e55c40b2829b0ee2555c98e8dc1030208d4778805b078d001e44580050d3a1ec401b867501ee1e543398da50cf2167ca1b8d1510b21dc4068854d000e012c3d380b10b1218a4151810f02ca0fdc219842f22725ff4c5b881706d9043e18284bb0cb60a6c087998f2ea623ac49e896d2d92077c28d410f8c22196c3ed87d51e16043c28d896912ce262c49c99c10bbe076c1e3410f838e073477197af1d59001e4458037000a19d42a687b101a203dc3ca94371a2a195c7f892e91fe6281c1fb9a2102c900164458037286e34543d886a30d4a01a42598027000a00d4b7396e926722e0430f862717be03440c087df1fe204d415189ff0e1e0c149a5956702c90016445803700d2009c35287b10d4612cca1b8d150ee23694003810f0162676cbe88e85134a0a8c2cf98f30302396c07b87df09720c143358e450f2a3e541fb81b102ca03ac8a78f191d760014726410f800e03446d2806900461a9435194371a2a012cc499a810cae3fc40bb9b05140a677c99b859f0fde3ffc21984190f1a0fd46e399f30545001e6d28069004e008c35286a309661844a1b8d1510b2650cb809521314e131cb47856d0b3e0354c7987ef282203dc02588b722ea6a043358e45036243d41fa83f7036603ac1518305064a1a347668dc70a26386c382800718d500de44587b11b6e00dc02580b1054607bc2a481f303ea034405d855d02ca03dc3ca84bf03221a8ca7a86110c56369428c806b1b8e4f8468a829b021e370439394e08323222c6db87b103de07d4068855d01ee12fc3ca8037009602ec0b281f301620a8c0c8869b29fe3704087829b03e1064644581ef0d3a196c6db87b103ea03442ae80f7097e00dc02580bb02ca07cc05882a30cfe36942bf81fd03f606040c886411a2a47d44d341fd8f6207bc0fa80d1006e012c27c85c5036a62aa0fdc88b1b6e1ec40f781f501a2157407b84bf0f2a00dc02580bb02ca07cc05882a3037a06e41f6812f1a2a048414d810f1b8107d60f981ef0a92222c3d8803700961e9c6db87710caa12f44328a0713fe) (q (ReplayFast.packedGroup 6 0x1eaca1c94ed0d3a578c0c586770e7a016c8cd8101002a42b43298ced039707246b74015ac7a0354c3b90cb0caa08cc1e8801483171fc41f683a882df05bc8f68cd4830b503c29f843282df06145ba818b069e334c412816f2c2a333421387031991062e669888b35be33420c2c68523b205be0018cd0806f00d420680368187030c01a411f82de10bc35486a32a2a045c08f843281b310cc14c87872e6219a4a568067003a2a8c06c90fc82df05bc0dd81c1085e07e4d3186a522ae019cb98843282df01d4315812f0d4654540dd8da103f268220afd1d119b2470a00dc1e5003505269a794c930ee5f8a06dd85b01b634e20a0c1b102f2041a09fc5730ae2117c08d856b006a04fc34e842f0052047c0bc923b005a04a46888b412e62101c3d182f11f122a9a09fc0010d45047e2c381bb2a5e17142408439143e182a081cb73110a2dc207ec4b702fa007207ac42f08620fd41d940e58d26329a043cb9b010e2db206ec8591a1e2e2c05e40d9ac7a3bb2051c28d3001021604280d9115a028a01ec1030546029406e8c510546039407e8197184a029406e80f51852184c08f8c2b0ca600f4aa38c2c823f0a8c052961501b9040e07282a301fa065c0018c2e81fb03f40018c4081fb0a8c05280dd0f3e4cb407a8c3b16c203f4330866b1856532c61b40fd8546029406e8c2301ea30ec5b0813b01ca56d44c493d52c2a30acccc9513186e4e7c61a40f585460294a7880dc81cb0a8c05280dd29e20a8c61c80a501ba315c072811f1006309c61c882702de58540d540e58546029406e841701fa1a149fb8c5e81bb3114619819718c5026e001924e80a3016caee4029b5be0004a8a86a30cb619cc5c186a90a9200a45d58b9b170e01bc2bd877d07be4eb421980a10a7e013e0de80dd038100a6d6f80010d4619cc33d95150d52152432d818b1cfa221425f8b99170a4c9403780e511360f7c3558a17085e681c1fd8a611769000630f859f000219cc0a440018b3e6a7430f8b830c4e167c04d804f000618942e786a50cf617942f585ef0bda3d6c028801d01ae040c0008f1724c6497c8c78493005233742188433246e06141428e49227600c490e40298bd6497c24985ef231e3c5c7ad85ed0bca189430f85cf00522b7489d803113b620c40af88d3063e507cbfe827904fe487c90c836f068500a62f685e50052008409f40018b9e187c312859f1706189c04d804f0d4a17942f785ed000619ec2f58051003a035c081821311ba233400081410052008407a97431d7204fe00c813e8283187c313859f0136013c35285ed0bca05041fa959f33da2b743ab940e8283187c2cf86270136013c352813f82825ff2000c21311ba23344718f5b19ba10cc43a83df07ee04fcc7a81cb22525d0c8b0915522ba0004249918883973d6c8e89127235647342498031231104fe43a8029004e03d4c96824b027e130c7868fc523a106160da84ff01e62074175928282073e148d092292fce058489491f122a2040c0d88add086501467ad86a500ee09d4397828f052a20742358cdd030a084c7c6887500a2238c96698192589061678b921b09fe58f4c3b81b880a3084c7c69252809f167c00185630d3a15ac2b987bf0f82019c1e58b8308de0a4c66e8433009e0fdc80192cf24d64b7c9518a3b00a20af4843409b8b3e18443e59a690ac61a740338b8304ea06144428b8f1752291c5cc809b170a2034967926b19964c54a0680e7093a45120c2c54917562e6c5c3877d030a0f7c219853f2e622db41f38b5c809f026c73e8885009d052601a93bb09a2030c3529a7f103a05242b9862708dd062e0018b8f171a2214d6f8b9082831e8c2f5869d26321f24b4c87ca817f02fc0018bd917b622145ee879f36222f3432a814117a5033606693eb090619ec13640bf817e2f744428bda817f02fcb0a8bd2817f02fc5ec879f265a2d546288bcf2b662f2c0c3934d134621b4d6f8bd1082a4ecc6ac8bd6817f1dc40c58d2d17a62f3c3d6841529e24ecc5e880bf17ad071610a8133008e172a0dfc7a3217d069e6558cfa80db01b463a4199a4b604720c8ca032f9a1ffa0c1d7e32fa21d64c024165a41227fa0a7c2350ef6204c49e893b12162474a6382c309ba0cb40b4800e826f53e47ff411f854606645b1410baf7a0e3439b4101907233fa07bc003001500163cd800480e319bc038401f89a61da43f580350c4e019c13494cd1e4a053c131801e81a304dcc0740c993ba41c496d40c3add219cc0658182818319b43338f1a813b46ecb3e4099882253e41cb405d8f9612ac37e828f0dee44aa02dcb79032e2e5a021d691091615c43e5403d905e047a01bc673277667f403440078cee108a001c0370b9e000c07e8857111653bc20a935b2bb61eb4213865b0cee4ecc3f1803d00b601746ad8d01196236bc23883fd027602643a784b9097634e454d8c0b07ca274c021893b0646001c0d540999116000ca778677082a4ecc02e8daf2bb632c401e8d01084e356c02d865b006e1dc44f887b3053624a46058b0d2921017602d803d000610549d994ef0cb6109caed80371116026402e8ce1034e326a04cccbf034e1b5a02ec4bf00b600f4001935b103e53bc32d95db006e1dc444581cb0f6604ec4d182a51915016e01e800326b6207c20a93b329de19dc32d84270f5a576c01b80fd0ee2) (ReplayFast.packedGroup 6 0x5141d2820c8093064c1fb8f7f00a501160228d4f1432166c0289329299e012468940518cf2677ccf19943191101269948ccf18fa0c141f18db5081e002c994859b00920604ca88da3104a263c32d9a730d4605dc1034049a65212245298d49083a35a2022c0452b66167a022c59b001601442cf403b90560c143a24013846a0202008c03b00224ccc12080b3126d004601d801300224ccca70829308c216842e2862b209601ac1e6403ba9c200ec02284b7032d0116999803b048253841498461102e02cc2e1817b0172048201dd4e10026004401d86292a8900ee99994e10526118439c803b054e05ec0f9403ba666538414983cd025e01aa009d3330486538414984610f12004c49b85c50b1a12dc02494050a0e03c40694013a666090c40b812b026201240224011a666538414984610f12205c01d818f061a090c51a80110e72412c76185c9096a58cc0868409068e004c04783da831f00ec42d858729c24ccc40b950503b2412c86995cc8077161c40b8789266653842309505052612dc01d8623209604cc00e883b016e141c3b384c9098a0ae40c841718cf205c20c5d54d00561fac7e798dc82e3064c104415f904220ac077413f910a338208fc7cd00de35ca081c5710d51040635291570ddd03d608080f480bf35cc6cb805f1b3504061f382a281eb2fa415140ed86fa04b2063ce5522fd02be2b19ab0815b05b40b89268812f1954160408780c6057a03fcbe107c62f02039cba7266e0f640f540639532139426f903080a7650cc9c403985420fdc3c5953f05ba090412380b5015e063a01ac57933cd00a63b49a44802f0fdc06c812f023d00060009a2d353a005400b93e1010d005e0009ad9002e00540148b5b053600543558b5b00022f9c03181a531fe07c43cd8799333900a684f8017002a2d6c1da801507ca0a6c35581030052195473e94cb006a07c403981cb21da2ef400a80010f9669fc2b989a502921a7479f96bf07f66b1c0314029802a040c183880b05360f940008c3f007269445028bbd07f6023403187cb0a7e565a00bc01524c1000600a801702021c245ad808700a6018c77886ab0e5e01fc00080290b0e1aa42af80c7035101fe00b80870e1204045ad805300c63bc43558783295a07c43969a0700e602b41fd843101da1a8c354855f0d361efc22f885900fe025a076c70902022d6c00b808700a6018c77886ab340e1e0ca5681f1015a0fec218872f2ffa0eb432f40adad924df449e9961176d01ce07788851745014e5f38cdd0a7e014a00bc18b002e014c00b875b00e5005e2b88573002e117c2024017802e567c0568a2f0d4502b61f6959f0f7e15ac080885b0f8215cc51d818b086604fc91d8117034206da029c0530d51018e0528b6c80a746ec081940f353a1f2c86090a30eda1e0c38486ab0d5a014c6c9807700ea2d6c93086a50cb6018c43186551cfa0004a6580f50c5a07c41fd97e30b120604043829b1de20c1c3ec8b6d0a0608540999aae810f25f45be40638f96364ca0787830d56202c860805300ee1cdc8dd8b5b0e121d6c081882d0582018c0438ed5287e03cc30e825507f61c2466e83f5015a00041c997f52c720714180844506ca0c44caf408781da021a031c04d00c5021e66e83f5000255ecbfa40538d5243043e581fd283a1f2c35490c103fa10cc6c986a519ba503c3c186ab0f0a49843e5870907be51bc32d880b218207f43ab91bb0002021c315801d0e56067c420809d0292014c73e80c90f9a1d54107c88501dd021e0438885173107f608d97fc81b368241fb80d883f753c42cf41f58536072a0f9c695024107c600a8b91110a2e3a0f7d16922fa071c84d41eb9776368c3358d6883cb19ec28f859083c31c6c38b800a808f04cc31581c12b1202bc099858b0b1a1d8c023418b8316564a0efc3e717d10776019903e83b7076c8f390d503c249aa0edcfd52151072e1ff936d0c9d03362b180cc817302e400e4197902e118436e80b30b85059e9079197039a437a077c167002a36949f08cf914326a741a780ef0f361e5c6ab8d9d0ac6532cd038f3b1b2a3664654865523c503be0cb80151b4a2864d4e834f27c233e40b3829b03b61e0c0778d991b2a0694a6582a31aae2f9c0e541db832e00546d28a19353a0d3c0b393e119f2503ca5685710ae6355c24381cbb44232a449e9284832f00546d28a190d5a1abc6cc9a071b3903be9f08cf902ce0a6c3bf80ef0f061e146cc834f1e1228320b3c0151b4a300c50c810187ee10cc07bc787295a0a843d19ad9315654fc2d98fed02ce6792077d3e119f20f8c1f280ef0545005620a801481df03dc077853f19b903be601878707e6488c3e482450492439c3544097a1b62324068940e80ff0a3486d809710f603d202dc3e50c690056af1818b29da19dc32d93292bb64ecc3d5873d0006005402d800b16de0404028807f0dae337c67b952919d901fe0cb81ca80b701fcaed932927661cf486d805b01de035401182ad2fde507203fd3292bb61eb49d9873d00f201fc8da82d2802b10c400a95e32bb654bc3f787ad26521cf442b81792b1203d4d3d828d119246041764015802a4304a76869d00b71eb49d987c9250e1f2c14788c8802b1cf499495db0f5a215c00a862b00b610c407a8077051a23248c0405b886264f41694015abb64ca40018b6f0016))) (q (ReplayFast.packedGroup 6 0x7ae265800683cf280400341e18d6a001a0eccf3b000d072e5d7800683933c8400341c58a7e001a0dbd217000d06b68958006834b4a0c00341a3a49a001a0d0c75b000d067e3e38006833b11bc0034197a146001a0c8d0e3000d063e860800683171ec43ef41899e7e001a0c2c55f000d05c6546800682d769fc00341499682001a0a3c59d000d0516d888006827b532c0034139aa2a001a098dac1000d04aeb9880068243503c003411bb4c6001a08cda07000d019e0338006821b5e740034103a95a001a07fd39f000d03f6a47800681f71c9400340f18e5e001a069c72d000d0306395800681771ca400340b58f82001a04dc7bf000d02363d1800680f31e8400340738f3a001a028c785000d012e3c180068093158c00340458ae6001a01cc571000d00463e4800680171f2c00340099006203c1514007802a0144af7959f000e034c025865524aa002402280512bde002c1f684330176004401c807900e601240e1862f0182051c906808d0c3e5a1405a809b25264a440f087190d3a4a2c07490612ce604e48a198cf23290236354928d0ad22134c5b929280a3001c069804b0caa4954004804501760234008803900a2012414d80f12bda030418295df2f5a002a078c0070012011402481c3263e6a8c5b781c90135034e00480450092070c1ef80d32bde0f941f1808d008e57b2069d59f2bda0f9c9ed808c81970fd40c240c1943235f201ac3ff006902e631481028037079c00d40b58fce012201cca19007102ce43380c0813728646d1408d9432307a040c29501f901e650c8b4680e728645a1406f80de3c5202bc16d0279012e02880091432363402481c3000e18bc02b8ba71b46012c43287cd13fe35249fe801101763abc0c081872636344c6be83ed028e4a3a02bc051143200246c69aa318fa203c43289ff27fa187c02480070d4619ec6b4934d0302061caac8d1280a328643be87770071011e099834b035a085405d80470e1e43c405a90008097002450c87a71b19012603980510b26012c0248c0900a1012e03c95ef00f20024025805100e61a0c005880300f228646d188252a2e001c2bf8079168e2d0c6a48655097a015c63e931f07ea4c6c6628181060e1734c9783fb085d015e32a877d0afe0c141f18865140a16044f386b31e2668c402b407380f201ccade4079a6520142039c07300a2286499495b7183d014650c805080e701cc03c81fb173d01e650c9329001236346048da280e7012450c80512652104c6a78d1307ca0a6c003865d0afe173c3bf84bf0a16002c3d388252c8600e46a486ad00e61e646e28079198a0c1c8e988ed0302246498d8a2718f901e635e83e5263e635cc59968718fa33ac2c580fb0e120c143da40738d5a5b6c1838305198a67dc63e4051802a2eea024c009172e4ca4022c19d1b1900e60048d8d1a9200446df4007800e00543e14007a86e00e4ced800706ae58548b19257008a28646898007060e04ec005880306ae012463e8d3107c639e449289391236274cac5832b183e060408a83f70375012600383070072162400588272b1204cc1fa8629038210cc1c9811b06ce02d44928189183d01160058081110a368a01cc00706ae00240d580392c2a068a01cc0092b66012a01ac92528d624e4509864f0e924e3a003c007006a00e4cf18b6f107e4ce433997d10c3e4eec9f480690186032c1db87690ebe5334253826f045a205c4eb4039b3c62dbc1dd80090095001e0038035995e576c7344007801200d45b780070096286498f8007081a67d4689934f1ad231f41f1804900a201cc01c800733ea4d3c6b48c7d0092103468983e300a201cc0088d490efa37146d18c1f05360112039cda31b8a11c468983e3001636fc39883b9177226fc97389b32c62351a028cdc517764d3c2469317273a5a4424584a9102e5f8c4d2807900fa17146df81492f3206c45dc816a8093103498c96870166635c67583870956633c2424045a69e35a43578799008a0604bf184b90ed21d7c99582ef137e46f2022c7990d5e0f8c182800b078e5d4c49d84bb24aa004405d8dbf011a307a01ac009006a676c6504035b3b60122004c015143200242cd959f006900260048db5008a01443f38c7d011e344c039956b2c1a307c0c083e70c4101ce02280091b6a31f40478d1307da166c07f865300a21f9c6d18579038620345b788330606571cad38c1f0f1610aa004d4370012166c01ac3f508660e9404d400980a2368c6898c7d00e600d46a480b91b8a00242ca859b314e62cc92740b9860a64d449d96c92b3a307a039c0091a2631f418280511b4601140e183fb22c60e44138826b1b8a01a41f4865b017235a2004cd1318fa0c140288da3008a070c03993371ad200241fd916301723714a1596870166307c3848ef11b7d02e6406868d0c26002a059d42b31664c641388aed0f52062a004d33700a20c141f18da30af2203401a8d49098e5484ab48181078624ecc9a8dc50166279c3c980091b7e06cc3c4850703ee115c30e8064816720940054035860a0f8c0288da3008a070c4068645006a2acc5b7882f03023714cb5853280a301445f3805129e20204af694f1008a023c0ce95091a25023e0c3811907c60c143a18741078e4edcc774081a9e2286401b8db480a353c450c859b27c2533a024c40f02e219e40c982070092) (q (ReplayFast.packedGroup 6 0x33ea11cc01518d108de00a8ce2846b00546b5422d802a36da10fc0151b8d081e00a869a840b005464641f1802a340a0f5c01518dd078600a8d9683ab00546d841d1802a35720e0c01518a906ee00a8c78835f005462241a3802a2f220cfc0151841066600a8bf683270054606418f802a30120c5c015183505be00a8d0882d300546cd4159802a35820aac0151b59054600a8c74829f00546dd4143802a318a098c01519e1046e00a8d50821f00546b94101802a3622075d90710a9021e09d80ee80ff01fc1f383e5187500fe001803e80d7009489080bd037100fe02d806b22ea01e402480ff031e18b40d2815d02f605dccda804900f2337462380770aae03fc002800b08660004058927103e206cca0980870192153c26d9057039a089414291871dc2416401f40b1800a0274064854f1eba136c047d47f050a494a035c43100b7000c0be818f0c59016682f903b00b240c2023d67d0345004e49389d2800b004c000932927c205bc0018005060a011a002d3e102de0014626808f07ea33748f5933d085e07140fc86a4808f00149f0831f00d62fc40b783e31a96200c0348d3b0262347402399a305b204046048c95069e209c2bf805b1a8a04646a086ad13a901ae9f0816f00d200141fb9a09081e06bc8f5404787c600145f889870536082c4b783fb140e281421899ab123a0e4c6a284dd02323502009d3e1002a05bc0e18005002631341fa8d4b011e01ac64a91eb104e6a8c058804702664cf488f8bf1038206041f2967d22ae0dac12a81ca811f00145f38c4c802705bc002831f101e0c1400180eb1a96040416c808f1a76006401b813d0cb60d3c68e88250c261a346a281191a82004c5f8819f004d0406182880f07c631ec002831f000e009c5f88d4b07260eb41d5845f00ce061400586110c3e1c241a78a0f104a350442a811903c227e46a299611a39009e0138c4681d7000c407816f07c600140358d4b23d604040758bf08203001464a8399060a6b1cb648d411276205c48e946b06563b2408a9581223d00169f0810100022214443800506ae05bc20699f7021e31ec5df8bef075a0eac151829b342a087c182814f009634fa080c069028600141c58d1b000a108408088871e6207aa080c005084205bc442810f1a862fbccfb882900120a8c182805a800b2214443800517de03ae1fb80f7188d00160b7888519260ffc07582a307c6040468d877f26fa00141a7803702850406442888701d605bc1518c93009208441ff8103001647fc0258709296634fa075c0eb110a324a075c00302de22141ff830707ea33742178393038a1aa40d0800b010208748ff83e5314624ec212946b141603ac16c81c92a1600dc0a840ebb5464cf4352834f03f2580400040e582021a8a061c12f000253d4351815514723ffc0b484e501c901de008800b00965b42028c0510a0901ae0b781591c3d01a633c801880a740bc0e69018805309fc0424027875a036200fc1c1086604cc91d401b80ee02340d640198032030c26893bb00d21a943519acf0c4e2074001801f047a019a00cc069004604f402980190a86035200cc02700a6046c0348019003600a4130806b0eb2000c10f406b80020c6c7ff811b027a2694323993101d61a94351806700d6464c25980e503160752014c2a9045a00a4c5d401b804e014c08d851300522694d394019804e1344034802300a6000400d811b10b253bc206861d108200642c49a72823704f4034802300ea0354000993301d60c6c7ff807d09a21a8c315817d0006046c23180e50b520b640e8843280a701a4154802710b2676c0c9995b040e08143f487fd0fde0b9c1168053033213fc3514199b1860d1c0cc4053832606e40dd82cf00a5009e01399db0d4a1a8c0bb9892804f01a401398f30d4504f6001813c846700842cb40c18b3603e205dc0c101760072118d189019107460d981d083ab16a416c81d189ca05a6c898f9503a20754806401b803605a2117c81d0ffd08a691090432192482c15e808482c3494cadf401b82c2006a0e9c1d324f5089ea9785c5248a10e4ac3401b803642940ea918482d305a475341e9a11a27d489b41d78bae03ba0d7c433002e04acc004017800e005a0b6c16d16ee2ab48c5416da24a42242879122815b02b443e923882d32a5486b416386360002076c001025a06bc18d40ad82da058c05681691e3a4644076913c838f02d473b41618036075c0f4909881d3059c0e981cf213502ae7d69150807f00fc80b90770aa202aa01fd07b02c241dc0748001007e071c0ea81cd207213840318f6123924a24b12838120f24094064905d093e09eca3c40ab89b60b9c82e827920f6058483b80e9015505860b681610192589403142259fc208940e6910909ca4442112c06323a106660c9867932862a9c102400180060002084c199017d02e62cc8108800f02e400340af815e001a066c0cd000d005e00b800681b3036400340018002001a111da9d000d0886c7f8006843f197c00340f781ee001a10ed455000d032e0658006837f06fc00341838306001a06ec0dd000d03460688006813b027400340438086001a02ec05d000d007e00f8006842f6a640034117822e001a108dacd000d0836cd78006841369a400341fd8cd2001a0a5c14b000d07ee189800683ef402c00341f39f4a001a0f8d27d000d) (ReplayFast.packedGroup 6 0x335a044c159110a357a042d2b1229a0c9493a407980c248f4029401180060d4c35286a9000a311c218807502ba189c0bb817b00aa62c429b8025002202f4239806380c601e202ac55709be3f24018806100a6461c13f927e80a74ac41e292748083000c1328005002a138c00e83530d4a1aa46238431007e0644020805500ea0574315817702f60864c9680311c46238c012806112ea02f42ac850f00a50156001803f002a099400e804103220d4c35286a9032e00142198431005600cc7e486c90062388c10c806111c625d42ac850f25660f1493b40418006064400284e306a61a943548197086610c4020802b00661b24018821900c209fc14288e321ba4a044ba8edc8067000c0da85bd01e60674b67403180061b2410c88e312ea0214018803300aa451c76e908e810b1b2410c88df1186238c7e484e3086610c4a3c8a870a96014c0d986db000201a40608085225a42548494085afa65ecc8b940538372014c03cc1f90001010600183530d5212dc3528c47086201ec03a815d0c5605dc0bd82192d9e64b447181a5004a02f437b81b9204648f40fc8a8700a6000200ec0150d5209940028c47086600fc5b2804100f2183488e912f09c6137c62e80850112007403a862b017a0094c964089a45e484200ec003007e10c400a81970d521a940158fe304ca2d94020843300f2183488e912f000a137c04284e318ba06cc1a98191003a166c8578493242648c200ec003003a5b3a042c003226a06440f44079800600140bd81b501e6153c0ce85bd2d9d01060018b65002a1a94354819704ca00142198431007e0c7c0ae802b0d9206d40d8854f0452041c2de839b01b500ae0ff85ef2f16081a00ac0030446000c21983df000a311c00a80f10f02203c43289ff26964c84503948d005600dcd52800107da10c401f8709081a042402082c113a605bcadd8cda808310c44ff9321140a51ac623803f008209140cf8153031d00ae0019aa500020014623801501e21e0421983ed07be10c41fd803f0e12203c4328a0713fe5234990934b081a04240158041048a09840c3958a808356ec8fe402b8e120b044e9816f110a341a00ec04b0241006e00180730d5212dc00d40158006005435484b70d4a311c2198431063e0234090840d354a06940d680770eae0004541802b003a010401b861f0bd617b440e870713820b9c17d8ab88083000c06b8f050d4a1aa40cb8433007e081c8cd97e30362206c89891a502c202aa015c003063e311c04680771e0a1a943548431081a6a9454180010342065c002803f00ea0574315862702f65b3c1039131234a02ac0589271033603748098160802b000c01f804500ce005434e8177354a000409b873a802b000c033815d002a3c5c7c28fa101ce023a00ac0030d46019c0ae80b5013610cc1f683df188e10c401f831f1b7201e40b9812f024a06c463d8089038601a45d982010082027c26180151e0a021404880432ff61be4b0580fb181e08ba00ac0032da2434c12586cf01f600ac00a409f800602d401c99bb232603ec36683a304821ffa042c0031386435482780852451024683294210be24a7c964907f0122480a044c0030002071c55c40798006311c05a809b1b721a8c033843307da10c40bf81b903fe107c01b8c7b27e900fe01f8265000900fe001803f027a012403c8709021a040c02580892a120c7c07a9509015e01fc407809e815f203c04b8ef100de027ed4787cc80bf0c1440794b300de201402f8825033d025e4078097100a19541608242812f47cc0f840898006040c025804900f2043401f813d0e120c7c35497fd086210cc1fd83df07da022405f811d058252cc32a8c848113203c4198303008e01fc402805f02dd01fe6d58154808f0c0c419880f008e52cc02f806f8246064a02fc57f0caa4d4a023c80f008e2f8c4028242808f0c0c1608a0f0caa0e64680403f800600fc07f8004807f000c3be880f007e012403c8709063e1aa40868103032e1844bfe8757009610c421983fb07be0fb4023888500fe21940378a07104e017a03fc003027a195405781e080df1df44078865032a281c1cc805fa91a0422023c003101e04f40248079063e03bc30f867b01f220747e0853d140e179ca46830114e202240a6403f800601e43848211007e0514081804b00060124d5480ef000a04f4023888503c2025c0c74047910a05a201fc31f008e000c02481030342000c20d804b02e204f401f81f3041e017a01fc003015e00fa023c0030422012403c81450206065c0a580030096001409e8709063e0004023807f00be02cc62d806f035651bc6c840478006012c09e804900f219ec06681e5103a011c4cf853d02160c5c0939937013d042e00184ab107e012c3ab8acd02150846001821084b7096c0d540f581ea221412642658006088a131c185000e121a130c1f12d92064a0d3c1a7021d097e03681ea84bb45e4000422797ea0f9467042258c3e089a05ccce502761a9a031c063039a089426f8a9c802b005405c411f802a047a02fc01500bd005e00a801680db005403641a7802a069a08bc015022d013600a804c84b700546594259802a261a12bc01522e1094e00a8bf2849f005415a424d802a51f2124c01507d5091e00a9622848b00549b44243802a2faa120c015108108fe00a8c32847b0054663423b802a)))) (q (q (ReplayFast.packedGroup 6 0xc7409681b704a2438414b8067025e2074017803120ca03e401b803b01c6039c0829027209a075c824403b8dbe0384816903680633b9470a8f0100623dec836917b28f222bc91297c5208100c60018f010082546c48b94dd24a1005e0018413002210a41f68015001a03f402583f70002002c34e814904120c7c10b85012e0e41d400b90e1006206c473982fd122e239410c8fe303ba4364a8d84a3092e48cc399925c8063000c0088429001a002c34e841307da00540a48217002e438418f80fd00960fdcb8390750a02000401c816b041206e4811817f00ce06fc1338031022e623c03286431f92110c235859b0076183471182df28f207342518497239500ee0018fc920464384280800d05fa546c48b88e504323ec411490bb216e3e42018c0030292085c00b850101fa012c000800b007201141048005006e0894035846301f2492404590ef0432615c0894017825a06e49e48f6100f600dc2ff910b2dc609ca00ac003001a03f40258757011a0fb41fb83df0002002c34e8039008a0524104831f22ae59f40da859703ee085c010831d0b8a5c1c40e80150bf2056c30087fe802b000c18f8c5b001a0824002816b15720cbc85090b301f20c942d480370c9a07bc12785770172063401d91de80230034219801d000610cc0058039008a08246d0802d051a052407e821709f661e40de400d802200540be831f00ea05741d6817502f2003400b402980020974c3b8003000a070c8568117044a03e2006c00302721aa405a809b052a1a8c42c8069286e000400e8da11b7210a40dc80d1001a3a8401480c503a640340e7901080530004347802900620af407490c503c6031a018c001017e100c12b40298006059c15e827f0052420c86640178006004400a817d0272001435186a902f205d403a803f002e19fc112800101f200746d08429215a61e412e401d80060fdc07b401780060054008817d0d461aa40bc8117002e68241fb9ab6802f000c00b80ef002a00441d6817d0d461aa408b8d4f101e196c09c8005007e077c3e6806f045a3ca468081f51961005e001801500fa00441d6817d0d461aa408b8d4f101e196c09c8005013615240bc8075072600fc384831f003a443400b87e503ee36840dc83df030222148df825300de07440f08a0f0976265403f80fb03a9007600e8885034d007644280f90efa096c123811f275a0f7c050804e8037000c05b8050802b000c18f8011052a0ecc03386a9096e020400d81d903f90046001803f0e120c7c623801504ca001400880450072026c05a801d00d200dc00c86570062010c0198053023606640238ef1033a0562029c003063e00541328011003a01a401b8019000a195c01880330e1200fc04d80b50086196c01c80450a9210c41fd8c470976014c023819d00aa26540a7821f27ae062a02ac0ef02d24f5c0c7404780f6011c39b4053821e2654080404780f6162409781a88067000c34e80b5013610cc1f68c47086207ec07d8033049d010e001869d0cb61524002843307da10c4098823b046e12ec4ca86d703f600ce886812f20fa05fca978cf50e2100c6001801d0032196c132803700221524002843307da10c41fd8c47007e1c2418f888501de00c467084bb2ab6265450a86d7291a03ec53840318006007444280190cb610cc1ef8c47086200fc384803117ea10347788c9b011202a407d8d628063000c182801d006e099444280ef000a005432b80190cb601a40008c47002202d404d88591b72152421983df08620fec38484bb00e2473c4ca8bfb030230640dc812f03f5007663d801c805747240ab823303710076001843307da0994002801501f200440228c47003a00c40358093000600c41328005002a03e40088117283200aa018c01d04ca001400a80f908623024015862b02fe07fc351402b800600440228265000a005421983ed188e1c240ce865500fe00ac5ff8ef119e500ae1328005002a195421983ed07be10c41fd8c470e12011c02f8c84803b000c21983ed04ca001400a80f9002201141ef8c470e120454097819d0caa08ac03f801d019e302a00ec22b019e22140c940118006099400280150866311c218803f063e065c35486a5003a0044100809d1eba00ac01880d505ce00cc01b919b0b365f8c0d886c90086086488e84e318b9010e7ae88dd11be238c47d88c3122a0104899821b09c659c48144041800648f417e4033840e187c07c40318402008404a81b902f604d4083861f040d00ae001808d00ed0046001803f086200540cb86a90d4a00741328005188e0c7c00896d11c6e0a4c1258077004600ac03a817b017a06e4031854e8057000c00d819c803b05dc015401180060c7c6238011006200741a980150d52099421990c30432237447188cd122a00cc17e91328067000c25b800502f606d40d8803301e6032426d8e3100ae016427282bd252d00c6661927905024ad2008c003003a0d4c00a86a50d52065c1328005086610c401f84df0082004401580431f9200c4029805d036a1b2402a405d9c2a08c2018c43300c2124c01881b513ed010e001803f086200540cb86a90d4a099400e8041002200ac00284df06a610cc1f683df188e1c2402e85eb20ae5c3c02198b101f602ec2c580f3036606d432690b30d92155c10988e3122a01e4a3c854b010a0bfc0448ef1012e) (q (ReplayFast.packedGroup 5 0x542c3bf81648023000c66e81c500161aa425b83b1075e0fd4acf82150d4a004404680cb03fa1d5c00a81c901be00dc4e0833302210056001800d19ba07140058be70d5212dc1d7959f07ea004404681a5076207f43528a830002065c040801b0342087406b82150b364c6c30f801f02660604b3e90f1039618742e58255282658e42228541060200540108235002e05b2010c00319ba0714354861100161c241fa842f07f60e4c4018021104e03ac1b24021800633740e281a107ea002c5f386a901020874384842f07f6567c102811d017e140c105401797ce03bc09d823c802b000c0068cdd038a065c0058be70d52020400d80112b3e04cc10a84b7075e0fd404681a521e2068410e83b103fa007cb3e861d2c720c042e58541088a072ca0982550142187c2cd86a515060004002877d01ae1c24442815f01de00544d8895f002e12ec0b684ed02762174361811c802f000c5f38cdd038a1aa430f81970016020400d80112b3e04cc10a84b7075e0fd4217808d034a43c444280ef034208741d881fd003e59f430e96390602172c2a081cb04aa0004352865b07f6326c113813f006a276200ac3f5085e0fec66e839317ce4c84491955b06ca326a008c00319ba071435286a907ea10bc33f81f926360722007c003041a06cc98e400d801e31ec001800f001a0eb41d580670015003e001800d063e0824005816b0092003c218842f3412004400a8021002e01a40a0825c802f000c00682090016003c2189a0900220054010842f007201140a48023002e06e2011c003008a0124b3e81b5040600a2010c69d02ea3cb40dc8597004254ec5d98156802f00b414681e6802b000c006800b0022003c022804930ee0622008c003001e10c40068149063e1a8c05181e6801f000c006800b008a082418f80110d46003cc0084290256368400b861f01ca4e8c00a40178006003400580110d46003c2148209008a0c7cc00812b1b420124002805b233e00548e38413025253e40614015837a68ccb3e80ec801f000c006800b00221a8c1048433188e003c8ab967d036a005430f862b005668cc0b14015800600341048c47001e59f400591570022006400280f903b6104c000400f8006003400580110d4600640248209000a03f4d5287570096000400a800f103a03e45508fff1cb61cea007c0030002003400580110d460064022804904120c7c30f82490e22431c056809900060bf448b88e5043249bc91c9191109e021c0074015803241941ee80f90c3e0922008c003001a002c01c8209000a0c7c34e8413000200441fb83ed085203f43ab804b002a005cc3c82e7301e06e401280230106) (ReplayFast.packedGroup 4 0x9640d1801903d615fc32e96430caa4eb415f92ce802f000c0068011001e0e4c00a814305460024003845f008a061400586110c3e1c2411c89bd03b206ea007c00d002210cc007801718f608fa007c011001a00540a184bb097e001400781ea802f0044006800308620fec21983ed035e311c0d1829b07be4ed42128a0b127e236449d898b127a00540a182a3002e187c11c88250c221dfccac81bb00e604640a28151000a1ab4506998f03d6104c00c81830002196c0c0813b03da145c2f04017801a00440018c47034610cc1f681af05361dfc21883fb07be00540a180090d521a8c09c80050976005c11f8253276a082c49e865532b207ac0dd8069006e1624039803302d6029c0d897e2802f000c0068011002a098c0a14015801a00442cd8017002a070200bc011001a000c09e81030096097a00ac011001a0a8c2cd93e1007a00440068003002a194c32b81eb000a00dc00c8209028a04e411c865b0e1201cc308857913c606ea00ac003002200342cd801503d600dc00c82390cb6184c4128017049a068ca858a0512fe262c40384d5088a06ec0a38073023220f400285dd02a1005e0088003006e311c013805b00721aa200ac00d0022000c2cd806d002a009c01c80d3001500560018011001a166c0368119037612fc0d7824d0346))) (q (ReplayFast.packedGroup 2 0x1a8c11f8009001608e401b867f03d6000432a9a4d27c206ba005c00300220034159800702720014351823f001e0e4c28580090b9e002cb2181eb00d250dc00081af04a60134009400b80220f7c1268d4f286a081a003c0030022003400780150286002400397fd0c56187c005820901b208e42a4869d000a) (q (ReplayFast.packedGroup 1 0x6aa435486a503d6001438482390c22196ca3987cd104a26841ef89b5342210ca000c017001a00440078001003a068a000c003001a00440038139000a) (ReplayFast.packedGroup 0 0x4400680a5002a004400680030286002415180010382012409e80ff0442)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39447 : (runProg 6 (evenMask 217) (s39447,get4 s39447 0) p39447).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [5] [48, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [6] [48, 60] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [48, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [48, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [48, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [48, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [48, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [48, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [48, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [48, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [48, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [51] [48, 60] 0 1 (by decide))
  have Z5953 := (m.poolC false [5, 6] [48] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5973 := (m.poolC false [5, 17] [48] 0 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5977 := (m.poolC false [5, 18] [48] 0 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5997 := (m.poolC false [5, 33] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6001 := (m.poolC false [5, 34] [48] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6021 := (m.poolC false [5, 51] [48] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6029 := (m.poolC false [6, 9] [48] 0 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6037 := (m.poolC false [6, 12] [48] 0 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6045 := (m.poolC false [6, 17] [48] 0 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6049 := (m.poolC false [6, 18] [48] 0 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6073 := (m.poolC false [6, 34] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6093 := (m.poolC false [6, 51] [48] 0 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6105 := (m.poolC false [9, 12] [48] 0 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6113 := (m.poolC false [9, 17] [48] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6117 := (m.poolC false [9, 18] [48] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [48] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6161 := (m.poolC false [9, 51] [48] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6169 := (m.poolC false [10, 12] [48] 0 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6177 := (m.poolC false [10, 17] [48] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [48] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6205 := (m.poolC false [10, 34] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6209 := (m.poolC false [10, 39] [48] 0 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6225 := (m.poolC false [10, 51] [48] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [48] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [48] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 33] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [48] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 39] [48] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 51] [48] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [48] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 30] [48] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 33] [48] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 34] [48] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 45] [48] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 51] [48] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [48] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [48] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 33] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6421 := (m.poolC false [18, 34] [48] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6465 := (m.poolC false [23, 34] [48] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 51] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6569 := (m.poolC false [30, 33] [48] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6601 := (m.poolC false [33, 34] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6613 := (m.poolC false [33, 45] [48] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [48] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [48] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 43] [48] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6637 := (m.poolC false [34, 45] [48] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [48] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [45, 51] [48] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [48] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h62 h64 h78 h87 h88 h96 h110 h112 h124
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u112 (R u96 (R u78 Z800 78) 96) 112)
  have u23 := (R u87 Z1129 87)
  have u32 := (R u96 Z1606 96)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39447 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2946,(R Z6690 u110 110),(R u1 Z5 1)⟩,⟨Z751,Z3874,Z7368,Z751⟩,⟨Z1569,Z5159,Z1569,Z1569⟩,⟨Z2234,(R Z5982 u88 88),Z2234,Z2234⟩⟩,⟨⟨(R u68 Z174 68),(R Z3261 u128 128),Z6871,(R u68 Z174 68)⟩,⟨(R u4 Z984 4),Z4376,Z7515,(R u4 Z984 4)⟩,⟨Z1805,Z5419,Z1805,Z1805⟩,⟨(R u112 Z2435 112),Z6157,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R u65 Z415 65),Z3503,Z7002,(R u65 Z415 65)⟩,⟨Z1235,(R Z4610 u124 124),Z7805,Z1235⟩,⟨(R Z1972 u110 110),(R Z5563 u124 124),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2661,(R Z6310 u80 80),Z2661,Z2661⟩⟩,⟨⟨Z599,Z3712,(R Z7191 u80 80),Z599⟩,⟨Z1384,Z4993,Z1384,Z1384⟩,⟨(R u57 Z2097 57),(R Z5776 u124 124),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u53 Z2763 53),(R (R Z6477 u88 88) u110 110),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u57 Z3000 57),(R Z6733 u80 80),(R u65 Z28 65)⟩,⟨Z833,Z4064,(R (R Z7423 u80 80) u88 88),Z833⟩,⟨(R u87 Z1596 87),(R Z5191 u124 124),(R u87 Z1596 87),(R u87 Z1596 87)⟩,⟨Z2270,Z6029,Z2270,Z2270⟩⟩,⟨⟨Z228,Z3352,Z6906,Z228⟩,⟨(R u117 (R u87 Z1053 87) 117),Z4492,(R Z7553 u110 110),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u4 Z1837 4),Z5469,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u112 (R (R Z2502 u80 80) u110 110) 112),Z6194,(R u112 (R (R Z2502 u80 80) u110 110) 112),(R u112 (R (R Z2502 u80 80) u110 110) 112)⟩⟩,⟨⟨(R Z465 u14 14),Z3570,Z7042,(R Z465 u14 14)⟩,⟨Z1299,Z4680,Z1299,Z1299⟩,⟨Z2004,Z5664,Z2004,Z2004⟩,⟨Z2690,(R Z6342 u80 80),Z2690,Z2690⟩⟩,⟨⟨Z638,Z3737,(R (R Z7234 u88 88) u110 110),Z638⟩,⟨(R Z1419 u32 32),(R Z5026 u124 124),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2145,(R Z5811 u124 124),Z2145,Z2145⟩,⟨(R u117 Z2835 117),(R Z6520 u110 110),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z3050 u124 124),(R (R Z6781 u80 80) u88 88),(R u4 (R u1 Z90 1) 4)⟩,⟨Z897,Z4106,(R Z7447 u80 80),Z897⟩,⟨(R u65 Z1700 65),Z5336,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2321 u61 61),Z6070,(R Z2321 u61 61),(R Z2321 u61 61)⟩⟩,⟨⟨Z290,Z3412,(R Z6928 u110 110),Z290⟩,⟨Z1093,Z4534,(R Z7660 u88 88),Z1093⟩,⟨(R u53 Z1891 53),Z5502,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2576,(R Z6233 u80 80),Z2576,Z2576⟩⟩,⟨⟨Z517,Z3596,(R Z7083 u88 88),Z517⟩,⟨Z1328,(R Z4712 u124 124),Z1328,Z1328⟩,⟨Z2026,Z5697,Z2026,Z2026⟩,⟨(R u53 Z2724 53),(R Z6385 u110 110),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),Z3787,Z7266,(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨(R Z1469 u61 61),Z5079,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2182,(R Z5861 u124 124),Z2182,Z2182⟩,⟨Z2897,Z6562,Z2897,Z2897⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R u64 (R u62 Z3172 62) 64),(R Z6821 u88 88),(R u4 Z157 4)⟩,⟨(R u87 Z944 87),Z4293,(R Z7472 u80 80),(R u87 Z944 87)⟩,⟨Z1755,(R Z5379 u124 124),Z1755,Z1755⟩,⟨Z2414,Z6117,Z2414,Z2414⟩⟩,⟨⟨(R u4 Z345 4),Z3471,Z6956,(R u4 Z345 4)⟩,⟨(R Z1128 u88 88),(R Z4578 u124 124),Z7730,(R Z1128 u88 88)⟩,⟨Z1937,(R Z5539 u124 124),Z1937,Z1937⟩,⟨Z2613,Z6266,Z2613,Z2613⟩⟩,⟨⟨(R u4 Z551 4),Z3674,(R Z7159 u110 110),(R u4 Z551 4)⟩,⟨Z1358,Z4938,Z1358,Z1358⟩,⟨(R u112 Z2061 112),Z5742,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u117 Z2745 117),Z6430,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z720,Z3830,(R Z7299 u80 80),Z720⟩,⟨Z1505,Z5106,Z1505,Z1505⟩,⟨Z2214,Z5934,Z2214,Z2214⟩,⟨(R (R u57 Z2929 57) u61 61),Z6622,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u57 Z2950 57),Z6701,(R u1 Z13 1)⟩,⟨(R Z755 u80 80),Z3878,(R (R Z7399 u80 80) u88 88),(R Z755 u80 80)⟩,⟨(R u96 Z1582 96),Z5168,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2238,Z5990,Z2238,Z2238⟩⟩,⟨⟨(R u1 Z181 1),(R u64 Z3269 64),Z6884,(R u1 Z181 1)⟩,⟨(R u4 Z990 4),Z4400,Z7520,(R u4 Z990 4)⟩,⟨Z1815,Z5427,Z1815,Z1815⟩,⟨Z2439,Z6170,Z2439,Z2439⟩⟩,⟨⟨(R u65 Z424 65),Z3530,Z7010,(R u65 Z424 65)⟩,⟨(R u57 Z1250 57),Z4626,(R Z7812 u110 110),(R u57 Z1250 57)⟩,⟨(R Z1976 u110 110),Z5576,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2666,(R Z6322 u80 80),Z2666,Z2666⟩⟩,⟨⟨Z618,Z3718,(R Z7195 u80 80),Z618⟩,⟨Z1389,Z5003,Z1389,Z1389⟩,⟨(R u121 Z2115 121),Z5782,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u117 Z2785 117),(R Z6482 u88 88),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z3010 57),(R Z6752 u88 88),(R u65 Z32 65)⟩,⟨(R u65 Z849 65),Z4076,(R (R (R Z7430 u80 80) u88 88) u110 110),(R u65 Z849 65)⟩,⟨(R u96 Z1633 96),Z5318,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u112 Z2279 112),Z6037,(R u112 Z2279 112),(R u112 Z2279 112)⟩⟩,⟨⟨(R Z253 u14 14),Z3359,Z6910,(R Z253 u14 14)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z4504 u124 124),Z7582,(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u68 Z1853 68),(R Z5478 u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R u112 (R (R Z2506 u80 80) u110 110) 112) u128 128),Z6205,(R (R u112 (R (R Z2506 u80 80) u110 110) 112) u128 128),(R (R u112 (R (R Z2506 u80 80) u110 110) 112) u128 128)⟩⟩,⟨⟨(R u78 Z473 78),Z3577,Z7050,(R u78 Z473 78)⟩,⟨Z1310,Z4692,Z1310,Z1310⟩,⟨Z2009,(R Z5669 u124 124),Z2009,Z2009⟩,⟨Z2698,(R Z6354 u88 88),Z2698,Z2698⟩⟩,⟨⟨Z644,Z3749,Z7243,Z644⟩,⟨Z1423,(R Z5033 u124 124),Z1423,Z1423⟩,⟨Z2154,Z5824,Z2154,Z2154⟩,⟨(R u117 (R u87 Z2845 87) 117),Z6526,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3061,(R Z6786 u80 80),(R u68 (R u65 Z116 65) 68)⟩,⟨Z908,(R Z4112 u124 124),(R Z7455 u80 80),Z908⟩,⟨Z1720,Z5358,Z1720,Z1720⟩,⟨(R Z2344 u110 110),Z6082,(R Z2344 u110 110),(R Z2344 u110 110)⟩⟩,⟨⟨(R Z306 u23 23),Z3418,(R Z6935 u80 80),(R Z306 u23 23)⟩,⟨Z1107,(R Z4542 u124 124),(R (R Z7669 u88 88) u110 110),Z1107⟩,⟨(R u117 Z1907 117),Z5521,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2598,Z6242,Z2598,Z2598⟩⟩,⟨⟨Z529,Z3632,(R Z7095 u88 88),Z529⟩,⟨Z1334,Z4720,Z1334,Z1334⟩,⟨Z2030,Z5704,Z2030,Z2030⟩,⟨(R u53 Z2729 53),(R Z6401 u88 88),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z708,Z3794,Z7272,Z708⟩,⟨(R Z1473 u61 61),Z5087,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2186,(R Z5870 u124 124),Z2186,Z2186⟩,⟨(R (R Z2909 u88 88) u128 128),Z6582,(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R u64 Z3216 64),(R Z6827 u88 88),(R u68 Z162 68)⟩,⟨Z952,Z4310,(R Z7480 u80 80),Z952⟩,⟨Z1763,Z5389,Z1763,Z1763⟩,⟨Z2418,Z6126,Z2418,Z2418⟩⟩,⟨⟨(R u4 Z352 4),Z3477,(R Z6971 u88 88),(R u4 Z352 4)⟩,⟨(R u87 Z1174 87),Z4587,(R Z7755 u110 110),(R u87 Z1174 87)⟩,⟨Z1946,Z5545,Z1946,Z1946⟩,⟨Z2622,(R Z6277 u110 110),Z2622,Z2622⟩⟩,⟨⟨(R u4 Z560 4),Z3683,Z7174,(R u4 Z560 4)⟩,⟨Z1365,Z4948,Z1365,Z1365⟩,⟨(R u112 Z2067 112),Z5749,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u117 Z2751 117),(R Z6449 u88 88),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z725,Z3839,(R Z7304 u80 80),Z725⟩,⟨(R u96 Z1527 96),(R Z5112 u124 124),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2219,Z5957,Z2219,Z2219⟩,⟨(R u121 Z2933 121),(R Z6637 u110 110),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u57 Z2954 57),(R Z6716 u80 80),(R u65 Z20 65)⟩,⟨(R (R Z780 u14 14) u48 48),Z3882,(R Z7403 u80 80),(R (R Z780 u14 14) u48 48)⟩,⟨(R u96 Z1586 96),Z5179,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2242,Z6002,Z2242,Z2242⟩⟩,⟨⟨(R u65 Z207 65),Z3321,(R Z6889 u88 88),(R u65 Z207 65)⟩,⟨(R u68 Z1010 68),Z4418,Z7528,(R u68 Z1010 68)⟩,⟨(R u4 Z1822 4),Z5448,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2443,Z6178,Z2443,Z2443⟩⟩,⟨⟨(R u65 Z431 65),Z3546,(R Z7023 u110 110),(R u65 Z431 65)⟩,⟨(R u121 Z1271 121),Z4634,(R Z7837 u110 110),(R u121 Z1271 121)⟩,⟨Z1985,(R Z5581 u124 124),Z1985,Z1985⟩,⟨Z2671,(R Z6330 u80 80),Z2671,Z2671⟩⟩,⟨⟨(R u78 Z628 78),Z3725,(R Z7199 u80 80),(R u78 Z628 78)⟩,⟨Z1393,Z5011,Z1393,Z1393⟩,⟨(R u121 Z2123 121),Z5790,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2806,Z6494,Z2806,Z2806⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u57 Z3014 57),Z6758,(R u4 (R u1 Z37 1) 4)⟩,⟨Z873,Z4086,(R Z7437 u80 80),Z873⟩,⟨(R (R u96 (R (R Z1657 u80 80) u88 88) 96) u128 128),(R Z5324 u124 124),(R (R u96 (R (R Z1657 u80 80) u88 88) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u88 88) 96) u128 128)⟩,⟨Z2296,Z6046,Z2296,Z2296⟩⟩,⟨⟨(R u78 Z263 78),Z3376,Z6915,(R u78 Z263 78)⟩,⟨(R u117 Z1069 117),Z4512,(R Z7635 u88 88),(R u117 Z1069 117)⟩,⟨(R u68 Z1860 68),(R Z5485 u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6213,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z482,Z3585,(R (R Z7070 u80 80) u88 88),Z482⟩,⟨Z1316,(R Z4700 u124 124),Z1316,Z1316⟩,⟨Z2013,Z5676,Z2013,Z2013⟩,⟨(R Z2713 u124 124),Z6362,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u78 Z684 78),Z3775,Z7248,(R u78 Z684 78)⟩,⟨(R u96 Z1432 96),Z5046,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2161,Z5831,Z2161,Z2161⟩,⟨Z2859,Z6538,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),(R u64 Z3071 64),(R Z6790 u80 80),(R u4 Z148 4)⟩,⟨Z915,Z4154,(R Z7461 u80 80),Z915⟩,⟨Z1735,Z5369,Z1735,Z1735⟩,⟨Z2353,Z6094,Z2353,Z2353⟩⟩,⟨⟨(R u87 Z323 87),Z3425,(R Z6939 u80 80),(R u87 Z323 87)⟩,⟨Z1120,Z4554,(R (R Z7683 u88 88) u110 110),Z1120⟩,⟨(R u117 Z1914 117),Z5528,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2602,Z6250,Z2602,Z2602⟩⟩,⟨⟨Z538,Z3641,(R (R Z7114 u88 88) u110 110),Z538⟩,⟨Z1338,(R Z4728 u124 124),Z1338,Z1338⟩,⟨Z2042,Z5716,Z2042,Z2042⟩,⟨(R (R u53 Z2736 53) u61 61),Z6410,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨Z712,Z3800,(R Z7279 u110 110),Z712⟩,⟨Z1485,Z5093,Z1485,Z1485⟩,⟨Z2194,Z5890,Z2194,Z2194⟩,⟨(R u57 Z2917 57),Z6606,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R u64 Z3221 64),(R Z6835 u110 110),(R u68 Z166 68)⟩,⟨(R u87 Z961 87),Z4349,Z7490,(R u87 Z961 87)⟩,⟨Z1782,Z5403,Z1782,Z1782⟩,⟨(R Z2426 u48 48),Z6137,(R Z2426 u48 48),(R Z2426 u48 48)⟩⟩,⟨⟨(R u68 Z373 68),Z3489,(R Z6979 u88 88),(R u68 Z373 68)⟩,⟨(R (R u87 Z1178 87) u88 88),Z4598,Z7774,(R (R u87 Z1178 87) u88 88)⟩,⟨Z1951,Z5550,Z1951,Z1951⟩,⟨Z2639,(R Z6294 u80 80),Z2639,Z2639⟩⟩,⟨⟨(R u4 Z566 4),Z3690,Z7180,(R u4 Z566 4)⟩,⟨Z1370,(R Z4963 u124 124),Z1370,Z1370⟩,⟨(R u112 Z2073 112),(R Z5758 u124 124),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u62 (R u53 Z2755 53) 62),(R Z6458 u88 88),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨Z743,Z3858,(R (R Z7339 u88 88) u110 110),Z743⟩,⟨(R u78 Z1534 78),Z5137,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2223,Z5965,Z2223,Z2223⟩,⟨(R u121 Z2938 121),Z6646,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u121 Z2981 121),Z6724,(R u65 Z24 65)⟩,⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z3886,(R (R Z7407 u80 80) u110 110),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R u87 Z1590 87),(R Z5184 u124 124),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R Z2265 u48 48),Z6017,(R Z2265 u48 48),(R Z2265 u48 48)⟩⟩,⟨⟨(R u65 Z214 65),Z3331,(R Z6902 u80 80),(R u65 Z214 65)⟩,⟨Z1023,Z4478,(R Z7542 u110 110),Z1023⟩,⟨(R u4 Z1831 4),Z5460,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2447,(R Z6186 u88 88),Z2447,Z2447⟩⟩,⟨⟨Z456,Z3563,Z7034,Z456⟩,⟨(R u121 Z1279 121),Z4646,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1998,Z5654,Z1998,Z1998⟩,⟨Z2680,(R Z6337 u80 80),Z2680,Z2680⟩⟩,⟨⟨(R u78 Z633 78),Z3730,Z7212,(R u78 Z633 78)⟩,⟨Z1398,(R Z5018 u124 124),Z1398,Z1398⟩,⟨Z2131,(R Z5804 u124 124),Z2131,Z2131⟩,⟨(R u53 Z2818 53),Z6513,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u121 Z3038 121),Z6771,(R u68 (R u65 Z63 65) 68)⟩,⟨Z887,Z4098,(R Z7441 u80 80),Z887⟩,⟨(R u65 Z1689 65),Z5330,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2316 u61 61),Z6057,(R Z2316 u61 61),(R Z2316 u61 61)⟩⟩,⟨⟨Z270,Z3384,Z6923,Z270⟩,⟨Z1082,Z4522,(R Z7641 u88 88),Z1082⟩,⟨Z1871,(R Z5496 u124 124),Z1871,Z1871⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6220 u110 110),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z500,Z3591,(R Z7076 u80 80),Z500⟩,⟨Z1322,Z4708,Z1322,Z1322⟩,⟨Z2021,(R Z5684 u124 124),Z2021,Z2021⟩,⟨(R Z2717 u124 124),Z6373,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),Z3782,Z7258,(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨Z1449,(R Z5051 u124 124),Z1449,Z1449⟩,⟨Z2171,Z5853,Z2171,Z2171⟩,⟨(R u64 Z2877 64),Z6549,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R u121 (R u117 Z3148 117) 121),(R Z6802 u110 110),(R u4 Z153 4)⟩,⟨(R Z940 u23 23),(R Z4180 u124 124),(R Z7465 u80 80),(R Z940 u23 23)⟩,⟨Z1746,Z5374,Z1746,Z1746⟩,⟨(R (R Z2370 u14 14) u48 48),(R Z6109 u80 80),(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩⟩,⟨⟨(R u4 Z335 4),Z3465,(R Z6944 u80 80),(R u4 Z335 4)⟩,⟨(R Z1124 u88 88),Z4568,Z7707,(R Z1124 u88 88)⟩,⟨Z1929,Z5534,Z1929,Z1929⟩,⟨Z2608,Z6258,Z2608,Z2608⟩⟩,⟨⟨Z544,Z3647,(R Z7148 u110 110),Z544⟩,⟨Z1346,Z4917,Z1346,Z1346⟩,⟨(R Z2055 u48 48),Z5724,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u117 Z2740 117),Z6421,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z716,Z3806,Z7290,Z716⟩,⟨Z1497,Z5098,Z1497,Z1497⟩,⟨Z2206,(R Z5906 u88 88),Z2206,Z2206⟩,⟨(R u57 Z2922 57),(R Z6614 u110 110),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3257,Z6858,(R u68 Z170 68)⟩,⟨(R u4 Z976 4),(R Z4360 u124 124),(R Z7506 u88 88),(R u4 Z976 4)⟩,⟨Z1790,Z5411,Z1790,Z1790⟩,⟨(R u112 Z2431 112),Z6146,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨(R u1 Z392 1),Z3496,Z6995,(R u1 Z392 1)⟩,⟨(R (R Z1203 u23 23) u32 32),Z4604,Z7784,(R (R Z1203 u23 23) u32 32)⟩,⟨Z1963,(R Z5556 u124 124),Z1963,Z1963⟩,⟨Z2647,(R (R Z6302 u80 80) u88 88),Z2647,Z2647⟩⟩,⟨⟨(R u68 Z586 68),Z3696,Z7185,(R u68 Z586 68)⟩,⟨Z1375,Z4975,Z1375,Z1375⟩,⟨(R u57 Z2086 57),(R Z5765 u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2759 53),(R Z6466 u88 88),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z747,Z3862,Z7356,Z747⟩,⟨(R u78 Z1543 78),Z5149,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2228,Z5973,Z2228,Z2228⟩,⟨(R u121 Z2942 121),(R Z6674 u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u62 (R u57 Z2947 57) 62),(R Z6692 u110 110),(R u1 Z8 1)⟩,⟨(R Z752 u80 80),Z3875,(R Z7379 u110 110),(R Z752 u80 80)⟩,⟨Z1572,(R Z5162 u124 124),Z1572,Z1572⟩,⟨Z2235,Z5985,Z2235,Z2235⟩⟩,⟨⟨Z175,Z3263,Z6872,Z175⟩,⟨(R u4 Z986 4),Z4378,Z7516,(R u4 Z986 4)⟩,⟨Z1808,Z5421,Z1808,Z1808⟩,⟨(R u112 Z2436 112),Z6161,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R u65 Z418 65),Z3505,(R Z7005 u110 110),(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),(R Z4612 u124 124),Z7806,(R u57 Z1239 57)⟩,⟨Z1973,Z5565,Z1973,Z1973⟩,⟨Z2662,(R Z6317 u80 80),Z2662,Z2662⟩⟩,⟨⟨Z612,Z3713,(R Z7192 u80 80),Z612⟩,⟨Z1386,Z4994,Z1386,Z1386⟩,⟨(R u57 Z2100 57),Z5778,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2780 117),(R (R Z6478 u88 88) u110 110),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u57 Z3001 57),Z6734,(R u65 Z29 65)⟩,⟨(R u65 Z840 65),Z4066,(R (R Z7425 u80 80) u88 88),(R u65 Z840 65)⟩,⟨(R u87 Z1597 87),Z5313,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2272,Z6030,Z2272,Z2272⟩⟩,⟨⟨(R Z249 u14 14),Z3353,Z6907,(R Z249 u14 14)⟩,⟨(R u117 Z1056 117),Z4493,(R Z7561 u110 110),(R u117 Z1056 117)⟩,⟨(R u4 Z1838 4),Z5472,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128),Z6197,(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128),(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128)⟩⟩,⟨⟨(R Z466 u14 14),Z3572,Z7046,(R Z466 u14 14)⟩,⟨Z1300,(R Z4682 u124 124),Z1300,Z1300⟩,⟨Z2005,Z5666,Z2005,Z2005⟩,⟨Z2691,Z6349,Z2691,Z2691⟩⟩,⟨⟨Z639,Z3738,(R Z7235 u88 88),Z639⟩,⟨(R Z1420 u32 32),Z5028,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2147,Z5813,Z2147,Z2147⟩,⟨(R u117 (R u87 Z2836 87) 117),Z6521,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R u64 Z3057 64),(R Z6782 u80 80),(R u4 (R u1 Z91 1) 4)⟩,⟨Z899,Z4108,(R (R Z7449 u80 80) u110 110),Z899⟩,⟨Z1706,(R Z5337 u124 124),Z1706,Z1706⟩,⟨Z2334,Z6073,Z2334,Z2334⟩⟩,⟨⟨(R Z302 u23 23),Z3413,Z6929,(R Z302 u23 23)⟩,⟨Z1098,Z4536,(R Z7661 u88 88),Z1098⟩,⟨(R u117 Z1900 117),(R Z5503 u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2581,(R Z6234 u80 80),Z2581,Z2581⟩⟩,⟨⟨Z518,Z3613,Z7085,Z518⟩,⟨Z1329,Z4717,Z1329,Z1329⟩,⟨Z2027,(R Z5699 u124 124),Z2027,Z2027⟩,⟨(R u53 Z2725 53),Z6390,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z705,Z3789,(R Z7268 u110 110),Z705⟩,⟨(R Z1470 u61 61),Z5080,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2183 u110 110),(R Z5863 u124 124),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R Z2906 u128 128),Z6569,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R u64 (R u62 Z3174 62) 64),(R Z6823 u88 88),(R u4 Z158 4)⟩,⟨Z945,(R Z4302 u124 124),(R (R Z7475 u80 80) u110 110),Z945⟩,⟨Z1760,Z5381,Z1760,Z1760⟩,⟨Z2415,(R Z6121 u88 88),Z2415,Z2415⟩⟩,⟨⟨(R u4 Z346 4),Z3472,Z6957,(R u4 Z346 4)⟩,⟨(R u87 Z1167 87),(R Z4580 u124 124),(R Z7737 u110 110),(R u87 Z1167 87)⟩,⟨Z1939,Z5541,Z1939,Z1939⟩,⟨Z2618,Z6269,Z2618,Z2618⟩⟩,⟨⟨(R u4 Z554 4),Z3675,Z7161,(R u4 Z554 4)⟩,⟨Z1359,Z4942,Z1359,Z1359⟩,⟨(R u112 Z2064 112),(R Z5744 u124 124),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u117 Z2747 117),(R Z6434 u110 110),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z722,Z3833,(R Z7300 u80 80),Z722⟩,⟨(R u62 Z1507 62),Z5107,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2215,Z5946,Z2215,Z2215⟩,⟨(R u121 Z2930 121),Z6630,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u62 (R u57 Z2951 57) 62),Z6702,(R u1 Z14 1)⟩,⟨(R Z756 u80 80),Z3879,(R Z7400 u80 80),(R Z756 u80 80)⟩,⟨(R u96 Z1583 96),(R Z5169 u124 124),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2239,Z5997,Z2239,Z2239⟩⟩,⟨⟨(R u1 Z186 1),(R u64 (R u62 Z3275 62) 64),Z6885,(R u1 Z186 1)⟩,⟨(R u68 Z999 68),Z4408,Z7525,(R u68 Z999 68)⟩,⟨Z1816,(R Z5428 u124 124),Z1816,Z1816⟩,⟨Z2440,(R Z6173 u80 80),Z2440,Z2440⟩⟩,⟨⟨(R u65 Z427 65),Z3531,(R Z7012 u110 110),(R u65 Z427 65)⟩,⟨(R u121 Z1265 121),Z4629,(R Z7813 u110 110),(R u121 Z1265 121)⟩,⟨Z1977,Z5577,Z1977,Z1977⟩,⟨Z2667,(R Z6325 u80 80),Z2667,Z2667⟩⟩,⟨⟨Z619,Z3719,(R Z7196 u80 80),Z619⟩,⟨Z1390,Z5004,Z1390,Z1390⟩,⟨(R u121 Z2117 121),(R Z5783 u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u117 Z2786 117),(R Z6485 u88 88),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 Z3011 57),Z6755,(R u65 Z33 65)⟩,⟨(R u65 Z851 65),Z4078,(R (R Z7431 u80 80) u88 88),(R u65 Z851 65)⟩,⟨(R u96 (R (R Z1653 u80 80) u88 88) 96),Z5319,(R u96 (R (R Z1653 u80 80) u88 88) 96),(R u96 (R (R Z1653 u80 80) u88 88) 96)⟩,⟨(R u112 Z2281 112),(R Z6041 u80 80),(R u112 Z2281 112),(R u112 Z2281 112)⟩⟩,⟨⟨(R Z254 u14 14),Z3372,Z6911,(R Z254 u14 14)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z4509,Z7586,(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u68 Z1854 68),Z5480,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2507,Z6206,Z2507,Z2507⟩⟩,⟨⟨Z476,Z3579,(R Z7053 u80 80),Z476⟩,⟨Z1311,Z4693,Z1311,Z1311⟩,⟨Z2010,Z5671,Z2010,Z2010⟩,⟨Z2699,Z6357,Z2699,Z2699⟩⟩,⟨⟨Z645,Z3753,(R Z7244 u110 110),Z645⟩,⟨(R u96 Z1425 96),Z5035,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2157,(R Z5825 u124 124),Z2157,Z2157⟩,⟨(R u117 Z2846 117),Z6533,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R u64 Z3064 64),(R Z6787 u80 80),(R u68 (R u65 Z117 65) 68)⟩,⟨Z911,Z4118,(R (R Z7457 u80 80) u110 110),Z911⟩,⟨Z1724,(R Z5360 u124 124),Z1724,Z1724⟩,⟨(R Z2345 u110 110),(R Z6085 u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩⟩,⟨⟨(R u87 Z310 87),Z3420,(R Z6936 u80 80),(R u87 Z310 87)⟩,⟨Z1108,(R Z4544 u124 124),(R Z7671 u88 88),Z1108⟩,⟨(R u117 Z1909 117),Z5523,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2599,(R Z6245 u88 88),Z2599,Z2599⟩⟩,⟨⟨Z531,Z3633,(R Z7107 u88 88),Z531⟩,⟨Z1335,(R Z4725 u124 124),Z1335,Z1335⟩,⟨Z2031,(R Z5706 u124 124),Z2031,Z2031⟩,⟨(R u53 Z2731 53),(R Z6402 u88 88),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z709,Z3795,Z7273,Z709⟩,⟨Z1476,Z5088,Z1476,Z1476⟩,⟨(R Z2187 u110 110),Z5874,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R (R Z2910 u88 88) u128 128),Z6594,(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R u64 Z3218 64),Z6831,(R u68 Z163 68)⟩,⟨(R u87 Z954 87),Z4311,(R (R Z7483 u80 80) u110 110),(R u87 Z954 87)⟩,⟨Z1764,Z5393,Z1764,Z1764⟩,⟨Z2419,Z6129,Z2419,Z2419⟩⟩,⟨⟨(R u4 Z353 4),Z3481,(R Z6973 u88 88),(R u4 Z353 4)⟩,⟨(R u87 Z1175 87),Z4588,Z7757,(R u87 Z1175 87)⟩,⟨Z1948,Z5546,Z1948,Z1948⟩,⟨Z2623,Z6285,Z2623,Z2623⟩⟩,⟨⟨(R u4 Z561 4),Z3684,(R Z7176 u88 88),(R u4 Z561 4)⟩,⟨Z1367,(R Z4949 u124 124),Z1367,Z1367⟩,⟨(R u112 Z2070 112),(R Z5751 u124 124),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u117 Z2752 117),(R Z6450 u88 88),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z728,Z3840,(R Z7305 u80 80),Z728⟩,⟨(R u96 Z1528 96),Z5114,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2220,Z5958,Z2220,Z2220⟩,⟨(R u121 Z2934 121),(R Z6638 u110 110),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z2955 57),(R Z6719 u88 88),(R u65 Z21 65)⟩,⟨(R (R (R Z781 u14 14) u32 32) u48 48),Z3883,(R Z7404 u80 80),(R (R (R Z781 u14 14) u32 32) u48 48)⟩,⟨(R u96 (R u87 Z1587 87) 96),(R Z5180 u124 124),(R u96 (R u87 Z1587 87) 96),(R u96 (R u87 Z1587 87) 96)⟩,⟨Z2245,Z6009,Z2245,Z2245⟩⟩,⟨⟨(R u65 Z208 65),Z3323,Z6894,(R u65 Z208 65)⟩,⟨(R u68 Z1012 68),Z4420,Z7529,(R u68 Z1012 68)⟩,⟨(R u4 Z1825 4),(R Z5451 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2444,Z6181,Z2444,Z2444⟩⟩,⟨⟨Z436,Z3547,Z7025,Z436⟩,⟨(R u121 Z1274 121),Z4636,(R Z7838 u110 110),(R u121 Z1274 121)⟩,⟨Z1986,Z5583,Z1986,Z1986⟩,⟨Z2677,(R (R Z6333 u80 80) u110 110),Z2677,Z2677⟩⟩,⟨⟨(R u78 Z629 78),Z3726,(R Z7200 u80 80),(R u78 Z629 78)⟩,⟨Z1394,Z5012,Z1394,Z1394⟩,⟨(R u121 Z2125 121),Z5792,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2808 53),Z6501,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u57 Z3015 57),(R Z6760 u110 110),(R u4 (R u1 Z38 1) 4)⟩,⟨Z875,Z4088,(R Z7438 u80 80),Z875⟩,⟨(R (R u96 (R (R Z1658 u80 80) u88 88) 96) u128 128),Z5326,(R (R u96 (R (R Z1658 u80 80) u88 88) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u88 88) 96) u128 128)⟩,⟨Z2299,Z6049,Z2299,Z2299⟩⟩,⟨⟨Z264,Z3378,(R Z6917 u80 80),Z264⟩,⟨Z1076,Z4514,(R Z7636 u88 88),Z1076⟩,⟨(R u68 Z1862 68),Z5487,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6214,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u78 Z485 78),Z3586,(R Z7071 u80 80),(R u78 Z485 78)⟩,⟨Z1317,Z4705,Z1317,Z1317⟩,⟨Z2014,(R Z5677 u124 124),Z2014,Z2014⟩,⟨(R Z2714 u124 124),Z6365,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u78 Z686 78),Z3776,Z7251,(R u78 Z686 78)⟩,⟨(R Z1444 u124 124),Z5047,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2162,(R Z5832 u124 124),Z2162,Z2162⟩,⟨Z2865,Z6541,Z2865,Z2865⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3072,(R Z6791 u80 80),(R u4 Z150 4)⟩,⟨Z916,Z4169,(R Z7462 u80 80),Z916⟩,⟨Z1736,(R Z5370 u124 124),Z1736,Z1736⟩,⟨(R u62 Z2354 62),Z6101,(R u62 Z2354 62),(R u62 Z2354 62)⟩⟩,⟨⟨(R u87 Z327 87),Z3427,(R Z6940 u80 80),(R u87 Z327 87)⟩,⟨Z1121,Z4556,(R Z7685 u88 88),Z1121⟩,⟨(R u117 Z1917 117),(R Z5529 u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2605,Z6253,Z2605,Z2605⟩⟩,⟨⟨Z540,Z3642,(R Z7116 u88 88),Z540⟩,⟨Z1339,Z4905,Z1339,Z1339⟩,⟨(R Z2051 u48 48),Z5717,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u117 Z2737 117),Z6413,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z713,Z3801,Z7281,Z713⟩,⟨Z1487,Z5094,Z1487,Z1487⟩,⟨Z2195,(R Z5894 u80 80),Z2195,Z2195⟩,⟨(R u57 Z2918 57),Z6609,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z3237 u61 61),Z6837,(R u68 Z167 68)⟩,⟨Z967,Z4352,(R Z7501 u88 88),Z967⟩,⟨Z1787,(R Z5405 u124 124),Z1787,Z1787⟩,⟨(R u112 Z2428 112),Z6138,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R (R Z384 u80 80) u88 88),Z3491,(R Z6980 u88 88),(R (R Z384 u80 80) u88 88)⟩,⟨(R (R u87 Z1179 87) u88 88),Z4600,Z7779,(R (R u87 Z1179 87) u88 88)⟩,⟨Z1954,Z5551,Z1954,Z1954⟩,⟨Z2644,(R Z6297 u80 80),Z2644,Z2644⟩⟩,⟨⟨(R u68 Z574 68),Z3691,Z7181,(R u68 Z574 68)⟩,⟨Z1372,Z4965,Z1372,Z1372⟩,⟨(R u112 Z2076 112),Z5760,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u53 Z2756 53),(R Z6461 u88 88),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z744,Z3859,(R Z7340 u88 88),Z744⟩,⟨(R u96 Z1537 96),Z5142,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2224,Z5966,Z2224,Z2224⟩,⟨(R u121 Z2939 121),(R Z6657 u110 110),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 Z2982 121),Z6725,(R u65 Z25 65)⟩,⟨(R u1 Z814 1),Z3954,(R Z7408 u80 80),(R u1 Z814 1)⟩,⟨Z1591,Z5186,Z1591,Z1591⟩,⟨(R Z2267 u48 48),Z6018,(R Z2267 u48 48),(R Z2267 u48 48)⟩⟩,⟨⟨(R u65 Z218 65),Z3337,Z6903,(R u65 Z218 65)⟩,⟨(R u53 Z1032 53),Z4480,Z7543,(R u53 Z1032 53)⟩,⟨(R u4 Z1833 4),(R Z5461 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2453,Z6189,Z2453,Z2453⟩⟩,⟨⟨(R Z461 u14 14),Z3564,Z7037,(R Z461 u14 14)⟩,⟨(R u121 Z1280 121),Z4648,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2001,(R Z5660 u124 124),Z2001,Z2001⟩,⟨Z2681,(R Z6338 u80 80),Z2681,Z2681⟩⟩,⟨⟨(R u78 Z634 78),Z3732,Z7220,(R u78 Z634 78)⟩,⟨Z1410,Z5020,Z1410,Z1410⟩,⟨Z2136,Z5806,Z2136,Z2136⟩,⟨(R u53 Z2820 53),Z6514,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u121 Z3039 121),Z6773,(R u68 (R u65 Z64 65) 68)⟩,⟨Z888,Z4101,(R Z7442 u80 80),Z888⟩,⟨(R u65 Z1692 65),Z5331,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2318 u61 61),Z6061,(R Z2318 u61 61),(R Z2318 u61 61)⟩⟩,⟨⟨(R u78 Z274 78),Z3385,Z6924,(R u78 Z274 78)⟩,⟨Z1087,Z4524,(R Z7646 u88 88),Z1087⟩,⟨(R u53 Z1874 53),Z5498,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6221,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z512,Z3593,(R (R Z7078 u80 80) u110 110),Z512⟩,⟨Z1325,(R Z4709 u124 124),Z1325,Z1325⟩,⟨Z2023,Z5686,Z2023,Z2023⟩,⟨(R Z2718 u124 124),Z6374,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),Z3783,(R Z7261 u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨Z1450,Z5053,Z1450,Z1450⟩,⟨Z2176,Z5856,Z2176,Z2176⟩,⟨Z2878,(R Z6553 u110 110),Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R u121 (R u117 Z3149 117) 121),Z6803,(R u4 Z154 4)⟩,⟨Z941,Z4186,(R Z7466 u80 80),Z941⟩,⟨Z1749,Z5376,Z1749,Z1749⟩,⟨Z2401,(R Z6110 u80 80),Z2401,Z2401⟩⟩,⟨⟨(R u4 Z339 4),Z3467,(R Z6947 u88 88),(R u4 Z339 4)⟩,⟨(R Z1125 u88 88),Z4569,(R Z7708 u110 110),(R Z1125 u88 88)⟩,⟨Z1931,Z5536,Z1931,Z1931⟩,⟨Z2609,Z6261,Z2609,Z2609⟩⟩,⟨⟨Z545,Z3649,Z7153,Z545⟩,⟨Z1348,(R Z4918 u124 124),Z1348,Z1348⟩,⟨(R Z2056 u48 48),(R Z5729 u124 124),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u117 Z2741 117),Z6422,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z717,Z3808,(R (R Z7295 u80 80) u88 88),Z717⟩,⟨Z1498,(R Z5099 u124 124),Z1498,Z1498⟩,⟨Z2207,Z5914,Z2207,Z2207⟩,⟨(R u57 Z2926 57),Z6617,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z3258 u128 128),(R Z6859 u110 110),(R u68 Z171 68)⟩,⟨(R u4 Z978 4),Z4366,(R (R Z7508 u88 88) u110 110),(R u4 Z978 4)⟩,⟨Z1791,(R Z5412 u124 124),Z1791,Z1791⟩,⟨(R u112 Z2432 112),Z6149,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R u1 Z395 1),Z3498,(R Z6997 u110 110),(R u1 Z395 1)⟩,⟨(R (R Z1206 u23 23) u32 32),Z4606,Z7785,(R (R Z1206 u23 23) u32 32)⟩,⟨Z1966,Z5558,Z1966,Z1966⟩,⟨Z2648,(R Z6305 u80 80),Z2648,Z2648⟩⟩,⟨⟨(R u68 Z587 68),Z3707,Z7186,(R u68 Z587 68)⟩,⟨Z1377,(R Z4976 u124 124),Z1377,Z1377⟩,⟨(R u57 Z2089 57),Z5767,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2760 53),(R Z6470 u88 88),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z748,Z3866,Z7363,Z748⟩,⟨Z1553,(R Z5154 u124 124),Z1553,Z1553⟩,⟨Z2230,Z5974,Z2230,Z2230⟩,⟨(R u121 Z2943 121),Z6681,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z2948 57),(R Z6693 u110 110),(R u1 Z9 1)⟩,⟨(R Z753 u80 80),Z3876,Z7386,(R Z753 u80 80)⟩,⟨(R u96 Z1580 96),Z5164,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2236,Z5986,Z2236,Z2236⟩⟩,⟨⟨(R u1 Z176 1),(R u64 (R u62 Z3265 62) 64),Z6876,(R u1 Z176 1)⟩,⟨(R u4 Z987 4),Z4380,Z7517,(R u4 Z987 4)⟩,⟨Z1813,Z5423,Z1813,Z1813⟩,⟨(R u112 Z2437 112),Z6162,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R u65 Z421 65),Z3506,Z7006,(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),Z4618,(R Z7808 u110 110),(R u57 Z1242 57)⟩,⟨(R Z1974 u110 110),Z5572,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2663,(R Z6318 u80 80),Z2663,Z2663⟩⟩,⟨⟨Z614,Z3715,(R Z7193 u80 80),Z614⟩,⟨Z1387,(R Z4999 u124 124),Z1387,Z1387⟩,⟨(R u57 Z2102 57),Z5779,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2782 117),(R (R Z6480 u88 88) u110 110),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u57 Z3002 57),Z6740,(R u65 Z30 65)⟩,⟨(R u65 Z843 65),Z4068,(R (R Z7426 u80 80) u88 88),(R u65 Z843 65)⟩,⟨Z1598,Z5316,Z1598,Z1598⟩,⟨(R u112 Z2273 112),Z6033,(R u112 Z2273 112),(R u112 Z2273 112)⟩⟩,⟨⟨(R Z250 u14 14),Z3355,Z6908,(R Z250 u14 14)⟩,⟨(R u117 Z1058 117),Z4496,(R Z7567 u88 88),(R u117 Z1058 117)⟩,⟨(R u68 Z1848 68),Z5475,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R u112 (R (R Z2504 u80 80) u110 110) 112) u128 128),Z6201,(R (R u112 (R (R Z2504 u80 80) u110 110) 112) u128 128),(R (R u112 (R (R Z2504 u80 80) u110 110) 112) u128 128)⟩⟩,⟨⟨(R u78 Z467 78),Z3574,Z7047,(R u78 Z467 78)⟩,⟨Z1302,(R Z4684 u124 124),Z1302,Z1302⟩,⟨Z2007,Z5667,Z2007,Z2007⟩,⟨Z2693,Z6350,Z2693,Z2693⟩⟩,⟨⟨Z640,Z3739,(R Z7236 u88 88),Z640⟩,⟨(R u96 Z1421 96),Z5031,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2149,(R Z5815 u124 124),Z2149,Z2149⟩,⟨(R u117 Z2843 117),Z6522,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R u64 Z3058 64),(R Z6784 u80 80),(R u4 (R u1 Z92 1) 4)⟩,⟨Z901,(R Z4110 u124 124),(R Z7450 u80 80),Z901⟩,⟨Z1712,Z5339,Z1712,Z1712⟩,⟨Z2336,Z6074,Z2336,Z2336⟩⟩,⟨⟨Z303,Z3415,(R Z6932 u80 80),Z303⟩,⟨Z1100,Z4538,(R (R Z7663 u88 88) u110 110),Z1100⟩,⟨(R u117 Z1903 117),Z5505,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2582,Z6237,Z2582,Z2582⟩⟩,⟨⟨Z525,Z3620,Z7087,Z525⟩,⟨Z1330,Z4718,Z1330,Z1330⟩,⟨Z2028,Z5701,Z2028,Z2028⟩,⟨(R u53 Z2726 53),Z6393,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z706,Z3791,Z7269,Z706⟩,⟨(R Z1471 u61 61),Z5084,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R Z2184 u110 110),Z5865,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R (R Z2907 u88 88) u128 128),Z6570,(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R u62 (R Z3183 u61 61) 62),(R (R Z6825 u88 88) u110 110),(R u68 Z160 68)⟩,⟨(R u87 Z948 87),(R Z4304 u124 124),(R Z7477 u80 80),(R u87 Z948 87)⟩,⟨Z1761,Z5382,Z1761,Z1761⟩,⟨Z2416,(R Z6122 u88 88),Z2416,Z2416⟩⟩,⟨⟨(R u4 Z347 4),Z3473,Z6962,(R u4 Z347 4)⟩,⟨(R u87 Z1169 87),Z4585,(R Z7744 u110 110),(R u87 Z1169 87)⟩,⟨Z1942,Z5542,Z1942,Z1942⟩,⟨Z2620,Z6270,Z2620,Z2620⟩⟩,⟨⟨(R u4 Z555 4),Z3677,(R Z7168 u110 110),(R u4 Z555 4)⟩,⟨Z1363,Z4943,Z1363,Z1363⟩,⟨(R u112 Z2065 112),Z5746,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u117 Z2748 117),Z6441,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z723,Z3835,(R Z7301 u80 80),Z723⟩,⟨(R u62 Z1509 62),Z5109,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2216,Z5953,Z2216,Z2216⟩,⟨(R u121 Z2931 121),Z6633,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u62 (R u57 Z2952 57) 62),Z6714,(R u1 Z15 1)⟩,⟨Z757,Z3880,(R Z7401 u80 80),Z757⟩,⟨(R u96 (R u87 Z1584 87) 96),Z5171,(R u96 (R u87 Z1584 87) 96),(R u96 (R u87 Z1584 87) 96)⟩,⟨Z2240,Z5998,Z2240,Z2240⟩⟩,⟨⟨(R u65 Z202 65),Z3317,(R Z6886 u80 80),(R u65 Z202 65)⟩,⟨(R u68 Z1004 68),(R Z4410 u124 124),Z7526,(R u68 Z1004 68)⟩,⟨Z1817,Z5430,Z1817,Z1817⟩,⟨Z2441,(R Z6174 u80 80),Z2441,Z2441⟩⟩,⟨⟨(R u65 Z428 65),Z3534,Z7013,(R u65 Z428 65)⟩,⟨(R u121 Z1268 121),Z4630,(R Z7819 u110 110),(R u121 Z1268 121)⟩,⟨Z1982,(R Z5578 u124 124),Z1982,Z1982⟩,⟨Z2668,(R Z6326 u80 80),Z2668,Z2668⟩⟩,⟨⟨(R u78 Z626 78),Z3721,(R Z7197 u80 80),(R u78 Z626 78)⟩,⟨Z1391,Z5008,Z1391,Z1391⟩,⟨(R u121 Z2119 121),Z5785,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u117 Z2789 117),(R Z6486 u88 88),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u57 Z3012 57),Z6756,(R u65 Z34 65)⟩,⟨Z859,Z4080,(R (R Z7432 u80 80) u88 88),Z859⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),Z5322,(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨(R Z2292 u124 124),(R Z6042 u80 80),(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨(R u78 Z256 78),Z3373,(R Z6913 u110 110),(R u78 Z256 78)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z4510,Z7598,(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u68 Z1857 68),Z5482,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6209,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u78 Z478 78),Z3582,Z7061,(R u78 Z478 78)⟩,⟨Z1313,Z4696,Z1313,Z1313⟩,⟨Z2011,Z5672,Z2011,Z2011⟩,⟨Z2704,Z6358,Z2704,Z2704⟩⟩,⟨⟨Z651,Z3756,Z7245,Z651⟩,⟨(R u96 Z1426 96),Z5042,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2159,Z5827,Z2159,Z2159⟩,⟨(R u117 (R u87 Z2847 87) 117),Z6534,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R u64 Z3069 64),(R Z6788 u80 80),(R u68 (R u65 Z118 65) 68)⟩,⟨Z913,Z4120,(R Z7458 u80 80),Z913⟩,⟨Z1726,Z5362,Z1726,Z1726⟩,⟨(R Z2346 u110 110),Z6089,(R Z2346 u110 110),(R Z2346 u110 110)⟩⟩,⟨⟨(R u87 Z317 87),Z3422,(R Z6937 u80 80),(R u87 Z317 87)⟩,⟨Z1110,Z4550,(R (R Z7674 u88 88) u110 110),Z1110⟩,⟨(R u117 Z1911 117),Z5524,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2600,(R Z6246 u88 88),Z2600,Z2600⟩⟩,⟨⟨Z532,Z3637,(R Z7110 u88 88),Z532⟩,⟨Z1336,(R Z4726 u124 124),Z1336,Z1336⟩,⟨Z2033,Z5709,Z2033,Z2033⟩,⟨(R u53 Z2732 53),Z6405,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z710,Z3797,(R Z7274 u110 110),Z710⟩,⟨Z1479,Z5090,Z1479,Z1479⟩,⟨(R Z2188 u110 110),Z5878,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R (R Z2911 u88 88) u128 128),Z6601,(R (R Z2911 u88 88) u128 128),(R (R Z2911 u88 88) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R u64 Z3219 64),Z6833,(R u68 Z164 68)⟩,⟨(R u87 Z956 87),Z4312,(R (R Z7484 u80 80) u110 110),(R u87 Z956 87)⟩,⟨Z1765,(R Z5394 u124 124),Z1765,Z1765⟩,⟨Z2420,Z6130,Z2420,Z2420⟩⟩,⟨⟨(R u68 Z361 68),Z3483,(R Z6976 u88 88),(R u68 Z361 68)⟩,⟨(R (R u87 Z1176 87) u88 88),Z4590,(R Z7763 u110 110),(R (R u87 Z1176 87) u88 88)⟩,⟨Z1949,Z5547,Z1949,Z1949⟩,⟨Z2634,Z6286,Z2634,Z2634⟩⟩,⟨⟨(R u4 Z563 4),Z3686,Z7177,(R u4 Z563 4)⟩,⟨Z1368,Z4951,Z1368,Z1368⟩,⟨(R u112 Z2071 112),Z5753,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2753,(R Z6453 u88 88),Z2753,Z2753⟩⟩,⟨⟨Z731,Z3841,(R Z7334 u88 88),Z731⟩,⟨(R u96 (R u78 Z1529 78) 96),Z5129,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2221,Z5961,Z2221,Z2221⟩,⟨(R u121 Z2936 121),Z6642,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z2956 57),Z6722,(R u65 Z22 65)⟩,⟨(R (R (R Z782 u14 14) u32 32) u48 48),Z3884,(R Z7405 u80 80),(R (R (R Z782 u14 14) u32 32) u48 48)⟩,⟨(R u96 (R u87 Z1588 87) 96),Z5182,(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,⟨(R Z2263 u48 48),Z6010,(R Z2263 u48 48),(R Z2263 u48 48)⟩⟩,⟨⟨(R u65 Z212 65),Z3325,Z6898,(R u65 Z212 65)⟩,⟨(R u68 Z1016 68),Z4470,(R Z7535 u110 110),(R u68 Z1016 68)⟩,⟨(R u4 Z1827 4),Z5453,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2445,Z6182,Z2445,Z2445⟩⟩,⟨⟨Z440,Z3548,(R Z7027 u110 110),Z440⟩,⟨(R u121 Z1276 121),(R Z4638 u124 124),(R Z7849 u110 110),(R u121 Z1276 121)⟩,⟨Z1995,(R Z5585 u124 124),Z1995,Z1995⟩,⟨Z2678,(R (R Z6334 u80 80) u110 110),Z2678,Z2678⟩⟩,⟨⟨(R u78 Z631 78),Z3727,Z7205,(R u78 Z631 78)⟩,⟨Z1396,Z5013,Z1396,Z1396⟩,⟨(R u121 Z2126 121),(R Z5793 u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2809 53),Z6502,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u121 Z3036 121),Z6761,(R u4 (R u1 Z39 1) 4)⟩,⟨Z882,Z4090,(R Z7439 u80 80),Z882⟩,⟨(R u1 Z1663 1),Z5328,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2302,(R Z6053 u88 88),Z2302,Z2302⟩⟩,⟨⟨(R u78 Z268 78),Z3380,(R Z6920 u88 88),(R u78 Z268 78)⟩,⟨Z1079,Z4518,(R Z7637 u88 88),Z1079⟩,⟨(R u68 Z1863 68),Z5494,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6217 u110 110),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z490,Z3587,(R Z7074 u80 80),Z490⟩,⟨Z1319,Z4706,Z1319,Z1319⟩,⟨Z2018,Z5679,Z2018,Z2018⟩,⟨Z2715,Z6369,Z2715,Z2715⟩⟩,⟨⟨(R u78 Z695 78),Z3778,(R Z7253 u110 110),(R u78 Z695 78)⟩,⟨Z1447,(R Z5048 u124 124),Z1447,Z1447⟩,⟨Z2164,Z5834,Z2164,Z2164⟩,⟨(R u64 Z2868 64),Z6542,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3076,Z6798,(R u4 Z151 4)⟩,⟨Z917,Z4176,(R Z7463 u80 80),Z917⟩,⟨Z1743,Z5372,Z1743,Z1743⟩,⟨(R u62 Z2356 62),Z6102,(R u62 Z2356 62),(R u62 Z2356 62)⟩⟩,⟨⟨Z329,Z3428,(R (R Z6942 u80 80) u110 110),Z329⟩,⟨Z1122,Z4558,(R Z7693 u110 110),Z1122⟩,⟨Z1919,Z5531,Z1919,Z1919⟩,⟨Z2606,Z6254,Z2606,Z2606⟩⟩,⟨⟨Z541,Z3644,(R Z7124 u110 110),Z541⟩,⟨Z1340,Z4906,Z1340,Z1340⟩,⟨(R Z2052 u48 48),Z5721,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u117 Z2738 117),Z6417,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z714,Z3803,(R Z7283 u110 110),Z714⟩,⟨Z1495,Z5096,Z1495,Z1495⟩,⟨Z2196,Z5898,Z2196,Z2196⟩,⟨(R u57 Z2920 57),Z6610,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3254,Z6856,(R u68 Z168 68)⟩,⟨Z970,Z4356,(R Z7504 u88 88),Z970⟩,⟨Z1788,Z5407,Z1788,Z1788⟩,⟨(R u112 Z2429 112),Z6141,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z387,Z3493,Z6989,Z387⟩,⟨(R (R u87 Z1180 87) u88 88),Z4601,Z7780,(R (R u87 Z1180 87) u88 88)⟩,⟨Z1957,Z5554,Z1957,Z1957⟩,⟨Z2645,(R Z6298 u80 80),Z2645,Z2645⟩⟩,⟨⟨(R u68 Z580 68),Z3692,Z7182,(R u68 Z580 68)⟩,⟨Z1373,Z4967,Z1373,Z1373⟩,⟨Z2079,Z5763,Z2079,Z2079⟩,⟨(R u53 Z2757 53),(R Z6462 u88 88),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z745,Z3860,(R Z7341 u88 88),Z745⟩,⟨(R u96 (R u78 Z1538 78) 96),(R Z5145 u124 124),(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨Z2225,(R Z5969 u80 80),Z2225,Z2225⟩,⟨(R u121 Z2940 121),Z6666,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z2998 u124 124) u126 126),(R Z6727 u110 110),(R u65 Z26 65)⟩,⟨(R u1 Z817 1),Z4052,(R Z7409 u80 80),(R u1 Z817 1)⟩,⟨(R u87 Z1593 87),(R Z5187 u124 124),(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨(R Z2268 u48 48),Z6021,(R Z2268 u48 48),(R Z2268 u48 48)⟩⟩,⟨⟨(R u65 Z219 65),Z3341,Z6904,(R u65 Z219 65)⟩,⟨(R u53 Z1041 53),Z4482,Z7544,(R u53 Z1041 53)⟩,⟨(R u4 Z1834 4),Z5463,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u112 Z2485 112),Z6190,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R Z462 u14 14),Z3566,(R Z7038 u80 80),(R Z462 u14 14)⟩,⟨Z1282,Z4673,Z1282,Z1282⟩,⟨Z2002,Z5662,Z2002,Z2002⟩,⟨Z2688,(R Z6340 u80 80),Z2688,Z2688⟩⟩,⟨⟨(R u78 Z635 78),Z3733,(R Z7227 u88 88),(R u78 Z635 78)⟩,⟨(R Z1415 u32 32),Z5021,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2140,(R Z5808 u124 124),Z2140,Z2140⟩,⟨(R u117 Z2833 117),(R Z6517 u110 110),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u121 Z3040 121),(R Z6775 u110 110),(R u68 (R u65 Z65 65) 68)⟩,⟨Z894,Z4102,(R Z7444 u80 80),Z894⟩,⟨(R u65 Z1694 65),Z5332,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2319 u61 61),Z6062,(R Z2319 u61 61),(R Z2319 u61 61)⟩⟩,⟨⟨Z277,Z3388,Z6925,Z277⟩,⟨Z1088,Z4530,(R (R Z7648 u88 88) u110 110),Z1088⟩,⟨(R u53 Z1879 53),Z5499,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2560,Z6225,Z2560,Z2560⟩⟩,⟨⟨Z514,Z3594,(R Z7079 u80 80),Z514⟩,⟨Z1326,(R Z4710 u124 124),Z1326,Z1326⟩,⟨Z2024,Z5693,Z2024,Z2024⟩,⟨(R u53 Z2721 53),Z6381,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),Z3784,Z7262,(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨Z1452,(R Z5055 u124 124),Z1452,Z1452⟩,⟨Z2177,(R Z5857 u124 124),Z2177,Z2177⟩,⟨(R u64 Z2879 64),Z6557,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R u64 (R u62 Z3170 62) 64),Z6810,(R u4 Z155 4)⟩,⟨(R Z942 u23 23),Z4188,(R Z7469 u80 80),(R Z942 u23 23)⟩,⟨Z1750,Z5377,Z1750,Z1750⟩,⟨Z2412,Z6113,Z2412,Z2412⟩⟩,⟨⟨(R u4 Z340 4),Z3469,Z6948,(R u4 Z340 4)⟩,⟨(R Z1126 u88 88),Z4572,(R Z7719 u110 110),(R Z1126 u88 88)⟩,⟨Z1933,Z5537,Z1933,Z1933⟩,⟨Z2610,Z6262,Z2610,Z2610⟩⟩,⟨⟨Z546,Z3651,(R Z7154 u110 110),Z546⟩,⟨Z1349,Z4920,Z1349,Z1349⟩,⟨(R u112 Z2058 112),Z5731,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u117 Z2742 117),Z6426,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z718,Z3809,(R Z7296 u80 80),Z718⟩,⟨Z1499,Z5101,Z1499,Z1499⟩,⟨Z2210,Z5918,Z2210,Z2210⟩,⟨(R u57 Z2927 57),Z6618,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z3259 u128 128),Z6860,(R u68 Z172 68)⟩,⟨(R u4 Z980 4),Z4367,(R Z7510 u88 88),(R u4 Z980 4)⟩,⟨Z1802,Z5414,Z1802,Z1802⟩,⟨(R u112 Z2433 112),Z6150,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R u1 Z396 1),Z3500,Z6998,(R u1 Z396 1)⟩,⟨(R (R Z1207 u23 23) u32 32),Z4608,(R Z7799 u110 110),(R (R Z1207 u23 23) u32 32)⟩,⟨Z1969,Z5561,Z1969,Z1969⟩,⟨Z2649,(R Z6306 u80 80),Z2649,Z2649⟩⟩,⟨⟨(R u68 Z592 68),Z3708,(R Z7188 u80 80),(R u68 Z592 68)⟩,⟨Z1379,Z4978,Z1379,Z1379⟩,⟨(R u57 Z2093 57),Z5774,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u53 Z2761 53) 62),(R Z6473 u88 88),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨Z749,Z3868,(R Z7366 u110 110),Z749⟩,⟨Z1565,Z5156,Z1565,Z1565⟩,⟨Z2232,Z5977,Z2232,Z2232⟩,⟨(R u121 Z2944 121),Z6682,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u57 Z2949 57),(R Z6694 u110 110),(R u1 Z12 1)⟩,⟨(R Z754 u80 80),Z3877,(R Z7392 u110 110),(R Z754 u80 80)⟩,⟨(R u96 (R u87 Z1581 87) 96),Z5166,(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨Z2237,Z5989,Z2237,Z2237⟩⟩,⟨⟨(R u1 Z180 1),(R u64 (R u62 Z3266 62) 64),(R Z6878 u110 110),(R u1 Z180 1)⟩,⟨(R u4 Z989 4),Z4386,(R Z7518 u110 110),(R u4 Z989 4)⟩,⟨Z1814,Z5426,Z1814,Z1814⟩,⟨Z2438,Z6169,Z2438,Z2438⟩⟩,⟨⟨(R u65 Z422 65),Z3527,Z7007,(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),Z4620,Z7810,(R u57 Z1248 57)⟩,⟨(R Z1975 u110 110),(R Z5574 u124 124),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2665,(R Z6321 u80 80),Z2665,Z2665⟩⟩,⟨⟨Z615,Z3716,(R Z7194 u80 80),Z615⟩,⟨Z1388,Z5001,Z1388,Z1388⟩,⟨(R u121 Z2112 121),(R Z5780 u124 124),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u117 Z2783 117),(R Z6481 u88 88),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z3003 57),(R Z6749 u80 80),(R u65 Z31 65)⟩,⟨(R u65 Z845 65),Z4074,(R (R Z7428 u80 80) u88 88),(R u65 Z845 65)⟩,⟨(R u87 Z1599 87),Z5317,(R u87 Z1599 87),(R u87 Z1599 87)⟩,⟨(R u112 Z2275 112),Z6034,(R u112 Z2275 112),(R u112 Z2275 112)⟩⟩,⟨⟨Z251,Z3357,Z6909,Z251⟩,⟨(R u117 Z1059 117),(R Z4502 u124 124),(R Z7576 u88 88),(R u117 Z1059 117)⟩,⟨(R u68 Z1851 68),Z5477,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R u112 (R Z2505 u80 80) 112) u128 128),Z6202,(R (R u112 (R Z2505 u80 80) 112) u128 128),(R (R u112 (R Z2505 u80 80) 112) u128 128)⟩⟩,⟨⟨(R u78 Z472 78),Z3575,(R Z7049 u110 110),(R u78 Z472 78)⟩,⟨Z1305,Z4690,Z1305,Z1305⟩,⟨Z2008,Z5668,Z2008,Z2008⟩,⟨Z2696,(R Z6353 u88 88),Z2696,Z2696⟩⟩,⟨⟨Z641,Z3741,Z7242,Z641⟩,⟨Z1422,Z5032,Z1422,Z1422⟩,⟨Z2151,Z5823,Z2151,Z2151⟩,⟨(R u117 Z2844 117),Z6525,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3060,(R Z6785 u80 80),(R u68 (R u65 Z115 65) 68)⟩,⟨Z903,(R Z4111 u124 124),(R Z7451 u80 80),Z903⟩,⟨Z1718,Z5354,Z1718,Z1718⟩,⟨(R Z2342 u110 110),Z6081,(R Z2342 u110 110),(R Z2342 u110 110)⟩⟩,⟨⟨(R Z304 u23 23),Z3417,(R (R Z6934 u80 80) u88 88),(R Z304 u23 23)⟩,⟨Z1101,Z4540,(R Z7665 u88 88),Z1101⟩,⟨(R u117 Z1905 117),(R Z5507 u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2585,Z6241,Z2585,Z2585⟩⟩,⟨⟨Z526,Z3621,Z7088,Z526⟩,⟨Z1331,Z4719,Z1331,Z1331⟩,⟨Z2029,(R Z5702 u124 124),Z2029,Z2029⟩,⟨(R u53 Z2728 53),Z6394,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z707,Z3793,Z7270,Z707⟩,⟨(R Z1472 u61 61),(R Z5085 u124 124),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2185 u110 110),(R Z5867 u124 124),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R Z2908 u88 88),Z6581,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3211,(R Z6826 u88 88),(R u68 Z161 68)⟩,⟨(R u87 Z950 87),Z4309,(R (R Z7479 u80 80) u110 110),(R u87 Z950 87)⟩,⟨Z1762,(R Z5387 u124 124),Z1762,Z1762⟩,⟨Z2417,Z6125,Z2417,Z2417⟩⟩,⟨⟨(R u4 Z351 4),Z3475,Z6969,(R u4 Z351 4)⟩,⟨(R u87 Z1172 87),Z4586,Z7752,(R u87 Z1172 87)⟩,⟨Z1945,Z5543,Z1945,Z1945⟩,⟨Z2621,Z6273,Z2621,Z2621⟩⟩,⟨⟨(R u4 Z557 4),Z3682,(R Z7173 u80 80),(R u4 Z557 4)⟩,⟨Z1364,Z4944,Z1364,Z1364⟩,⟨Z2066,(R Z5747 u124 124),Z2066,Z2066⟩,⟨(R u117 Z2749 117),Z6442,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z724,Z3837,(R (R Z7303 u80 80) u110 110),Z724⟩,⟨(R u62 Z1518 62),Z5110,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2217,Z5954,Z2217,Z2217⟩,⟨(R u121 Z2932 121),Z6634,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u62 (R u57 Z2953 57) 62),Z6715,(R u1 Z18 1)⟩,⟨(R (R Z779 u14 14) u32 32),Z3881,(R Z7402 u80 80),(R (R Z779 u14 14) u32 32)⟩,⟨(R u96 Z1585 96),Z5178,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2241,Z6001,Z2241,Z2241⟩⟩,⟨⟨(R u65 Z206 65),Z3319,Z6887,(R u65 Z206 65)⟩,⟨(R u68 Z1006 68),(R Z4412 u124 124),(R Z7527 u110 110),(R u68 Z1006 68)⟩,⟨Z1818,Z5445,Z1818,Z1818⟩,⟨Z2442,Z6177,Z2442,Z2442⟩⟩,⟨⟨(R u65 Z430 65),Z3545,Z7017,(R u65 Z430 65)⟩,⟨(R u121 Z1270 121),Z4632,(R Z7828 u110 110),(R u121 Z1270 121)⟩,⟨Z1984,Z5580,Z1984,Z1984⟩,⟨Z2669,(R Z6329 u80 80),Z2669,Z2669⟩⟩,⟨⟨(R u78 Z627 78),Z3722,(R (R Z7198 u80 80) u110 110),(R u78 Z627 78)⟩,⟨Z1392,(R Z5009 u124 124),Z1392,Z1392⟩,⟨(R u121 Z2121 121),(R Z5787 u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2805 u126 126),Z6493,(R Z2805 u126 126),(R Z2805 u126 126)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u57 Z3013 57),Z6757,(R u4 (R u1 Z36 1) 4)⟩,⟨Z864,Z4082,(R Z7436 u80 80),Z864⟩,⟨(R (R u96 (R (R Z1656 u80 80) u88 88) 96) u128 128),Z5323,(R (R u96 (R (R Z1656 u80 80) u88 88) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u88 88) 96) u128 128)⟩,⟨Z2295,Z6045,Z2295,Z2295⟩⟩,⟨⟨(R u78 Z262 78),Z3375,Z6914,(R u78 Z262 78)⟩,⟨(R u117 Z1067 117),Z4511,Z7599,(R u117 Z1067 117)⟩,⟨(R u68 Z1859 68),Z5484,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6210,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u78 Z479 78),Z3583,(R Z7068 u80 80),(R u78 Z479 78)⟩,⟨Z1315,(R Z4697 u124 124),Z1315,Z1315⟩,⟨Z2012,Z5675,Z2012,Z2012⟩,⟨Z2705,Z6361,Z2705,Z2705⟩⟩,⟨⟨(R u78 Z683 78),Z3763,Z7246,(R u78 Z683 78)⟩,⟨(R u96 Z1431 96),(R Z5044 u124 124),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2160,(R Z5829 u124 124),Z2160,Z2160⟩,⟨(R u117 (R u87 Z2848 87) 117),Z6537,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R u64 Z3070 64),(R (R Z6789 u80 80) u110 110),(R u4 Z145 4)⟩,⟨Z914,Z4148,(R Z7459 u80 80),Z914⟩,⟨Z1729,Z5365,Z1729,Z1729⟩,⟨Z2347,Z6093,Z2347,Z2347⟩⟩,⟨⟨Z322,Z3424,(R Z6938 u80 80),Z322⟩,⟨Z1119,Z4552,(R (R Z7682 u88 88) u110 110),Z1119⟩,⟨(R u117 Z1913 117),Z5527,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2601,Z6249,Z2601,Z2601⟩⟩,⟨⟨Z535,Z3639,(R Z7112 u88 88),Z535⟩,⟨Z1337,(R Z4727 u124 124),Z1337,Z1337⟩,⟨Z2034,(R Z5714 u124 124),Z2034,Z2034⟩,⟨(R u53 Z2735 53),Z6409,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z711,Z3799,Z7275,Z711⟩,⟨Z1481,Z5091,Z1481,Z1481⟩,⟨Z2189,Z5882,Z2189,Z2189⟩,⟨(R u57 Z2916 57),Z6602,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R u64 Z3220 64),Z6834,(R u68 Z165 68)⟩,⟨Z958,Z4328,(R Z7486 u80 80),Z958⟩,⟨Z1776,Z5396,Z1776,Z1776⟩,⟨Z2421,Z6133,Z2421,Z2421⟩⟩,⟨⟨(R u68 Z367 68),Z3488,(R (R Z6978 u88 88) u110 110),(R u68 Z367 68)⟩,⟨(R (R u87 Z1177 87) u88 88),Z4592,Z7769,(R (R u87 Z1177 87) u88 88)⟩,⟨Z1950,(R Z5548 u124 124),Z1950,Z1950⟩,⟨Z2635,(R Z6293 u80 80),Z2635,Z2635⟩⟩,⟨⟨(R u4 Z564 4),Z3689,Z7179,(R u4 Z564 4)⟩,⟨Z1369,Z4962,Z1369,Z1369⟩,⟨Z2072,Z5757,Z2072,Z2072⟩,⟨(R u53 Z2754 53),(R Z6454 u88 88),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z742,Z3854,(R Z7337 u88 88),Z742⟩,⟨(R u78 Z1532 78),(R Z5135 u124 124),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2222,Z5962,Z2222,Z2222⟩,⟨(R u121 Z2937 121),Z6645,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u121 Z2980 121),Z6723,(R u65 Z23 65)⟩,⟨(R (R Z783 u32 32) u48 48),Z3885,(R Z7406 u80 80),(R (R Z783 u32 32) u48 48)⟩,⟨(R u96 Z1589 96),Z5183,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R Z2264 u48 48),(R Z6013 u110 110),(R Z2264 u48 48),(R Z2264 u48 48)⟩⟩,⟨⟨(R u65 Z213 65),Z3327,Z6901,(R u65 Z213 65)⟩,⟨(R Z1018 u88 88),Z4476,Z7540,(R Z1018 u88 88)⟩,⟨(R u4 Z1828 4),Z5458,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2446,(R Z6185 u88 88),Z2446,Z2446⟩⟩,⟨⟨Z450,Z3550,(R Z7031 u110 110),Z450⟩,⟨(R u121 Z1277 121),(R Z4640 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1996,Z5653,Z1996,Z1996⟩,⟨Z2679,(R (R Z6336 u80 80) u110 110),Z2679,Z2679⟩⟩,⟨⟨(R u78 Z632 78),Z3729,Z7206,(R u78 Z632 78)⟩,⟨Z1397,Z5017,Z1397,Z1397⟩,⟨(R u121 Z2128 121),Z5795,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2817 53),Z6506,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u121 Z3037 121),(R Z6767 u88 88),(R u68 (R u65 Z62 65) 68)⟩,⟨Z885,Z4092,(R (R Z7440 u80 80) u110 110),Z885⟩,⟨Z1680,Z5329,Z1680,Z1680⟩,⟨Z2308,(R Z6054 u88 88),Z2308,Z2308⟩⟩,⟨⟨(R u78 Z269 78),Z3382,Z6921,(R u78 Z269 78)⟩,⟨Z1081,Z4520,(R (R Z7639 u88 88) u110 110),Z1081⟩,⟨(R u68 Z1864 68),Z5495,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6218 u110 110),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z493,Z3589,(R Z7075 u80 80),Z493⟩,⟨Z1320,Z4707,Z1320,Z1320⟩,⟨Z2020,Z5683,Z2020,Z2020⟩,⟨(R Z2716 u124 124),Z6370,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z3780,Z7254,(R (R u78 Z699 78) u80 80)⟩,⟨Z1448,Z5050,Z1448,Z1448⟩,⟨Z2166,(R Z5836 u124 124),Z2166,Z2166⟩,⟨(R u64 Z2876 64),Z6545,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R u121 (R u117 Z3142 117) 121),Z6800,(R u4 Z152 4)⟩,⟨(R Z938 u23 23),(R Z4178 u124 124),(R (R Z7464 u80 80) u110 110),(R Z938 u23 23)⟩,⟨Z1744,Z5373,Z1744,Z1744⟩,⟨(R u62 Z2365 62),Z6105,(R u62 Z2365 62),(R u62 Z2365 62)⟩⟩,⟨⟨Z334,Z3430,(R Z6943 u80 80),Z334⟩,⟨(R Z1123 u88 88),Z4560,Z7706,(R Z1123 u88 88)⟩,⟨Z1924,Z5533,Z1924,Z1924⟩,⟨Z2607,Z6257,Z2607,Z2607⟩⟩,⟨⟨Z543,Z3645,Z7135,Z543⟩,⟨Z1341,Z4915,Z1341,Z1341⟩,⟨(R Z2054 u48 48),(R Z5722 u124 124),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u117 Z2739 117),Z6418,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z715,Z3805,(R Z7287 u110 110),Z715⟩,⟨Z1496,Z5097,Z1496,Z1496⟩,⟨Z2198,Z5902,Z2198,Z2198⟩,⟨(R u57 Z2921 57),(R Z6613 u110 110),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3256,Z6857,(R u68 Z169 68)⟩,⟨(R u4 Z973 4),(R Z4358 u124 124),(R Z7505 u88 88),(R u4 Z973 4)⟩,⟨Z1789,(R Z5409 u124 124),Z1789,Z1789⟩,⟨(R u112 Z2430 112),Z6142,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R u1 Z389 1),Z3495,Z6992,(R u1 Z389 1)⟩,⟨(R u87 Z1181 87),Z4602,(R Z7783 u110 110),(R u87 Z1181 87)⟩,⟨Z1962,Z5555,Z1962,Z1962⟩,⟨Z2646,(R (R Z6301 u80 80) u88 88),Z2646,Z2646⟩⟩,⟨⟨(R u68 Z581 68),Z3694,(R Z7184 u110 110),(R u68 Z581 68)⟩,⟨Z1374,Z4974,Z1374,Z1374⟩,⟨Z2083,Z5764,Z2083,Z2083⟩,⟨(R u62 (R u53 Z2758 53) 62),(R Z6465 u88 88),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨Z746,Z3861,Z7350,Z746⟩,⟨(R u96 (R u78 Z1540 78) 96),Z5147,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨Z2226,(R Z5970 u80 80),Z2226,Z2226⟩,⟨(R u121 Z2941 121),(R Z6673 u110 110),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2999,Z6728,(R u65 Z27 65)⟩,⟨(R u1 Z819 1),Z4058,(R (R Z7419 u80 80) u110 110),(R u1 Z819 1)⟩,⟨(R u87 Z1594 87),Z5189,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u112 Z2269 112),Z6022,(R u112 Z2269 112),(R u112 Z2269 112)⟩⟩,⟨⟨Z225,Z3351,(R Z6905 u88 88),Z225⟩,⟨(R u53 Z1043 53),Z4484,(R Z7548 u110 110),(R u53 Z1043 53)⟩,⟨(R u4 Z1836 4),Z5465,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R (R u112 (R Z2501 u110 110) 112) u128 128),Z6193,(R (R u112 (R Z2501 u110 110) 112) u128 128),(R (R u112 (R Z2501 u110 110) 112) u128 128)⟩⟩,⟨⟨Z464,Z3568,(R Z7041 u88 88),Z464⟩,⟨Z1288,Z4676,Z1288,Z1288⟩,⟨Z2003,Z5663,Z2003,Z2003⟩,⟨Z2689,(R Z6341 u80 80),Z2689,Z2689⟩⟩,⟨⟨Z637,Z3735,(R Z7229 u88 88),Z637⟩,⟨Z1418,Z5025,Z1418,Z1418⟩,⟨Z2141,Z5810,Z2141,Z2141⟩,⟨(R u117 Z2834 117),(R Z6518 u110 110),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R u121 Z3041 121),(R Z6779 u80 80),(R u4 (R u1 Z89 1) 4)⟩,⟨Z895,Z4104,(R Z7446 u80 80),Z895⟩,⟨(R u65 Z1698 65),Z5335,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2320 u61 61),Z6069,(R Z2320 u61 61),(R Z2320 u61 61)⟩⟩,⟨⟨Z281,Z3390,Z6926,Z281⟩,⟨Z1090,Z4533,(R Z7650 u88 88),Z1090⟩,⟨(R u53 Z1885 53),(R Z5500 u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2573,Z6226,Z2573,Z2573⟩⟩,⟨⟨Z515,Z3595,(R Z7080 u80 80),Z515⟩,⟨Z1327,(R Z4711 u124 124),Z1327,Z1327⟩,⟨Z2025,(R Z5695 u124 124),Z2025,Z2025⟩,⟨(R u53 Z2722 53),Z6382,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z3786,Z7263,(R (R u78 Z703 78) u110 110)⟩,⟨Z1455,Z5076,Z1455,Z1455⟩,⟨Z2178,Z5859,Z2178,Z2178⟩,⟨Z2891,Z6561,Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R u64 (R u62 Z3171 62) 64),Z6812,(R u4 Z156 4)⟩,⟨(R Z943 u23 23),Z4270,(R (R Z7470 u80 80) u110 110),(R Z943 u23 23)⟩,⟨Z1752,Z5378,Z1752,Z1752⟩,⟨Z2413,Z6114,Z2413,Z2413⟩⟩,⟨⟨(R u4 Z341 4),Z3470,Z6950,(R u4 Z341 4)⟩,⟨Z1127,Z4576,(R Z7727 u110 110),Z1127⟩,⟨Z1935,Z5538,Z1935,Z1935⟩,⟨Z2611,Z6265,Z2611,Z2611⟩⟩,⟨⟨(R u4 Z548 4),Z3671,Z7156,(R u4 Z548 4)⟩,⟨Z1355,Z4937,Z1355,Z1355⟩,⟨Z2059,(R Z5740 u124 124),Z2059,Z2059⟩,⟨(R u117 Z2744 117),Z6429,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z719,Z3823,(R Z7298 u80 80),Z719⟩,⟨Z1500,Z5105,Z1500,Z1500⟩,⟨Z2212,Z5922,Z2212,Z2212⟩,⟨(R u57 Z2928 57),Z6621,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z3260 u128 128),(R Z6865 u110 110),(R u68 Z173 68)⟩,⟨(R u4 Z982 4),Z4368,Z7514,(R u4 Z982 4)⟩,⟨Z1803,(R Z5416 u124 124),Z1803,Z1803⟩,⟨(R u112 Z2434 112),(R Z6154 u110 110),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R u1 Z398 1),Z3501,Z6999,(R u1 Z398 1)⟩,⟨(R Z1208 u32 32),(R Z4609 u124 124),Z7801,(R Z1208 u32 32)⟩,⟨(R Z1971 u110 110),Z5562,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2660,(R Z6309 u80 80),Z2660,Z2660⟩⟩,⟨⟨(R Z595 u80 80),Z3710,(R (R Z7190 u80 80) u88 88),(R Z595 u80 80)⟩,⟨Z1381,Z4992,Z1381,Z1381⟩,⟨(R u57 Z2095 57),Z5775,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u53 Z2762 53) 62),(R Z6474 u88 88),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨Z750,Z3873,Z7367,Z750⟩,⟨Z1566,Z5157,Z1566,Z1566⟩,⟨Z2233,(R Z5981 u88 88),Z2233,Z2233⟩,⟨(R u121 Z2945 121),(R Z6689 u110 110),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39447 ok39447)
