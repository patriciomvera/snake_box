import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s23294 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 8925921308) (lf 155655) (lf 155655)) (node (lf 3288670247) (lf 123151745204276) (lf 3288670247) (lf 3288670247)) (node (lf 13893198023) (lf 1044959917650018318) (lf 13893198023) (lf 13893198023)) (node (lf 9445818464107210014896) (lf 7674737344151785357360) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10403045515) (lf 14362001415) (lf 10403045515) (lf 10403045515)) (node (lf 105015240155303) (lf 1135039055815114806) (lf 105015240155303) (lf 105015240155303)) (node (lf 103971162662587912732344344) (lf 1022425978070679588) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 141303956054201)) (node (node (lf 83418980732527781374738436) (lf 11543085084) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 94905178115550791936065562) (lf 138553766936676) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6510223393) (lf 140753059471464) (lf 6510223393) (lf 6510223393)) (lf 3211535)) (node (node (lf 2214830093) (lf 1035947767908483100) (lf 2214830093) (lf 2214830093)) (node (lf 7896134315035445444742) (lf 1080990361923141716) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958125) (lf 1153018271562596372) (lf 1958125) (lf 1958125)) (lf 3440975))) (node (node (node (lf 1597587) (lf 138547391594524) (lf 1597587) (lf 1597587)) (node (lf 12416589993) (lf 963882476215304244) (lf 12416589993) (lf 12416589993)) (node (lf 132505178579145) (lf 1022431474555158548) (lf 132505178579145) (lf 132505178579145)) (node (lf 2007219) (lf 8560226107782356140102) (lf 2007219) (lf 2007219))) (node (node (lf 43433863553039) (lf 112159112200268) (lf 43433863553039) (lf 43433863553039)) (node (lf 132503030849709) (lf 125358016593996) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107521051) (lf 1022420481317765168) (lf 6107521051) (lf 6107521051)) (lf 141304224719037)) (node (node (lf 3825410071) (lf 442396) (lf 3825410071) (lf 3825410071)) (node (lf 68723570860061) (lf 1008918473160163404) (lf 68723570860061) (lf 68723570860061)) (node (lf 843875) (lf 7674539165976971395084) (lf 843875) (lf 843875)) (lf 3211553)) (node (node (lf 12819062935) (lf 1117019159478976540) (lf 12819062935) (lf 12819062935)) (node (lf 13490512069) (lf 8855446081551400173658) (lf 13490512069) (lf 13490512069)) (node (lf 7584194637) (lf 1153049057888632852) (lf 7584194637) (lf 7584194637)) (lf 3490139))) (node (node (node (lf 1237127) (lf 1144009971924451374) (lf 1237127) (lf 1237127)) (node (lf 26941055131685) (lf 1117018059967332404) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569923) (lf 140752723296278) (lf 14698569923) (lf 14698569923)) (lf 8389566517)) (node (node (lf 5436088337) (lf 125353251864660) (lf 5436088337) (lf 5436088337)) (node (lf 31339638579237) (lf 14362001492) (lf 31339638579237) (lf 31339638579237)) (node (lf 8389402709) (lf 972878681226281016) (lf 8389402709) (lf 8389402709)) (lf 17114718399)) (node (node (lf 14563942553) (lf 927853678659469340) (lf 14563942553) (lf 14563942553)) (node (lf 12819325103) (lf 8855473095452583051340) (lf 12819325103) (lf 12819325103)) (node (lf 108203214782563847118798886) (lf 1153029266142167052) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178801)) (node (node (lf 10625756950164750401552) (lf 125355869110316) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 13758980291) (lf 124805576613924) (lf 13758980291) (lf 13758980291)) (node (lf 7584211047) (lf 7305703374689027883040) (lf 7584211047) (lf 7584211047)) (lf 3441009))) (node (node (node (lf 1646725) (lf 119855693643830) (lf 1646725) (lf 1646725)) (node (lf 130304812884109) (lf 16107044918) (lf 130304812884109) (lf 130304812884109)) (node (lf 48934106488855) (lf 1022413883174158368) (lf 48934106488855) (lf 48934106488855)) (lf 16712130791)) (node (node (lf 3422724115) (lf 1035951068658057312) (lf 3422724115) (lf 3422724115)) (node (lf 31339772813337) (lf 123159932829786) (lf 31339772813337) (lf 31339772813337)) (node (lf 17114603727) (lf 1044959920871243838) (lf 17114603727) (lf 17114603727)) (lf 3162371)) (node (node (lf 120409073868939) (lf 123151745450012) (lf 120409073868939) (lf 120409073868939)) (node (lf 55531042086981) (lf 1135024762163740756) (lf 55531042086981) (lf 55531042086981)) (node (lf 136905372803273) (lf 6789095454835348815892) (lf 136905372803273) (lf 136905372803273)) (lf 3391803)) (node (node (lf 1026913085091496068) (lf 119858445107246) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 114912724033677) (lf 1022431474018287628) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718383) (lf 8560081973902582349860) (lf 17114718383) (lf 17114718383)) (lf 3391869)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112159112134684) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825541157) (lf 13825065012) (lf 3825541157) (lf 3825541157)) (node (lf 1712209) (lf 1022405086275698708) (lf 1712209) (lf 1712209)) (node (lf 9445818463007429755056) (lf 1153024871048380472) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1155085) (lf 15033171975) (lf 1155085) (lf 1155085)) (node (lf 7010555477762724118670) (lf 123157785346106) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 136904298930391) (lf 140752723410980) (lf 136904298930391) (lf 136904298930391)) (lf 9445854497302812229816)) (node (node (lf 10000416900) (lf 102258474123292) (lf 10000416900) (lf 10000416900)) (node (lf 103916399583387) (lf 138553901154406) (lf 103916399583387) (lf 103916399583387)) (node (lf 17248821465) (lf 5903624713299868942348) (lf 17248821465) (lf 17248821465)) (lf 3227925)) (node (node (lf 4093878293) (lf 1026943867054456860) (lf 4093878293) (lf 4093878293)) (node (lf 1646665) (lf 1117024657037197396) (lf 1646665) (lf 1646665)) (node (lf 1941675) (lf 7674674278363839266836) (lf 1941675) (lf 1941675)) (lf 3424597))) (node (node (node (lf 172037) (lf 1080958476085460999) (lf 172037) (lf 172037)) (node (lf 3154485291) (lf 117653516222516) (lf 3154485291) (lf 3154485291)) (node (lf 132506252353681) (lf 1022401787874983958) (lf 132506252353681) (lf 132506252353681)) (lf 2056419)) (node (node (lf 11745222795) (lf 1035940073407561804) (lf 11745222795) (lf 11745222795)) (node (lf 797232803100295312) (lf 138552156323916) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1126020317460381850) (lf 1022431476434206768) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 1153060609606975676)) (node (node (lf 5972893717) (lf 13690830876) (lf 5972893717) (lf 5972893717)) (node (lf 68723570745373) (lf 1135019264605585484) (lf 68723570745373) (lf 68723570745373)) (node (lf 1859779) (lf 6936696424625011425292) (lf 1859779) (lf 1859779)) (lf 3195173)) (node (node (lf 1564827) (lf 1135039055815114780) (lf 1564827) (lf 1564827)) (node (lf 14027399365) (lf 9298185953719744233562) (lf 14027399365) (lf 14027399365)) (node (lf 8389500973) (lf 8560009908611962896406) (lf 8389500973) (lf 8389500973)) (lf 3375461))) (node (node (node (lf 204817) (lf 8926167092) (lf 204817) (lf 204817)) (node (lf 97318390292621) (lf 1135033558256894004) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933972369477) (lf 1022413882771505178) (lf 48933972369477) (lf 48933972369477)) (lf 16712114405)) (node (node (lf 11879456911) (lf 136348368306260) (lf 11879456911) (lf 11879456911)) (node (lf 33538661720085) (lf 15435874388) (lf 33538661720085) (lf 33538661720085)) (node (lf 8389402653) (lf 140752723574840) (lf 8389402653) (lf 8389402653)) (lf 141304359002337)) (node (node (lf 32437539397643) (lf 1026932871938015260) (lf 32437539397643) (lf 32437539397643)) (node (lf 139650796044462) (lf 8412679181188222074958) (lf 139650796044462) (lf 139650796044462)) (node (lf 9076870068535266394278) (lf 7305586271203111387150) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3309873)) (node (node (lf 12013838499) (lf 138550008840236) (lf 12013838499) (lf 12013838499)) (node (lf 14698504387) (lf 1022395190134030348) (lf 14698504387) (lf 14698504387)) (node (lf 8523735143) (lf 1153018272367902752) (lf 8523735143) (lf 8523735143)) (lf 3391859))) (node (node (node (lf 1384601) (lf 131950321729590) (lf 1384601) (lf 1384601)) (node (lf 8707709976289488486540) (lf 123151745450038) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119311441748119) (lf 1022424878290599968) (lf 119311441748119) (lf 119311441748119)) (lf 1144050661371723990)) (node (node (lf 10403094675) (lf 1035953267681312868) (lf 10403094675) (lf 10403094675)) (node (lf 11511308765289750265880) (lf 136354072559706) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 17114554583) (lf 1044959921273897028) (lf 17114554583) (lf 17114554583)) (lf 3514795)) (node (node (lf 33537319477275) (lf 136347495596060) (lf 33537319477275) (lf 33537319477275)) (node (lf 125907840344261) (lf 1035947767908483156) (lf 125907840344261) (lf 125907840344261)) (node (lf 8855486620552901755048) (lf 1153006176934510612) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3309887)) (node (node (lf 56628540203047) (lf 136351119769646) (lf 56628540203047) (lf 56628540203047)) (node (lf 8707800064226900869260) (lf 1022398488803180558) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577312605488510992464) (lf 8560118002699601379364) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3539325)))) (node (node (node (node (lf 1597573) (lf 117656670355484) (lf 1597573) (lf 1597573)) (node (lf 7046897705) (lf 15033172020) (lf 7046897705) (lf 7046897705)) (node (lf 62127843434513) (lf 828743701940862996) (lf 62127843434513) (lf 62127843434513)) (node (lf 974947) (lf 1153025970828460092) (lf 974947) (lf 974947))) (node (node (lf 81000834017453136398098436) (lf 16107217008) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8781505959783715618958) (lf 139650460008506) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 136904298930329) (lf 1022421580158320678) (lf 136904298930329) (lf 136904298930329)) (lf 1007707)) (node (node (lf 10256777027746147745798) (lf 117653515960348) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9224218816401005428890) (lf 139654083887216) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17248821409) (lf 7010429357724455305228) (lf 17248821409) (lf 17248821409)) (lf 3162391)) (node (node (lf 1319067) (lf 1135030259721961500) (lf 1319067) (lf 1319067)) (node (lf 7047028807) (lf 9298167937122211463254) (lf 7047028807) (lf 7047028807)) (node (lf 1958059) (lf 7674692292762348781588) (lf 1958059) (lf 1958059)) (lf 3178841))) (node (node (node (lf 1220741) (lf 11677319173) (lf 1220741) (lf 1220741)) (node (lf 3959775243) (lf 139646433132596) (lf 3959775243) (lf 3959775243)) (node (lf 8855446076609906966672) (lf 1022413882503069718) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 9224480056518695862450)) (node (node (lf 1140973581) (lf 113258623828046) (lf 1140973581) (lf 1140973581)) (node (lf 1080961229026295952) (lf 119860592590926) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 6510305309) (lf 140754334122032) (lf 6510305309) (lf 6510305309)) (lf 14093884496544902529086)) (node (node (lf 10268893333) (lf 14630469660) (lf 10268893333) (lf 10268893333)) (node (lf 138551150198956) (lf 9298140910026889052236) (lf 138551150198956) (lf 138551150198956)) (node (lf 107598678076773038304280612) (lf 1153009474932572172) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3211559)) (node (node (lf 1564815) (lf 11543150636) (lf 1564815) (lf 1564815)) (node (lf 15638077641) (lf 8855464099248444571744) (lf 15638077641) (lf 15638077641)) (node (lf 16175177901) (lf 6493974574551758274586) (lf 16175177901) (lf 16175177901)) (lf 3424615))) (node (node (node (lf 79791760605869320014184452) (lf 139646432870405) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 103915728511141) (lf 1135009369000722486) (lf 103915728511141) (lf 103915728511141)) (node (lf 46734814781461) (lf 1022424877887946778) (lf 46734814781461) (lf 46734814781461)) (lf 8121147479)) (node (node (lf 14026940557) (lf 1008923973335646294) (lf 14026940557) (lf 14026940557)) (node (lf 34638441930791) (lf 17046683732) (lf 34638441930791) (lf 34638441930791)) (node (lf 8389238813) (lf 1022431477239513148) (lf 8389238813) (lf 8389238813)) (lf 141304224751857)) (node (node (lf 10404369013426366930962) (lf 113255335444508) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 13356277955) (lf 8412724217184495861838) (lf 13356277955) (lf 13356277955)) (node (lf 66527500755045) (lf 7674638246268285353998) (lf 66527500755045) (lf 66527500755045)) (lf 3522869)) (node (node (lf 55528894275619) (lf 95663149187118) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535388921869) (lf 1022405085738827788) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523735087) (lf 7674728328156437577760) (lf 8523735087) (lf 8523735087)) (lf 3375481))) (node (node (node (lf 1138699) (lf 12483338298) (lf 1138699) (lf 1138699)) (node (lf 26941189349415) (lf 1008923970718318646) (lf 26941189349415) (lf 26941189349415)) (node (lf 119311441649815) (lf 1044959918857977888) (lf 119311441649815) (lf 119311441649815)) (lf 13872496543863466164280)) (node (node (lf 12013723795) (lf 1135033558861054054) (lf 12013723795) (lf 12013723795)) (node (lf 16644513944) (lf 126458870415456) (lf 16644513944) (lf 16644513944)) (node (lf 2089179) (lf 1044959921408114758) (lf 2089179) (lf 2089179)) (lf 3227913)) (node (node (lf 1946378261) (lf 1008923970718318620) (lf 1946378261) (lf 1946378261)) (node (lf 1026932878448541828) (lf 1035951066443415636) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 909421) (lf 7010483405318030360596) (lf 909421) (lf 909421)) (lf 3178821)) (node (node (lf 127005338427555) (lf 1144009971320127534) (lf 127005338427555) (lf 127005338427555)) (node (lf 1695823) (lf 1022408384407977998) (lf 1695823) (lf 1695823)) (node (lf 132507191877809) (lf 1153029267752779812) (lf 132507191877809) (lf 132507191877809)) (lf 3441023)))) (node (node (node (node (lf 1204363) (lf 125353386082332) (lf 1204363) (lf 1204363)) (node (lf 15637749927) (lf 16643981364) (lf 15637749927) (lf 15637749927)) (node (lf 101553901350691461164236816) (lf 1022421578950361108) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 111830139851395718072385586) (lf 7674737355146901635140) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 918813498284261508) (lf 16912523388) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11215841098488869093392) (lf 13690896460) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1117012018962432152) (lf 1022435873809694758) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 2056411)) (node (node (lf 963853893275631750) (lf 126450682724380) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 33539064504349) (lf 8412643151291691417676) (lf 33539064504349) (lf 33539064504349)) (node (lf 141302345375905) (lf 5903651734897633214476) (lf 141302345375905) (lf 141302345375905)) (lf 3293463)) (node (node (lf 12819112079) (lf 1117018059967332380) (lf 12819112079) (lf 12819112079)) (node (lf 5973352521) (lf 9298185951520720978006) (lf 5973352521) (lf 5973352521)) (node (lf 1663147) (lf 7969876226739257507860) (lf 1663147) (lf 1663147)) (lf 3342681))) (node (node (node (lf 188423) (lf 95666437783598) (lf 188423) (lf 188423)) (node (lf 12550791339) (lf 1135026961187029044) (lf 12550791339) (lf 12550791339)) (node (lf 5839167571) (lf 1022425977131155478) (lf 5839167571) (lf 5839167571)) (lf 8121131093)) (node (node (lf 2214731789) (lf 1144027564110495822) (lf 2214731789) (lf 2214731789)) (node (lf 3959873587) (lf 131955220676686) (lf 3959873587) (lf 3959873587)) (node (lf 8389353549) (lf 882806688678707256) (lf 8389353549) (lf 8389353549)) (lf 141304358953151)) (node (node (lf 10805780629) (lf 16107044892) (lf 10805780629) (lf 10805780629)) (node (lf 69823216705591) (lf 9298167931624653324364) (lf 69823216705591) (lf 69823216705591)) (node (lf 8707908163813707907236) (lf 1153018271025725452) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3375405)) (node (node (lf 10625756950164750401552) (lf 112161729380396) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 6107537483) (lf 9372081019704308629600) (lf 6107537483) (lf 6107537483)) (node (lf 16980484301) (lf 8560009910810986151962) (lf 16980484301) (lf 16980484301)) (lf 3457387))) (node (node (node (lf 1646727) (lf 1105974) (lf 1646727) (lf 1646727)) (node (lf 130304007577741) (lf 14630469686) (lf 130304007577741) (lf 130304007577741)) (node (lf 5704818709) (lf 1044959918455324698) (lf 5704818709) (lf 5704818709)) (lf 8523800631)) (node (node (lf 7674638256168252850316) (lf 1080983766262743130) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 93696104730989123407855654) (lf 126458199326806) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1843419) (lf 1022425979815510078) (lf 1843419) (lf 1843419)) (lf 1157564759124410592)) (node (node (lf 12550627467) (lf 1080977167783411740) (lf 12550627467) (lf 12550627467)) (node (lf 14161600707) (lf 1026938369496236116) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642341) (lf 5903633724897170210836) (lf 66528037642341) (lf 66528037642341)) (lf 3227961)) (node (node (lf 88255274414891845003001860) (lf 112161863598126) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5436448781) (lf 828739303894351884) (lf 5436448781) (lf 5436448781)) (node (lf 16175194319) (lf 1153049058693939232) (lf 16175194319) (lf 16175194319)) (lf 3539321))) (node (node (node (lf 9597722763) (lf 688133) (lf 9597722763) (lf 9597722763)) (node (lf 34637904994319) (lf 1144037459110920246) (lf 34637904994319) (lf 34637904994319)) (node (lf 53332287348821) (lf 1022418281489170468) (lf 53332287348821) (lf 53332287348821)) (lf 141303956283609)) (node (node (lf 7748434236364146507923) (lf 1144046255673950320) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638710399003) (lf 139653010145376) (lf 34638710399003) (lf 34638710399003)) (node (lf 1144037465285902542) (lf 140752723771472) (lf 1144037465285902542) (lf 1144037465285902542)) (lf 3195149)) (node (node (lf 18143888187405) (lf 1117010363385823260) (lf 18143888187405) (lf 18143888187405)) (node (lf 56630151012419) (lf 1080989262411497556) (lf 56630151012419) (lf 56630151012419)) (node (lf 909355) (lf 7231862348601457147924) (lf 909355) (lf 909355)) (lf 3162439)) (node (node (lf 1035923583082487942) (lf 102258474139700) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12322920481182758551566) (lf 1022424877082640398) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 141303419314353) (lf 7231952435987167510576) (lf 141303419314353) (lf 141303419314353)) (lf 95666437472284))))) (node (node (node (node (node (lf 155659) (lf 229381) (lf 155659) (lf 155659)) (node (lf 3825541159) (lf 126450682740788) (lf 3825541159) (lf 3825541159)) (node (lf 13893197967) (lf 140752723230734) (lf 13893197967) (lf 13893197967)) (node (lf 8892402629997261095088) (lf 8560226095687728234544) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 11476885643) (lf 14630821978) (lf 11476885643) (lf 11476885643)) (node (lf 97318524477583) (lf 12482936890) (lf 97318524477583) (lf 97318524477583)) (node (lf 103972048106303450790821912) (lf 1022431475628900388) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 136904835801273)) (node (node (lf 83418980840616371656237060) (lf 1080958476085461020) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 94905178124557991190806554) (lf 139653278580836) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332287299617) (lf 5460875833932270125068) (lf 53332287299617) (lf 53332287299617)) (lf 3244303)) (node (node (lf 4093911069) (lf 1080983764853276700) (lf 4093911069) (lf 4093911069)) (node (lf 8486430125394151096454) (lf 1117019159478976596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941731) (lf 6936804515414115024916) (lf 1941731) (lf 1941731)) (lf 3457359))) (node (node (node (lf 1597603) (lf 139646903238684) (lf 1597603) (lf 1597603)) (node (lf 15637815465) (lf 1008918473160097844) (lf 15637815465) (lf 15637815465)) (node (lf 132506252353741) (lf 1022435872601735188) (lf 132506252353741) (lf 132506252353741)) (lf 2023651)) (node (node (lf 9961448974183116652550) (lf 963882479369502796) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 132503030849681) (lf 126457528238156) (lf 132503030849681) (lf 132503030849681)) (node (lf 12765696388194831515674) (lf 1022421580829409328) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 141304224653501)) (node (node (lf 5972893719) (lf 12482723868) (lf 5972893719) (lf 5972893719)) (node (lf 33538661785629) (lf 1026932871938080844) (lf 33538661785629) (lf 33538661785629)) (node (lf 811075) (lf 8559982881516640485388) (lf 811075) (lf 811075)) (lf 3244321)) (node (node (lf 1269911) (lf 1135033558256893980) (lf 1269911) (lf 1269911)) (node (lf 14027399367) (lf 9298167939321234718810) (lf 14027399367) (lf 14027399367)) (node (lf 7584194605) (lf 6493974572352735019030) (lf 7584194605) (lf 7584194605)) (lf 3539291))) (node (node (node (lf 1368199) (lf 8925921332) (lf 1368199) (lf 1368199)) (node (lf 26941055082509) (lf 1144039658134208564) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569875) (lf 1022405086678351898) (lf 14698569875) (lf 14698569875)) (lf 7852564533)) (node (node (lf 5436219409) (lf 125351037140999) (lf 5436219409) (lf 5436219409)) (node (lf 33538930286629) (lf 14630469716) (lf 33538930286629) (lf 33538930286629)) (node (lf 6510256157) (lf 1022435875017654328) (lf 6510256157) (lf 6510256157)) (lf 9445881521099734106302)) (node (node (lf 14564139161) (lf 112155823800348) (lf 14564139161) (lf 14564139161)) (node (lf 140200551866543) (lf 9150621000632472748108) (lf 140200551866543) (lf 140200551866543)) (node (lf 108203214782563297027211302) (lf 1153035863212032012) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3211569)) (node (node (lf 123156108083344) (lf 126455380754476) (lf 123156108083344) (lf 123156108083344)) (node (lf 14698520779) (lf 124805710831654) (lf 14698520779) (lf 14698520779)) (node (lf 8523751535) (lf 7674638256163890004000) (lf 8523751535) (lf 8523751535)) (lf 3457393))) (node (node (node (lf 1253521) (lf 123154362794038) (lf 1253521) (lf 1253521)) (node (lf 6936768500368374268044) (lf 16643981366) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12618104419557713788998) (lf 1022418281220735008) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 16712130775)) (node (node (lf 5570207763) (lf 1080987064797626464) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136309) (lf 125358956118106) (lf 66524279136309) (lf 66524279136309)) (node (lf 1843407) (lf 1022425980218163268) (lf 1843407) (lf 1843407)) (lf 3195139)) (node (node (lf 981886983751221386) (lf 125351037141020) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 97926090784102505085681668) (lf 1144031961552699476) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 136905372803241) (lf 6936669407425293664276) (lf 136905372803241) (lf 136905372803241)) (lf 3440955)) (node (node (lf 1026915284114751620) (lf 123156980039726) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130306155323533) (lf 1022435872064864268) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040714415) (lf 1153018272636338212) (lf 16040714415) (lf 16040714415)) (lf 3416479)))) (node (node (node (node (lf 1138821) (lf 112159246352412) (lf 1138821) (lf 1138821)) (node (lf 7046766629) (lf 688180) (lf 7046766629) (lf 7046766629)) (node (lf 53331750412365) (lf 1022407285298987028) (lf 53331750412365) (lf 53331750412365)) (node (lf 974965) (lf 7969849224932702535736) (lf 974965) (lf 974965))) (node (node (lf 42334217805837) (lf 15033491552) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781505959783715651750) (lf 126456320278586) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 136903762043081) (lf 1022413883576811558) (lf 136903762043081) (lf 136903762043081)) (lf 9187586568371679461560)) (node (node (lf 10201768068) (lf 426012) (lf 10201768068) (lf 10201768068)) (node (lf 9224227824150620029098) (lf 139653412798566) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101272225) (lf 6493920523659648335884) (lf 15101272225) (lf 15101272225)) (lf 3277077)) (node (node (lf 4093878285) (lf 1035951066443415580) (lf 4093878285) (lf 4093878285)) (node (lf 4899528773) (lf 1144050653250650196) (lf 4899528773) (lf 4899528773)) (node (lf 1958115) (lf 7969822183543728963604) (lf 1958115) (lf 1958115)) (lf 3408215))) (node (node (node (lf 303109) (lf 1144008872278605868) (lf 303109) (lf 303109)) (node (lf 3959791659) (lf 125351037141044) (lf 3959791659) (lf 3959791659)) (node (lf 8855446076609906966728) (lf 1022405086409916438) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 1859795)) (node (node (lf 13892968591) (lf 1080976069681348684) (lf 13892968591) (lf 13892968591)) (node (lf 1080961229026328744) (lf 139651667968076) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 6510305365) (lf 1022435874480783408) (lf 6510305365) (lf 6510305365)) (lf 1153060609606910140)) (node (node (lf 3825475609) (lf 13825064988) (lf 3825475609) (lf 3825475609)) (node (lf 139100906021037) (lf 8486466156383682871372) (lf 139100906021037) (lf 139100906021037)) (node (lf 1859747) (lf 7010483400919983849484) (lf 1859747) (lf 1859747)) (lf 3260709)) (node (node (lf 12819030159) (lf 1135043453861691420) (lf 12819030159) (lf 12819030159)) (node (lf 14564270277) (lf 9298194960918998990938) (lf 14564270277) (lf 14564270277)) (node (lf 16175177957) (lf 1153018271696814102) (lf 16175177957) (lf 16175177957)) (lf 3391845))) (node (node (node (lf 335889) (lf 119855693643828) (lf 335889) (lf 335889)) (node (lf 103915460059301) (lf 1144040757645852724) (lf 103915460059301) (lf 103915460059301)) (node (lf 48933972369429) (lf 1022418280818081818) (lf 48933972369429) (lf 48933972369429)) (lf 16980549861)) (node (node (lf 14026940559) (lf 138547391594580) (lf 14026940559) (lf 14026940559)) (node (lf 93091568025198314593337380) (lf 16107044948) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8389304397) (lf 1022421581634715708) (lf 8389304397) (lf 8389304397)) (lf 141304358969585)) (node (node (lf 50031738724379) (lf 1035940071326973980) (lf 50031738724379) (lf 50031738724379)) (node (lf 4765294659) (lf 8486466157483194499150) (lf 4765294659) (lf 4765294659)) (node (lf 9076870067985174806694) (lf 7674521152677973508110) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375413)) (node (node (lf 12013854883) (lf 139649520484396) (lf 12013854883) (lf 12013854883)) (node (lf 14698504331) (lf 1022398488668962828) (lf 14698504331) (lf 14698504331)) (node (lf 7449927759) (lf 8560118000500578123808) (lf 7449927759) (lf 7449927759)) (lf 3424627))) (node (node (node (lf 1646745) (lf 138547391594550) (lf 1646745) (lf 1646745)) (node (lf 8707709974640019669132) (lf 125351037141046) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14564384967) (lf 1022425977802244128) (lf 14564384967) (lf 14564384967)) (lf 2039929)) (node (node (lf 12013707411) (lf 1135032459349426276) (lf 12013707411) (lf 12013707411)) (node (lf 11511308765289616048152) (lf 138553095848026) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1794263) (lf 140752723673156) (lf 1794263) (lf 1794263)) (lf 3383707)) (node (node (lf 2214830107) (lf 138546787287068) (lf 2214830107) (lf 2214830107)) (node (lf 918844288368394372) (lf 1117012562409111636) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9150634525732254580904) (lf 6493974571253223391252) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3350935)) (node (node (lf 88858040197222780681601030) (lf 139649654702126) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1062963875027697804) (lf 1022399588314824718) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 13577312605488510992432) (lf 7674692301558441803812) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3359103)))) (node (node (node (node (lf 1138823) (lf 117656804573212) (lf 1138823) (lf 1138823)) (node (lf 11342766245) (lf 15301640244) (lf 11342766245) (lf 11342766245)) (node (lf 62128917192781) (lf 1022418280415428628) (lf 62128917192781) (lf 62128917192781)) (node (lf 974899) (lf 7969876248729490063420) (lf 974899) (lf 974899))) (node (node (lf 112711552835723) (lf 16107044871) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781505959233624260750) (lf 1008908577555513402) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1117015867454570696) (lf 1022424878693253158) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 1007675)) (node (node (lf 84023517546404981246148614) (lf 119852807651356) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9224227823600260169882) (lf 139654620758136) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 141302345441489) (lf 7674512144379207122956) (lf 141302345441489) (lf 141302345441489)) (lf 3211543)) (node (node (lf 10805764239) (lf 1144037459110920220) (lf 10805764239) (lf 10805764239)) (node (lf 5436416069) (lf 9371954913417183887446) (lf 5436416069) (lf 5436416069)) (node (lf 1859787) (lf 7969840197942238478356) (lf 1859787) (lf 1859787)) (lf 3211609))) (node (node (node (lf 1351813) (lf 11678031918) (lf 1351813) (lf 1351813)) (node (lf 11745468587) (lf 981902372551442484) (lf 11745468587) (lf 11745468587)) (node (lf 8855446076609906933904) (lf 1022418280549646358) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 2007157)) (node (node (lf 2214731791) (lf 963883579015348302) (lf 2214731791) (lf 2214731791)) (node (lf 1080961228892078224) (lf 123159127523406) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 6107603021) (lf 1022420481854636088) (lf 6107603021) (lf 6107603021)) (lf 1720444884832141374)) (node (node (lf 10805780631) (lf 15033171996) (lf 10805780631) (lf 10805780631)) (node (lf 16912982188) (lf 8412724216084984234060) (lf 16912982188) (lf 16912982188)) (node (lf 107598678076771388835266596) (lf 6493992581253686394892) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3227943)) (node (node (lf 855771900466610318) (lf 94563637559340) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 15638143177) (lf 9298185957018279116896) (lf 15638143177) (lf 15638143177)) (node (lf 16980484325) (lf 6789122479731647971354) (lf 16980484325) (lf 16980484325)) (lf 3457383))) (node (node (node (lf 1187975) (lf 139646903238708) (lf 1187975) (lf 1187975)) (node (lf 97318390243469) (lf 13825065014) (lf 97318390243469) (lf 97318390243469)) (node (lf 5973385285) (lf 1022425977399590938) (lf 5973385285) (lf 5973385285)) (lf 8121147447)) (node (node (lf 11879587985) (lf 1135024762163740677) (lf 11879587985) (lf 11879587985)) (node (lf 34638441930775) (lf 119861129461846) (lf 34638441930775) (lf 34638441930775)) (node (lf 15101288663) (lf 1022435875286089788) (lf 15101288663) (lf 15101288663)) (lf 141304224751841)) (node (node (lf 10404369013426366930954) (lf 1008919572671741980) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 13624713411) (lf 8855446074954330406990) (lf 13624713411) (lf 13624713411)) (node (lf 57731273498697) (lf 7674674275065304383502) (lf 57731273498697) (lf 57731273498697)) (lf 3359031)) (node (node (lf 55528894341157) (lf 11677384750) (lf 55528894341157) (lf 55528894341157)) (node (lf 42336231399437) (lf 1022407284762116108) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449731119) (lf 8560172043696106668064) (lf 7449731119) (lf 7449731119)) (lf 3408249))) (node (node (node (lf 1006739467) (lf 1080966174076698682) (lf 1006739467) (lf 1006739467)) (node (lf 34637904994343) (lf 1117010363385823286) (lf 34637904994343) (lf 34637904994343)) (node (lf 14430036119) (lf 140752723378208) (lf 14430036119) (lf 14430036119)) (lf 13872496543863466033208)) (node (node (lf 14161207443) (lf 1135033558995271782) (lf 14161207443) (lf 14161207443)) (node (lf 136351858360472) (lf 131956428636256) (lf 136351858360472) (lf 136351858360472)) (node (lf 1761487) (lf 140752723689542) (lf 1761487) (lf 1761487)) (lf 3260681)) (node (node (lf 33537051025421) (lf 1026938369496236060) (lf 33537051025421) (lf 33537051025421)) (node (lf 1026932878649892996) (lf 1135030259721961556) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 892971) (lf 7674566191972782178324) (lf 892971) (lf 892971)) (lf 3195205)) (node (node (lf 783718705347707014) (lf 8265123225404600696878) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 44535523106831) (lf 1022413881966198798) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507057856689) (lf 6789194543922755797030) (lf 132507057856689) (lf 132507057856689)) (lf 3473791)))) (node (node (node (node (lf 1335435) (lf 126452897726492) (lf 1335435) (lf 1335435)) (node (lf 11879653541) (lf 16912449588) (lf 11879653541) (lf 11879653541)) (node (lf 123709085573325) (lf 1022424877485293588) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023669) (lf 8560226106682844512324) (lf 2023669) (lf 2023669))) (node (node (lf 918828891447050372) (lf 17046741118) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 91882494582086001678942224) (lf 117661435084876) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9150593986187843141784) (lf 1044959919260631078) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 2056379)) (node (node (lf 1253401) (lf 136347495333916) (lf 1253401) (lf 1253401)) (node (lf 68723570860085) (lf 9298086866831360507980) (lf 68723570860085) (lf 68723570860085)) (node (lf 1153045214162190496) (lf 6493947545257412608012) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3326231)) (node (node (lf 1319055) (lf 1135032458745249820) (lf 1319055) (lf 1319055)) (node (lf 7047094345) (lf 9298194958719975735382) (lf 7047094345) (lf 7047094345)) (node (lf 9224444023323630321834) (lf 1153035863748902932) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3391835))) (node (node (node (lf 319495) (lf 981880385204600878) (lf 319495) (lf 319495)) (node (lf 12550758563) (lf 1080987063388209204) (lf 12550758563) (lf 12550758563)) (node (lf 6107603027) (lf 1022431474689376278) (lf 6107603027) (lf 6107603027)) (lf 8121131061)) (node (node (lf 3288473613) (lf 117656670355540) (lf 3288473613) (lf 3288473613)) (node (lf 12550824099) (lf 136353267253326) (lf 12550824099) (lf 12550824099)) (node (lf 6107537437) (lf 1022424879901212728) (lf 6107537437) (lf 6107537437)) (lf 17249067247)) (node (node (lf 12416393365) (lf 16643981340) (lf 12416393365) (lf 12416393365)) (node (lf 69823216705583) (lf 8486529206778466173004) (lf 69823216705583) (lf 69823216705583)) (node (lf 9003074083391570215076) (lf 7231952416195958210572) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457325)) (node (node (lf 1297089471455658008) (lf 11543412780) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 6107553867) (lf 9150621013826612281444) (lf 6107553867) (lf 6107553867)) (node (lf 16980484269) (lf 1153009475872096282) (lf 16980484269) (lf 16980484269)) (lf 3285391))) (node (node (node (lf 1187973) (lf 112159112134710) (lf 1187973) (lf 1187973)) (node (lf 103915460010125) (lf 15033172022) (lf 103915460010125) (lf 103915460010125)) (node (lf 102762974708232082422267924) (lf 140752723329050) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 7986798679)) (node (node (lf 1204243) (lf 1117012563281772634) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 131955757547606) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101255887) (lf 1022431477373730878) (lf 15101255887) (lf 15101255887)) (lf 1157564759124345056)) (node (node (lf 14698111115) (lf 1117005965339246620) (lf 14698111115) (lf 14698111115)) (node (lf 14161633475) (lf 1035945568885194836) (lf 14161633475) (lf 14161633475)) (node (lf 66527500738633) (lf 6789077440436839301140) (lf 66527500738633) (lf 66527500738633)) (lf 3277113)) (node (node (lf 88255274414894044227608580) (lf 113261375242286) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 5167947789) (lf 1022418279878557708) (lf 5167947789) (lf 5167947789)) (node (lf 16175194287) (lf 6789194542823244169252) (lf 16175194287) (lf 16175194287)) (lf 3187075))) (node (node (node (lf 10403029131) (lf 1089620) (lf 10403029131) (lf 10403029131)) (node (lf 34637770711055) (lf 1035953265466703926) (lf 34637770711055) (lf 34637770711055)) (node (lf 66526426882133) (lf 1022420480512458788) (lf 66526426882133) (lf 66526426882133)) (lf 136905641238745)) (node (node (lf 1220629) (lf 1135043454465704056) (lf 1220629) (lf 1220629)) (node (lf 34638576050203) (lf 126459138850916) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843297) (lf 1044959922616074328) (lf 1843297) (lf 1843297)) (lf 3244301)) (node (node (lf 33537319477269) (lf 1135024762163740700) (lf 33537319477269) (lf 33537319477269)) (node (lf 56630687948871) (lf 1117018059967332436) (lf 56630687948871) (lf 56630687948871)) (node (lf 811051) (lf 7674584206371291693076) (lf 811051) (lf 811051)) (lf 3260743)) (node (node (lf 1035923583015338118) (lf 442420) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027448519) (lf 1022425976594284558) (lf 14027448519) (lf 14027448519)) (node (lf 132506789224625) (lf 8560118009296671146032) (lf 132506789224625) (lf 132506789224625)) (lf 8925904924))))) (node (node (node (node (node (lf 548875) (lf 1089564) (lf 548875) (lf 548875)) (node (lf 7046766631) (lf 12482723892) (lf 7046766631) (lf 7046766631)) (node (lf 13893165199) (lf 1022399588717477908) (lf 13893165199) (lf 13893165199)) (node (lf 9445818464107209818288) (lf 1153035865627951152) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 13624369291) (lf 15033171973) (lf 13624369291) (lf 13624369291)) (node (lf 105015240155279) (lf 117660227125306) (lf 105015240155279) (lf 105015240155279)) (node (lf 103972048137830297584074776) (lf 1022435873675477028) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 9445854497302812360920)) (node (node (lf 83572884127876) (lf 11677319196) (lf 83572884127876) (lf 83572884127876)) (node (lf 105016045559963) (lf 131956831289446) (lf 105016045559963) (lf 105016045559963)) (node (lf 1585320401054597152) (lf 5903597691702104670220) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3178773)) (node (node (lf 33537050976269) (lf 1117012562409111580) (lf 33537050976269) (lf 33537050976269)) (node (lf 8486466154191170060422) (lf 1135033558256894036) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056429) (lf 7010591491709087449108) (lf 2056429) (lf 2056429)) (lf 3178833))) (node (node (node (lf 7158066364012550996100) (lf 11543814188) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637881001) (lf 1008919572671742004) (lf 15637881001) (lf 15637881001)) (node (lf 132505178579089) (lf 1044959918052671508) (lf 132505178579089) (lf 132505178579089)) (lf 2023635)) (node (node (lf 9961593089371192508422) (lf 981896877879017548) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 132503030833321) (lf 131955086458956) (lf 132503030833321) (lf 132503030833321)) (node (lf 14698569883) (lf 1022424879364341808) (lf 14698569883) (lf 14698569883)) (lf 1153060609606975724)) (node (node (lf 2214797333) (lf 102260219002908) (lf 2214797333) (lf 2214797333)) (node (lf 68723570810925) (lf 1035940071327039564) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876195) (lf 6493974566855176880140) (lf 1876195) (lf 1876195)) (lf 3277089)) (node (node (lf 12819062927) (lf 1144040757645852700) (lf 12819062927) (lf 12819062927)) (node (lf 14564270279) (lf 9371954915616207143002) (lf 14564270279) (lf 14564270279)) (node (lf 8389501029) (lf 6789122477532624715798) (lf 8389501029) (lf 8389501029)) (lf 3318163))) (node (node (node (lf 1630343) (lf 1089588) (lf 1630343) (lf 1630343)) (node (lf 90673421238059478307651620) (lf 1080990361923141684) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 981902380672499858) (lf 1022407285701640218) (lf 981902380672499858) (lf 981902380672499858)) (lf 7852433461)) (node (node (lf 9731956877) (lf 126452763508820) (lf 9731956877) (lf 9731956877)) (node (lf 33538930286613) (lf 15033172052) (lf 33538930286613) (lf 33538930286613)) (node (lf 8389402701) (lf 1044959920468590648) (lf 8389402701) (lf 8389402701)) (lf 141304359002361)) (node (node (lf 1269787) (lf 981896874993221660) (lf 1269787) (lf 1269787)) (node (lf 17114325179) (lf 1008919572671791182) (lf 17114325179) (lf 17114325179)) (node (lf 131407143297191) (lf 1153049057351761932) (lf 131407143297191) (lf 131407143297191)) (lf 3244337)) (node (node (lf 2617548835) (lf 131952938975276) (lf 2617548835) (lf 2617548835)) (node (lf 13758980235) (lf 124806381920304) (lf 13758980235) (lf 13758980235)) (node (lf 7584211023) (lf 7969786161343779700768) (lf 7584211023) (lf 7584211023)) (lf 3482023))) (node (node (node (lf 1384593) (lf 125353251864630) (lf 1384593) (lf 1384593)) (node (lf 8707709976289488486564) (lf 16912449590) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12618104419007622332438) (lf 1022420480244023328) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 17114783975)) (node (node (lf 1812127763) (lf 1144037459715145824) (lf 1812127763) (lf 1812127763)) (node (lf 11511025036863824265240) (lf 126458467762266) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 2089185) (lf 1022431477776384068) (lf 2089185) (lf 2089185)) (lf 3326211)) (node (node (lf 18143888236565) (lf 126450682986524) (lf 18143888236565) (lf 18143888236565)) (node (lf 97926681079912863791333380) (lf 1008926169741606996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9150666052579048063176) (lf 7674539170375017906196) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3506491)) (node (node (lf 1026915284316102788) (lf 125356003328046) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1062963875027697860) (lf 1044959917515800588) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1974385) (lf 7231952429390097743908) (lf 1974385) (lf 1974385)) (lf 3441021)))) (node (node (node (node (lf 1204357) (lf 113258757996572) (lf 1204357) (lf 1204357)) (node (lf 3825606697) (lf 14362001460) (lf 3825606697) (lf 3825606697)) (node (lf 62127843434573) (lf 1022408384810631188) (lf 62127843434573) (lf 62127843434573)) (node (lf 958547) (lf 1153035866164822072) (lf 958547) (lf 958547))) (node (node (lf 80999653353768227677749252) (lf 15301910628) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8781442908838841073806) (lf 136351925076026) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 136903762043033) (lf 1022418281623388198) (lf 136903762043033) (lf 136903762043033)) (lf 1024123)) (node (node (lf 1237015) (lf 112155286732828) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029082) (lf 136355548954736) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17248821457) (lf 6789068428839538032652) (lf 17248821457) (lf 17248821457)) (lf 3293461)) (node (node (lf 10805797007) (lf 1080987063388209180) (lf 10805797007) (lf 10805797007)) (node (lf 5436416071) (lf 1144052852273938516) (lf 5436416071) (lf 5436416071)) (node (lf 2056431) (lf 8560117993903508357140) (lf 2056431) (lf 2056431)) (lf 3424599))) (node (node (node (lf 565253) (lf 95666437537838) (lf 565253) (lf 565253)) (node (lf 3959808043) (lf 136347495596084) (lf 3959808043) (lf 3959808043)) (node (lf 8265082710607389065360) (lf 1022407285433204758) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 1859763)) (node (node (lf 7600842263877932630150) (lf 1135019265209892940) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8855234388183685070992) (lf 13825114190) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6510305357) (lf 1044959919931719728) (lf 6510305357) (lf 6510305357)) (lf 1139548161054703804)) (node (node (lf 5972959257) (lf 688156) (lf 5972959257) (lf 5972959257)) (node (lf 12685099180) (lf 8265123241897275113548) (lf 12685099180) (lf 12685099180)) (node (lf 57731139018789) (lf 7674566187574735667212) (lf 57731139018789) (lf 57731139018789)) (lf 3309861)) (node (node (lf 1237135) (lf 1144050653250650140) (lf 1237135) (lf 1237135)) (node (lf 15638012101) (lf 9298276025712291807322) (lf 15638012101) (lf 15638012101)) (node (lf 16980517101) (lf 1153035863883120662) (lf 16980517101) (lf 16980517101)) (lf 3457381))) (node (node (node (lf 598033) (lf 125353251864628) (lf 598033) (lf 598033)) (node (lf 95119232770189) (lf 1117024657037197364) (lf 95119232770189) (lf 95119232770189)) (node (lf 5704933445) (lf 1022420479841370138) (lf 5704933445) (lf 5704933445)) (lf 8523817079)) (node (node (lf 10805715085) (lf 139646903238740) (lf 10805715085) (lf 10805715085)) (node (lf 93091568025198314593337364) (lf 16643981396) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5704884253) (lf 1022424880169648188) (lf 5704884253) (lf 5704884253)) (lf 141304358969569)) (node (node (lf 50031738707979) (lf 1080976068271767580) (lf 50031738707979) (lf 50031738707979)) (node (lf 5570601027) (lf 9150548944137946316878) (lf 5570601027) (lf 5570601027)) (node (lf 1908841) (lf 6493974567954688507918) (lf 1908841) (lf 1908841)) (lf 3391797)) (node (node (lf 1351717) (lf 8265060173910305767468) (lf 1351717) (lf 1351717)) (node (lf 8043708269824413548682) (lf 1022399588180606988) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449927727) (lf 8560136014899087638560) (lf 7449927727) (lf 7449927727)) (lf 3539315))) (node (node (node (lf 1646761) (lf 139646903238710) (lf 1646761) (lf 1646761)) (node (lf 8707709976289488437388) (lf 126450682986550) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16577667287) (lf 1022431475360464928) (lf 16577667287) (lf 16577667287)) (lf 66527500640313)) (node (node (lf 14161191059) (lf 1144039658604183652) (lf 14161191059) (lf 14161191059)) (node (lf 12416516248) (lf 139652607492186) (lf 12416516248) (lf 12416516248)) (node (lf 17114554575) (lf 1022431477910601798) (lf 17114554575) (lf 17114554575)) (lf 3178761)) (node (node (lf 15944730714125) (lf 139646433132572) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412634141899923931268) (lf 1135026961187029076) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9150666052579047833768) (lf 6789122476433113088020) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3547567)) (node (node (lf 88859811084653856798556166) (lf 981880382318870574) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1062962225558880396) (lf 1022405085873045518) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13577312605488510795824) (lf 1153024869706203172) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3383707)))) (node (node (node (node (lf 1204359) (lf 119855693643804) (lf 1204359) (lf 1204359)) (node (lf 11879653543) (lf 15435874356) (lf 11879653543) (lf 11879653543)) (node (lf 101553310987325458780586000) (lf 828743703551475732) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811059) (lf 8560226103384309628990) (lf 811059) (lf 811059))) (node (node (lf 112711552868493) (lf 16107233392) (lf 112711552868493) (lf 112711552868493)) (node (lf 1450033) (lf 9371954898024021098554) (lf 1450033) (lf 1450033)) (node (lf 1008925627905540248) (lf 1022425978204897318) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 2072827)) (node (node (lf 10256777044238889312262) (lf 123151745187868) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1548349) (lf 139654889193596) (lf 1548349) (lf 1548349)) (node (lf 123709622460577) (lf 8559955859918876213260) (lf 123709622460577) (lf 123709622460577)) (lf 3227927)) (node (node (lf 12819112087) (lf 1035953265466703900) (lf 12819112087) (lf 12819112087)) (node (lf 5973286981) (lf 8486529212276024311894) (lf 5973286981) (lf 5973286981)) (node (lf 1859755) (lf 8560136008302017871892) (lf 1859755) (lf 1859755)) (lf 3227993))) (node (node (node (lf 1613957) (lf 11677319175) (lf 1613957) (lf 1613957)) (node (lf 12550774955) (lf 1117010363385823284) (lf 12550774955) (lf 12550774955)) (node (lf 8855446076609772716176) (lf 1022420479572934678) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 8389599349)) (node (node (lf 3288473615) (lf 981897977390645326) (lf 3288473615) (lf 3288473615)) (node (lf 3691421747) (lf 125358150811726) (lf 3691421747) (lf 3691421747)) (node (lf 8389353557) (lf 855785090914435128) (lf 8389353557) (lf 8389353557)) (lf 1720444884832075838)) (node (node (lf 12416393367) (lf 15301640220) (lf 12416393367) (lf 12416393367)) (node (lf 1564735) (lf 8486511192379956658252) (lf 1564735) (lf 1564735)) (node (lf 9003074085041039229124) (lf 7231916387398939181068) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3260711)) (node (node (lf 1318945) (lf 11543167020) (lf 1318945) (lf 1318945)) (node (lf 1663051) (lf 8855473106447699329120) (lf 1663051) (lf 1663051)) (node (lf 15906676941) (lf 6936696432321592819738) (lf 15906676941) (lf 15906676941)) (lf 3211625))) (node (node (node (lf 1253511) (lf 102263507337270) (lf 1253511) (lf 1253511)) (node (lf 103915728511117) (lf 688182) (lf 103915728511117) (lf 103915728511117)) (node (lf 5973385237) (lf 1022431474957811738) (lf 5973385237) (lf 5973385237)) (lf 8523800679)) (node (node (lf 14027071633) (lf 1144031962157006934) (lf 14027071633) (lf 14027071633)) (node (lf 31339772698647) (lf 123159664394326) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101288655) (lf 1044959920737026108) (lf 15101288655) (lf 15101288655)) (lf 141304224686305)) (node (node (lf 12550627475) (lf 1026933971449659420) (lf 12550627475) (lf 12550627475)) (node (lf 14161584323) (lf 981902372551442516) (lf 14161584323) (lf 14161584323)) (node (lf 57731273498665) (lf 7674701296663068655630) (lf 57731273498665) (lf 57731273498665)) (lf 3424567)) (node (node (lf 88253503491431971867082756) (lf 1008901980485500974) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436448837) (lf 1022408384273760268) (lf 5436448837) (lf 5436448837)) (node (lf 16175194343) (lf 8560226086891635212320) (lf 16175194343) (lf 16175194343)) (lf 3424633))) (node (node (node (lf 1812045835) (lf 13691297868) (lf 1812045835) (lf 1812045835)) (node (lf 26941189316623) (lf 1144031961552699446) (lf 26941189316623) (lf 26941189316623)) (node (lf 9076770979996205891734) (lf 1022408385884373028) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 141303956299993)) (node (node (lf 12013756563) (lf 1144040758250029158) (lf 12013756563) (lf 12013756563)) (node (lf 136351858360472) (lf 136354475212896) (lf 136351858360472) (lf 136351858360472)) (node (lf 2089175) (lf 1022435876628267088) (lf 2089175) (lf 2089175)) (lf 3293449)) (node (node (lf 1946378253) (lf 1035945568885194780) (lf 1946378253) (lf 1946378253)) (node (lf 1630279) (lf 1144037459110920276) (lf 1630279) (lf 1630279)) (node (lf 909411) (lf 8560009907512451268628) (lf 909411) (lf 909411)) (lf 3260741)) (node (node (lf 8486285992611741450374) (lf 8855446057362144362542) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 43435743043599) (lf 1022418280012775438) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507057660081) (lf 8560081975002093977638) (lf 132507057660081) (lf 132507057660081)) (lf 3506559)))) (node (node (node (node (lf 1597579) (lf 136348368306204) (lf 1597579) (lf 1597579)) (node (lf 12416524453) (lf 17046683700) (lf 12416524453) (lf 12416524453)) (node (lf 132505178595533) (lf 1022425976996937748) (lf 132505178595533) (lf 132505178595533)) (node (lf 2007267) (lf 1153035866970128452) (lf 2007267) (lf 2007267))) (node (node (lf 918828891648401540) (lf 17046757502) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11216124826914795094032) (lf 119860458373196) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1117015867454455960) (lf 140752723427366) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 2072701)) (node (node (lf 1677910037) (lf 138546787024924) (lf 1677910037) (lf 1677910037)) (node (lf 33539064438813) (lf 963882476215369804) (lf 33539064438813) (lf 33539064438813)) (node (lf 1859683) (lf 6789095450437302304780) (lf 1859683) (lf 1859683)) (lf 3195163)) (node (node (lf 1564833) (lf 1144039658134208540) (lf 1564833) (lf 1564833)) (node (lf 7047159881) (lf 9372062999808240975958) (lf 7047159881) (lf 7047159881)) (node (lf 7584194661) (lf 8560262109091584475156) (lf 7584194661) (lf 7584194661)) (lf 3440987))) (node (node (node (lf 581639) (lf 1008901983103090734) (lf 581639) (lf 581639)) (node (lf 12550758539) (lf 1135030259721961524) (lf 12550758539) (lf 12550758539)) (node (lf 6107619411) (lf 1022435872735952918) (lf 6107619411) (lf 6107619411)) (lf 8389566565)) (node (node (lf 5435957261) (lf 119855693643860) (lf 5435957261) (lf 5435957261)) (node (lf 12550824083) (lf 138552290541646) (lf 12550824083) (lf 12550824083)) (node (lf 8389353501) (lf 1022425979412856888) (lf 8389353501) (lf 8389353501)) (lf 141304358887615)) (node (node (lf 14563877013) (lf 16912449564) (lf 14563877013) (lf 14563877013)) (node (lf 69823216672815) (lf 8855464088253328293964) (lf 69823216672815) (lf 69823216672815)) (node (lf 57731273252903) (lf 7674728317161321299980) (lf 57731273252903) (lf 57731273252903)) (lf 3522861)) (node (node (lf 1297089471455658000) (lf 119858310889516) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 6107521091) (lf 9298194966416557129828) (lf 6107521091) (lf 6107521091)) (node (lf 15906480301) (lf 6789194540624220913696) (lf 15906480301) (lf 15906480301)) (lf 3375473))) (node (node (node (lf 1253509) (lf 113258623778870) (lf 1253509) (lf 1253509)) (node (lf 130304812884133) (lf 15301640246) (lf 130304812884133) (lf 130304812884133)) (node (lf 1761367) (lf 1022407286104293408) (lf 1761367) (lf 1761367)) (lf 7986798647)) (node (node (lf 1543675923) (lf 1026943869269082208) (lf 1543675923) (lf 1543675923)) (node (lf 1515577) (lf 138552827412566) (lf 1515577) (lf 1515577)) (node (lf 17114603735) (lf 972881979761164350) (lf 17114603735) (lf 17114603735)) (lf 1157564758855909600)) (node (node (lf 14698373275) (lf 117653516222492) (lf 14698373275) (lf 14698373275)) (node (lf 1613893) (lf 1080981565829988436) (lf 1613893) (lf 1613893)) (node (lf 108807751456828358694338600) (lf 5903651739295679725588) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3309881)) (node (node (lf 774711505958748292) (lf 11677630510) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 114912724082829) (lf 1022424876948422668) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114718439) (lf 6936768495413189017636) (lf 17114718439) (lf 17114718439)) (lf 3219847))) (node (node (node (lf 11476770955) (lf 688135) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943849737030778894) (lf 1080989262411497526) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 66526963769431) (lf 1022421580024102948) (lf 66526963769431) (lf 66526963769431)) (lf 141303956185305)) (node (node (lf 46732801187861) (lf 1144050653720461432) (lf 46732801187861) (lf 46732801187861)) (node (lf 94905178124558541550665770) (lf 131956697071716) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510288977) (lf 140751984681048) (lf 6510288977) (lf 6510288977)) (lf 3260685)) (node (node (lf 2214830101) (lf 1008926169741606940) (lf 2214830101) (lf 2214830101)) (node (lf 98531217785703672605851654) (lf 1135032458745249876) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 614443) (lf 1153011674492731412) (lf 614443) (lf 614443)) (lf 3342663)) (node (node (lf 1384489) (lf 5637586996) (lf 1384489) (lf 1384489)) (node (lf 114912858267791) (lf 1022431474152505358) (lf 114912858267791) (lf 114912858267791)) (node (lf 141303419117745) (lf 7674728336952530599984) (lf 141303419117745) (lf 141303419117745)) (lf 3489890311))))) (node (node (node (node (node (lf 286739) (lf 229383) (lf 286739) (lf 286739)) (node (lf 3288670245) (lf 13690830900) (lf 3288670245) (lf 3288670245)) (node (lf 8781587041621250719886) (lf 1022401787740766228) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9445818464106941382832) (lf 7674692312553558081592) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 7453250302387237781643) (lf 15033475168) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015105872015) (lf 119859250413626) (lf 105015105872015) (lf 105015105872015)) (node (lf 103972048137830297449857048) (lf 1044959919126413348) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 9445854497302812360888)) (node (node (lf 83572884127876) (lf 3624304668) (lf 83572884127876) (lf 83572884127876)) (node (lf 103916399648923) (lf 136354877866086) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101272273) (lf 5682263784414951669772) (lf 15101272273) (lf 15101272273)) (lf 3195157)) (node (node (lf 1946329101) (lf 1135026961187029020) (lf 1946329101) (lf 1946329101)) (node (lf 8486466157489704943750) (lf 1144040757645852756) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941707) (lf 7231952420594004721684) (lf 1941707) (lf 1941707)) (lf 3244369))) (node (node (node (lf 106501) (lf 1080958477495304236) (lf 106501) (lf 106501)) (node (lf 1400875) (lf 1135020364117164084) (lf 1400875) (lf 1400875)) (node (lf 132506252353737) (lf 140752723279892) (lf 132506252353737) (lf 132506252353737)) (lf 2023603)) (node (node (lf 11745239183) (lf 1008918475643289676) (lf 11745239183) (lf 11745239183)) (node (lf 132503030833297) (lf 136353133035596) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698504347) (lf 1022425978875985968) (lf 14698504347) (lf 14698504347)) (lf 9445872513900345131196)) (node (node (lf 3825410069) (lf 1026922976333217820) (lf 3825410069) (lf 3825410069)) (node (lf 68723570810909) (lf 1117004865827668044) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892579) (lf 6789122472035066576908) (lf 1892579) (lf 1892579)) (lf 3178789)) (node (node (lf 1269903) (lf 1117024657037197340) (lf 1269903) (lf 1269903)) (node (lf 15638012103) (lf 8486529214475047567450) (lf 15638012103) (lf 15638012103)) (node (lf 7315693613) (lf 7674566193072293806102) (lf 7315693613) (lf 7315693613)) (lf 3375457))) (node (node (node (lf 139271) (lf 112159112134708) (lf 139271) (lf 139271)) (node (lf 90673421238059478307651596) (lf 1117019159478976564) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5973385299) (lf 1022408385213284378) (lf 5973385299) (lf 5973385299)) (lf 16980582645)) (node (node (lf 10805715087) (lf 131950321729620) (lf 10805715087) (lf 10805715087)) (node (lf 31339638464533) (lf 15301640276) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510190621) (lf 140749837197368) (lf 6510190621) (lf 6510190621)) (lf 141304359002353)) (node (node (lf 32437539397651) (lf 1008918473160097820) (lf 32437539397651) (lf 32437539397651)) (node (lf 17114325167) (lf 1144027563506171982) (lf 17114325167) (lf 17114325167)) (node (lf 9076870068535266394310) (lf 5903624714399380570126) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3260721)) (node (node (lf 11208532131) (lf 136350985551916) (lf 11208532131) (lf 11208532131)) (node (lf 14698537163) (lf 124807724097604) (lf 14698537163) (lf 14698537163)) (node (lf 7584210991) (lf 8560081971703559094304) (lf 7584210991) (lf 7584210991)) (lf 3359091))) (node (node (node (lf 1646737) (lf 126452763508790) (lf 1646737) (lf 1646737)) (node (lf 8707655931444491223180) (lf 17046683702) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14564384979) (lf 1022421579755667488) (lf 14564384979) (lf 14564384979)) (lf 16577781975)) (node (node (lf 10134659219) (lf 1035953267547095140) (lf 10134659219) (lf 10134659219)) (node (lf 94300641405253634983526424) (lf 131956025983066) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14698602703) (lf 1022435875822960708) (lf 14698602703) (lf 14698602703)) (lf 3416479)) (node (node (lf 18143888236557) (lf 131948912214044) (lf 18143888236557) (lf 18143888236557)) (node (lf 97926681115943860034904068) (lf 1026940568519524436) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9150666052579048063144) (lf 8559982885914686996500) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3522875)) (node (node (lf 1368103) (lf 131953073193006) (lf 1368103) (lf 1368103)) (node (lf 936861435992506508) (lf 140752723214348) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129454063665) (lf 7674674287159932289060) (lf 62129454063665) (lf 62129454063665)) (lf 3473789)))) (node (node (node (node (lf 1335429) (lf 9060384796) (lf 1335429) (lf 1335429)) (node (lf 7046832169) (lf 14630469684) (lf 7046832169) (lf 7046832169)) (node (lf 62128917192783) (lf 1022413882368851988) (lf 62128917192783) (lf 62128917192783)) (node (lf 958515) (lf 1153040264211398712) (lf 958515) (lf 958515))) (node (node (lf 81000833945388945089052676) (lf 15436128358) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8781505959783715651726) (lf 138550948364346) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 136904298930377) (lf 1022420480646676518) (lf 136904298930377) (lf 136904298930377)) (lf 1040507)) (node (node (lf 10256632912558071889926) (lf 5637570588) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9224227824150619963546) (lf 138554572243056) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101206689) (lf 6936642381429482881036) (lf 15101206689) (lf 15101206689)) (lf 3326229)) (node (node (lf 12819112091) (lf 1117015860944044060) (lf 12819112091) (lf 12819112091)) (node (lf 5973286983) (lf 9298140915524447191126) (lf 5973286983) (lf 5973286983)) (node (lf 1958091) (lf 7231970434992514236436) (lf 1958091) (lf 1958091)) (lf 3473751))) (node (node (node (lf 1155205) (lf 837765197128482862) (lf 1155205) (lf 1155205)) (node (lf 3959775267) (lf 138546787287092) (lf 3959775267) (lf 3959775267)) (node (lf 8855378520966094717072) (lf 1022408384944848918) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 1728691)) (node (node (lf 1187857) (lf 1144026464464650316) (lf 1187857) (lf 1187857)) (node (lf 1080961229026328720) (lf 117661569302606) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 8389402715) (lf 140752723509296) (lf 8389402715) (lf 8389402715)) (lf 1720444884832141422)) (node (node (lf 5973155865) (lf 14362001436) (lf 5973155865) (lf 5973155865)) (node (lf 16912982202) (lf 8855419052257054507084) (lf 16912982202) (lf 16912982202)) (node (lf 107598678076773038304280644) (lf 8560009903114404757516) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3162407)) (node (node (lf 1564823) (lf 1144052852273938460) (lf 1564823) (lf 1564823)) (node (lf 14564335817) (lf 8486529217773582450784) (lf 14564335817) (lf 14564335817)) (node (lf 16175177933) (lf 1153049058022850582) (lf 16175177933) (lf 16175177933)) (lf 3408231))) (node (node (node (lf 598057) (lf 138547391594548) (lf 598057) (lf 598057)) (node (lf 103915460059277) (lf 1008908577555300406) (lf 103915460059277) (lf 103915460059277)) (node (lf 5704933397) (lf 1022421579353014298) (lf 5704933397) (lf 5704933397)) (lf 8121147495)) (node (node (lf 11879456909) (lf 981902375437156438) (lf 11879456909) (lf 11879456909)) (node (lf 93091568025196665124454420) (lf 16912449620) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8389304349) (lf 1022425979681292348) (lf 8389304349) (lf 8389304349)) (lf 141304358904033)) (node (node (lf 10404224881745549475850) (lf 1117004865827602460) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 97322144410151951708749891) (lf 9298140911126400680014) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 62129454243941) (lf 7674566188674247294990) (lf 62129454243941) (lf 62129454243941)) (lf 3424565)) (node (node (lf 55528357404707) (lf 11677368366) (lf 55528357404707) (lf 55528357404707)) (node (lf 1679437) (lf 1022401787203895308) (lf 1679437) (lf 1679437)) (node (lf 8523735119) (lf 1153024869437767712) (lf 8523735119) (lf 8523735119)) (lf 3252619))) (node (node (node (lf 7379454317793767374980) (lf 139647037456438) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1433647) (lf 139646433132598) (lf 1433647) (lf 1433647)) (node (lf 14564384919) (lf 1022435873407041568) (lf 14564384919) (lf 14564384919)) (lf 13872496543863466164312)) (node (node (lf 10403111059) (lf 1144039658738401380) (lf 10403111059) (lf 10403111059)) (node (lf 16644513960) (lf 125359358771296) (lf 16644513960) (lf 16644513960)) (node (lf 1794255) (lf 1022435875957178438) (lf 1794255) (lf 1794255)) (lf 3211529)) (node (node (lf 33537051025429) (lf 981902372551442460) (lf 33537051025429) (lf 33537051025429)) (node (lf 1026930679425286276) (lf 1144034160575987796) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9150666052578913616040) (lf 6936696429023057936404) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3359043)) (node (node (lf 88859811120682653817520134) (lf 1008901980485746734) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1062963875027648652) (lf 1022407284896333838) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 132507192074417) (lf 7674728330355460833316) (lf 132507192074417) (lf 132507192074417)) (lf 3408255)))) (node (node (node (node (lf 1335431) (lf 123154362794012) (lf 1335431) (lf 1335431)) (node (lf 12416524455) (lf 16107044916) (lf 12416524455) (lf 12416524455)) (node (lf 101553901350691461298454544) (lf 1022420479438716948) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 679987) (lf 1153035866567475262) (lf 679987) (lf 679987))) (node (node (lf 774698310208405636) (lf 16644087928) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 62125695688749) (lf 113263388508236) (lf 62125695688749) (lf 62125695688749)) (node (lf 1117015867454570648) (lf 1022431475763118118) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 2089211)) (node (node (lf 14429642899) (lf 125351036878876) (lf 14429642899) (lf 14429642899)) (node (lf 33539064504365) (lf 8043708269816829296716) (lf 33539064504365) (lf 33539064504365)) (node (lf 141302345441441) (lf 1153002877862707212) (lf 141302345441441) (lf 141302345441441)) (lf 3277079)) (node (node (lf 1319063) (lf 1080989262411497500) (lf 1319063) (lf 1319063)) (node (lf 7047028805) (lf 9150611998930776129622) (lf 7047028805) (lf 7047028805)) (node (lf 2056395) (lf 1153024868632461332) (lf 2056395) (lf 2056395)) (lf 3277145))) (node (node (node (lf 122887) (lf 918829990421299246) (lf 122887) (lf 122887)) (node (lf 11745452195) (lf 1135024762163740724) (lf 11745452195) (lf 11745452195)) (node (lf 1728595) (lf 1022424877619511318) (lf 1728595) (lf 1728595)) (lf 8121131109)) (node (node (lf 5435957263) (lf 1008919575289135182) (lf 5435957263) (lf 5435957263)) (node (lf 3959857203) (lf 126457662455886) (lf 3959857203) (lf 3959857203)) (node (lf 6107602973) (lf 1022421581366280248) (lf 6107602973) (lf 6107602973)) (lf 17249067255)) (node (node (lf 14563877015) (lf 15435874332) (lf 14563877015) (lf 14563877015)) (node (lf 34638576148527) (lf 8855446073854818779212) (lf 34638576148527) (lf 34638576148527)) (node (lf 9003074085041039229092) (lf 7674638245168773726220) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3309863)) (node (node (lf 1297054836503805968) (lf 102266124582956) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 5302231115) (lf 9298194964217533874272) (lf 5302231115) (lf 5302231115)) (node (lf 15906676909) (lf 7674566195271317061658) (lf 15906676909) (lf 15906676909)) (lf 3359083))) (node (node (node (lf 1384583) (lf 1089590) (lf 1384583) (lf 1384583)) (node (lf 130304812916909) (lf 14362001462) (lf 130304812916909) (lf 130304812916909)) (node (lf 48933972254741) (lf 1022435873004388378) (lf 48933972254741) (lf 48933972254741)) (lf 8523800663)) (node (node (lf 14027202705) (lf 1035947769988956250) (lf 14027202705) (lf 14027202705)) (node (lf 34638307581975) (lf 125358687682646) (lf 34638307581975) (lf 34638307581975)) (node (lf 17114603739) (lf 1022424880303865918) (lf 17114603739) (lf 17114603739)) (lf 141303956250849)) (node (node (lf 14698111123) (lf 1035941170838618140) (lf 14698111123) (lf 14698111123)) (node (lf 13624729795) (lf 1008923970718318676) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642343) (lf 1153035863346249742) (lf 66528037642343) (lf 66528037642343)) (lf 3178809)) (node (node (lf 88255274378863047984037892) (lf 8264979110216524578862) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535388872717) (lf 1022413881831981068) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114734831) (lf 1153035864554209312) (lf 17114734831) (lf 17114734831)) (lf 3449251))) (node (node (node (lf 1812062219) (lf 13825515598) (lf 1812062219) (lf 1812062219)) (node (lf 61026184060967) (lf 1135030259721961526) (lf 61026184060967) (lf 61026184060967)) (node (lf 1777753) (lf 1022413883442593828) (lf 1777753) (lf 1777753)) (lf 136905775456473)) (node (node (lf 14161240211) (lf 1135039056419192944) (lf 14161240211) (lf 14161240211)) (node (lf 136351858360472) (lf 138553498501216) (lf 136351858360472) (lf 136351858360472)) (node (lf 2089167) (lf 1044959922079203408) (lf 2089167) (lf 2089167)) (lf 3326217)) (node (node (lf 4093878299) (lf 1080981565829988380) (lf 4093878299) (lf 4093878299)) (node (lf 56629748359235) (lf 1035953265466703956) (lf 56629748359235) (lf 56629748359235)) (node (lf 909387) (lf 1153009475469443092) (lf 909387) (lf 909387)) (lf 3342661)) (node (node (lf 1035920284480454790) (lf 9371954891426951331886) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12322920481182758551622) (lf 1022420479036063758) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 141303419314385) (lf 8560118003799113007142) (lf 141303419314385) (lf 141303419314385)) (lf 3539327)))) (node (node (node (node (lf 1335443) (lf 136348502523932) (lf 1335443) (lf 1335443)) (node (lf 15637749925) (lf 927853678659469364) (lf 15637749925) (lf 15637749925)) (node (lf 132506252353743) (lf 936830092997951508) (lf 132506252353743) (lf 132506252353743)) (node (lf 2007251) (lf 1153049061109858372) (lf 2007251) (lf 2007251))) (node (node (lf 1171471) (lf 927853682350473292) (lf 1171471) (lf 1171471)) (node (lf 11216124826914660876304) (lf 123158993305676) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 6107586587) (lf 1022418282294476848) (lf 6107586587) (lf 6107586587)) (lf 14020088513050675347516)) (node (node (lf 2214797335) (lf 102258474139676) (lf 2214797335) (lf 2214797335)) (node (lf 68723570860077) (lf 981896874993287244) (lf 68723570860077) (lf 68723570860077)) (node (lf 827491) (lf 6936669403027247153164) (lf 827491) (lf 827491)) (lf 3178785)) (node (node (lf 10403111055) (lf 1080990361923141660) (lf 10403111055) (lf 10403111055)) (node (lf 99135754527527676485877828) (lf 8486511200076538052698) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8389533805) (lf 1153040261795479572) (lf 8389533805) (lf 8389533805)) (lf 3473755))) (node (node (node (lf 1171591) (lf 1144009971790233646) (lf 1171591) (lf 1171591)) (node (lf 1417261) (lf 1080989262411497524) (lf 1417261) (lf 1417261)) (node (lf 14698602707) (lf 1044959918186889238) (lf 14698602707) (lf 14698602707)) (lf 8389566549)) (node (node (lf 3288604689) (lf 123154362794068) (lf 3288604689) (lf 3288604689)) (node (lf 102266595197074) (lf 139651802185806) (lf 102266595197074) (lf 102266595197074)) (node (lf 6510256205) (lf 1022431476971077688) (lf 6510256205) (lf 6510256205)) (lf 17249067199)) (node (node (lf 12416458905) (lf 17046683676) (lf 12416458905) (lf 12416458905)) (node (lf 1432179320012849198) (lf 9150611993433217990732) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 108203214782563847118798918) (lf 8560172032700990390284) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457327)) (node (node (lf 1297089471455625232) (lf 123156845821996) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 13893214411) (lf 9372026979807314968678) (lf 13893214411) (lf 13893214411)) (node (lf 1957999) (lf 7231916398394055458848) (lf 1957999) (lf 1957999)) (lf 3408241))) (node (node (node (lf 1384581) (lf 8926167094) (lf 1384581) (lf 1384581)) (node (lf 130303739076749) (lf 15435874358) (lf 130303739076749) (lf 130303739076749)) (node (lf 48934106587159) (lf 1022408385615937568) (lf 48934106587159) (lf 48934106587159)) (lf 17114800375)) (node (node (lf 1812111379) (lf 1035951068523839584) (lf 1812111379) (lf 1812111379)) (node (lf 31339772813353) (lf 139652339056726) (lf 31339772813353) (lf 31339772813353)) (node (lf 1843415) (lf 1022435875420307518) (lf 1843415) (lf 1843415)) (lf 1157563659344281824)) (node (node (lf 120409073868947) (lf 119852807913500) (lf 120409073868947) (lf 120409073868947)) (node (lf 55531042054213) (lf 1117010363385823316) (lf 55531042054213) (lf 55531042054213)) (node (lf 136904835916005) (lf 6493947549655459119124) (lf 136904835916005) (lf 136904835916005)) (lf 3359035)) (node (node (lf 8412490009117514285188) (lf 117659421818926) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 112713566560397) (lf 1022425976460066828) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911023) (lf 7231916400593078714404) (lf 16040911023) (lf 16040911023)) (lf 3375485))) (node (node (node (lf 13624254603) (lf 1106004) (lf 13624254603) (lf 13624254603)) (node (lf 97318524510351) (lf 1117019159478976566) (lf 97318524510351) (lf 97318524510351)) (node (lf 66526963769429) (lf 1022424878559035428) (lf 66526963769429) (lf 66526963769429)) (lf 141303956185273)) (node (node (lf 83417800140907063963435012) (lf 94561490010140) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 94905178124558541550665754) (lf 136354743648356) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510288929) (lf 140752723837016) (lf 6510288929) (lf 6510288929)) (lf 3162383)) (node (node (lf 33537319477261) (lf 1026940568519524380) (lf 33537319477261) (lf 33537319477261)) (node (lf 98531217821732469624815622) (lf 1144039658134208596) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 109412288176133264657432618) (lf 6789194534027151147028) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3375433)) (node (node (lf 2751782949) (lf 119852807667764) (lf 2751782949) (lf 2751782949)) (node (lf 14027448463) (lf 1022435872199081998) (lf 14027448463) (lf 14027448463)) (node (lf 9445818464107210014928) (lf 1153029268558086192) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 9060122652))))))
set_option maxRecDepth 524288 in
private def p23294 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x276017809c820f00c408345378a4a14da2a4c5270a91151e293854683bb00cc0ee41e5806607920f0c03303c1078e01981e286db00d41b6436b806a0daa1b8c03506e10dbe01a836e86e700d41b9430b8d360c2a186c69b06190c3e34d830e86231a6c1884e298d1a38a229cc5250a7114ee292853a8d5b1a5435646ab8d2a1aaa353c6950d4d1a9634a86a4802f00cc00b4eeb8b623baa755c6991d553a660218e989cb700d472d46e18dc200221acc3850a520d643184f0f8c6203e4786c5951e193b7e094802d1dbd3c362c980871d1d15062e485409e17187431186849e1300fc021828c9e0f169c0e982449e0b14ac2ca81e104cd3c0e0a081c29e0304dc09a86889dff1a1475d8686802f015c00b81e09dfb34ac0c38d709df7064428d46eb8d1a1baa77cce230f513bde29085cd0cba3bda762c33b1d893bde0f485409d8b1744309c68d0c2538ee31e85a50d3f1a3434f4e098cbe3b126f6ce3b034e0a4a39dc7c50e75365e6f68d97058e382277ac02f006a108c1f74ef390ea3bc6265887a9ce705b46214e259132201473984c9110d17661168e24883f176420f86049ce73bc4268842310e9184e34f8e730c251e0e3e287829de300bc01a84d107de21d268fc75f1a5205b46da475f82ca05e468f46eb8dd61d7a777c3ed10e93b7e22b8ede9ddb1a4c116833705f93bae0178033054208cc1334ee983a631ea773c1ff19353b7676e805084ff09fc14283128123014476e8090904303f44104ec58bae1b0a75fc5d50a911ec63d887d70f011eb63e287ac8dff00dc3ed86ff01491bc63e786f100a1105e20b8ebf00a10a060288ec503a907d614081f48e231f6c388479f8f661e7a766c13f1d991f263f187c90c3122ce1f9846111653b9677289b7063626c2772c31f064a2812771c0510de21f3c3a2829c9da706e476987149dc30b5c13989d29dbf3b7c08087938f261c1e3ee87069dbf0e542434edd9da21bba0e0c72303813b6e2578eda965b2d942658b2c9db712e425a8b209663037408846f98df22ca65948b3909662dca594c4ab095a2ca237ccba3166212fc5b6415382a61be276cc42900dd1d563eb87548f971f5c3e586188e9b1f8c3a64ecf9d9e2baa76bc71f1dab1f6c37f4ed38f9e1c8a765cecb151d1e3e32d84630f1e14fa768c7dd0df13b3e56784b315513b36069806e9d970ce45324ec9875e1a12763c0d500dd3b1639486ee9d8712d44bf4ec1890e1bce02886f30f2d3afe75f86f08f2b1e5475fc7cf0f0d3af61108ebb82860bb2477c03f052523b647688ef00dd032e065806e9d73050c0374eb7857a0aec7494e9d8d2e178474e4eb58ece1db43d14e778d2e19942ee86c289271a4c19c84928f1b1f5c3c647eb8eda1d9a3d9c7c50f651ac634983391ced184e3f5875f0d1e1ac430982fc9d6710c43ef4eb180da0aca757c37b19e539ee2908e7a9d5b19542e486ae9d57164c31584a89d530dec29f4e95877e0f92221c69b08820c4422182bb057a3a52753c7250fc31bcc02844418d36166411d823d08811d663e787588ebb1e943ae47b98b861aba2bfc7b90afd1b9e37387e09d4b10342f646eb8dd61f7c34f46b58472166a24bc68f0d69124e32c86b2855f124c035849685570abc03282aa9d4717443478659067a1ac2750c68f0caa172435845438a42150a74fc6c70d853a761a186c29d37086410985369d33149c29581f48f6f1bac3db857e8f4315fc3ef87ed0f6d1ba637487a09d2f1f8c3cd4e9587960f240124e93878a0f040124e91865616ec1324e7d9cfa1fc2747c5290a560092746c6570d5d3a2e2dc86aa9d131f843f187be9d0f388c3de4e538b7a394a742c5c31d071a3c3584e818a4a192c2d985369cff39cc3f54e7d8fae1ec273dc37b0a851e3e3d987c50f1d39e606782b09cef0ae417e4e75845a0ae418146af8d1e1aba739c7ed0fbd1cfe3e2873e9ce307cc2ef81f69cdf010c0f985df1c7939b617480510eb61bce3dd86f29cd70d441c14e698066084c0e381e0812f00bc12a80969ccf1c1c0a9c7dd0e4105460a9800302a1399605c81b681d703b40758630821700c40854e6388ce11b43184dcb9b9636f41088dc69b9708341078dca9cc303dc25284449cbf00c409d806e8a8b149c2a2859a9cbb01141ab83bf0701396e292852906d9395e10a821304c9375672b8dd30726375272ccc6b071a31b2200c40106ae0e0272bc39b072e374272ac3a107460f92729c69b046a166a728c20d05c90416074813b0209393e11985bd1c9b0f0c2cd4e4b87460fec2194dd9808a0e9c0374dd79bb2179c6eb4e4984aa0aca723c25b1c81391607481049c870ec433f85f70ad9390601780969c7f1d0c394c7dd0e5138ee0218e3a9c7b084c02181c703ed07e614081f89c7707dc007806e83f3010c10a81f88ef31f6c3bc4e398d2a16cc32586a69c6f0ec40374e3581ce0422719c063092938c621c847908c538be0ab815b004910c63f6875e885710ac03384308a67147c32185a70a6514d629285349c5b1c543e787029c571a641e184a88c3f1a542dc83c30d5a187c25447a79c461e9a714c6410b520c9434f4e278fde1d863f187609c4b0adc17e453383a614ca178c3ad0ad90bbe178806905dd388e3f687ea888712a43178310888312a422084430049159e0318069056515962b2806d0acd) (q (ReplayFast.packedGroup 6 0x1ab27f2c5c30c9a3a0a379c6f309013f8e2c08589051d3f867348fdd1fbf16dc29a435186a20dba3bac7750f2d085e10b81f69fbb071c0ee4fdb819e390278cc2bb04760c2a2a5c54b1e32151a7ecc5bd04d53f5e09e8e449f7318dc7dc4fd5819e035c1f44f3581aa3cd22fac0cd07d517c62fa85f10b353f4e0698f029fa319647414fcf8fa219ca3fac6e90fea3c42304ce7f0d5d181e30485810c0d1f1e2d784230bfd129629087c6888318bc252844106253f3632386c51c913f2e3f3877f0bd13f2637881c09f8f15643374e879d0e19ba3a6c74d0fa53f16741857905f9112e3a7877d0f960b3422586728f831df43e04fc3875a0dca7e0c2b50de93efe36a8e489f7b0dec78887f30f060fda7ddc22b05f93a5620d8e948f7f1dec3df4f859f0a1fc27dcc5590a5d3a1e3bd87d28cf7190418d869e8cef3a1c2f440f38cf619dc31840f181e603c43184fb7877e178c7a14fb59f5a1b921f7c5810b1e0fa21f3c3ef0b0e0f9a7d9c75d0e191c3e1c5834b02021c3c1b14fb18272041a7d7c53d03d93eb6388810e9f5716242cc83ea9f53037c0b281008e931dbc38d429b8dde1d2414d4fa780da01ac1764fa581ae10d27d1c0d108653e8609f81c29f3705047cd8f9f80ce070a7cec5810b1e0faa7a1c5bd1e851c3e3b5870e9f37050424d4f9980da019421943658a9e0d9237fc0770dfd3e5e0668f029f2b0e4437843dd87ba0f8c2cd40f581ea01ec18381629f271c243814f9181ea18c20e4c1c903c13e3e03d809883df0b540e281ee9c7f16dc2cd824d0a6d013e026804f03b638fc14f46118c2218547c6ce831f17389c17e4f89843607827c3c21d03bd2e7e055834896d32e7c5b884af16d12e7e26084b5173d3e163be86709f071bd43e84f81816a02cc6e14f7f818202dc6a64d79805200b40158d789efb018c7204f7b873233da7bcccef193214f467d4f7788aa04027bac06b00da0bd27b7c0651edd3dce2d4863f0d3d3dc607c80249edf018c17a4f6d80d60bd23eac3a10fa93dae3be87f09ed307140ea425384a6077a7b3c31d121526de4db8317063224024dbc9b70646248a7b2c32712013d8e01a802f07d13d8609e810a9ebf08d41874f5d8c420c427adc2bd06213d66066809c9eaf1c1c3894f558ba23a0a7a9c0fd05993a761a182391d3a189c18949f58ba227d27a8c6470d093d3e0e986430a613d3615a87ca9e9715f41814f498a3e1f2a7a3c31b0bb13d16119828e9e8708cc2cd4f41860e18c279fc07900491f5e2e987d69d4f3a9c0db4f3d8de21c0a79dc06d1e7301a424e4f3785720bfa79ac0cd07d13cce2a685369e63018c21a425d84ba166a797c5b70a753cb62da836e9e57178c2cd4f29846a0c2a793c07d1c810afe00d82be9e4b15341ba85469cff39fc34f4f238bbe151a790c1c903b93c7e1a883809e3b1a7c75982fe9e37177433283a50766151a78cc21903e53c5e09d82ec9e2b0d8c3b580509e2716cc32586a486d316d41b485349e0b08942b44ecd8c6e15443384ea984420bb211bc28f052208dc0fb4e9f8e921bba598cb310fe139d609d81069cc308e418547018dc61c02724c5b90d492cc615b87ca83cb086c0f247ed8c8e1a1a3f1c2230ad11f763778749053d1f6e111856c8f031e043c684628faf08a42bf47d586a20e123e7c47b0cdd024601380908f9b1494782478f8a421e3a3e3c65b1d511506290854084ff1a6c13f475f82f61d7a2ecc6930bb11f1601c8b3083eb010c0fa47c384423b323ddc13505d91eae34b8e9e8f4b0cdc73a479988ce39823c4c0cf1c9114be28f852e81ff00a407f453f8a4214fa0ebc02b03ad076601581d883ab00ac0ea4365805a0d921b1c02d06c50236013808c811f009c04741138072044a088c0390221045601c8114821f00e408740a3806e028a052c037014907b601d81ec83df00ec0f741eb807607aa081c02902050d9e016836683b700ac0ed4101805204021bec03d06f90dfe01e837e8d671a3c359477b8fc61eaa37ac7ed0de90d3e3f6834e8ea71fb43a947758f761dd239ac7bb0e691cae3dd872a8dfb1eec37e47478f761d1a3b6c7bb0ef51cce3e787328e2b1f3c38a47098f9e1c223a8c76d0ea11cf63b6873c8aff1f142bf477f8f8a1f0a3bec7d70fa91d3e3eb874e8eef1f5c3c4476b8ed61dda3b9c76b0f311dbe3b5877c8ed31e943b447498f4a1d2239bc7a50e6d1cb63d2872c8dc71f74371472f8fba1dca38ec7dd0e391b863ed86e08def1f6c39746198f9a186237ac7c70c310e7e3bf839e869f1dbc1a740518dee0142377c6f500a11bb637780508dcb1bb402840098dca0022371c6e300111d9e3b3876d0fee3a0a3cdc7e30f36128a17ec69305f90c0e349830285ff1a4c17f43018d260c02251c691094514c628f85309c131a5c7044ebf8a4e3afa77ac5af1de939be1098e6e9ce3010c7384097819e025a74dc5251d3539ae0228e6a9d2308d47484e8b8d2a3a2a788c5cf1d1910060228400820b00c40824e4580623912721c2251c85391e03d8e4683e7010c0f941f7808607da0fdc04303f50e160228384870f01141c34383808a0e0a1c0c04507011b0e34b86c283bf00cc0ef43138d360c4a254c69909511aa634a86a8813700bc04d4099805e0262084c031021102b601f80ac8a97149c2a54e35806238d208cc0410231) (ReplayFast.packedGroup 6 0x9544cf9019203610741c1902d072e40bc81587dd181e0b1c63b502f807a00e461c502d8422338c652803d07221f7605f87dca05714948108c0b0a5a284a810c45902fa243a4cfc52518d2302462e8ffb0a5a267a805d00b0b2a10d42fe8267013201ec315859309520bdc80fc4c3145712c456142f7925a12ac498404f94520a7c0a4866b0a4a14ac027806b00da0ec41d482f703c2042c51590210cda407a812c019020d013e514829f029219ac29285270a5208fc1b7902508fe31bc673802d2056159480a856b044a086411185e5190a01a40fe8cc3193232ac085812b007602fc61187dd058e0d7c027502b88fe14942958cfb203640ac0f0902d0bfa33fa816ccfb190a14b42ca85250b76099c26184ab08b220644bf8c230bb23aaa815c069021640a622c8c22a04b28a414f8149204a40a481590210cda19ac177901ea05716ec14f81490cd61494293861d0aca17dc352502980d2042c514814918de308c8148cfb202a08946428cc3058e282a814c0690216308c292852702fa409e4b2855112c54096294852506de19ac293852b03c215ac8128ce7190a33ec2968ac6a04b11f429385250cd615ac810866d203e408c17b81352039408e292852716b615445ac502189fe31c280fc4ff18c528a62dd829f2016052433585250a4e14ac2948ff91e06070c0358069026604e40f0856b06de4074515847d08fe2d6c5148b590aa24012515ca2b19f54076311862b0a4e14a423a8e5987f60e0a515c52519ce32146618c230a5a0b1c4cfc45914550a7e0a4866b0a4a149c29585bb053e3fe48008fef1e06070c0358069027207842b585930a4a14a41b783e5133e39646738c8519ea308c1ea852d08b22c8a72cc66d09fa32fa4cfccf709fa33ea3a2cd0119fe19b4664429f829219ac2dd8ff5053e1d1433585270a4a159480d8d008e8b162c29285270bfe181415283b30ad50a7e7fa81490cd6162c29285270b7608fc72c829f0e8a406c301825511be267c49b501ba03214942938b050aa22bf24cfc5511269265e2928527133e15444cb50198a4a149c2ab855915f51d162808cf68937149c29581f6853f149429385650bf20ecc2b585e500d207f4112821909360a7c2808cbe853f117409585011952325c05f829f08de1d1461d871505aa045272cc66b0a4a149c11f8c6d2032402472c8c6b007a406c2b285f9202a15ac2f28c6118ba01a40fe8225018600ac24d8c6308de30ac09087dca0374064292852918e20dbc63685930a4a149c1f28c6907aa2a842a88aa2a03331b42c985250a5601b41d983ab03c231c41f28c6918ba14b41ea8aa09feb405c7fa8c6ea02f140427f8cf4a02b1494295821f03c1404e675845719fd4046634845718dd403e07e836118354036292852906dd402e02d806501a2035c3e650098a4e14a423583848fff09d414d47fb8ff61ffc0374a8d99fe33e42818c7282930cac30e85bb0d4a052436886c7151a24ea803c2d518552a3618a8a630b2618ac2938b0716262a3419c8ea10fde1d8479b8145029612a45744ff589fa31b22ecc0311fe905262dd81490a4a14ac2ec89671ff240047f781c300d204e40f090072012130c48d50098a4e14942b2900509862e92803c5270a4a15945c48b7b145a2e0c2a79005990e30941638cc4a003016c02e81c2974b14942938999134e153c4d049678a4e14942b28b071276225c57f8b0d0a9e0d322ecc1490bb2238e40284c310f5176630e85bb0d4a1b142ec8148912b04ec085476b8a4a149c44a896686cf01443b58366912b25942a789628bb3176444e8ba5127d176647185250a4e176449b8939126a153c2ce85c9112a31c433e8c6f09fa19da44ac5c90a0219da2ecc5d9112a2e9233bc6771d59176647185d9114e2e9626184b11586055c75548a78a4a149c02c80570ad11766293834d098617642a78ac88bb31494563434d98e205ac0be8ff718b2309402a8e4482930cac18a85250a4e16ec11f8af5174a3b2436888a71266222c5778af115122bcc2a788e3200209540a48ff718e105265798a111266164c2928527029215a41d883ad07ca074654f84cd158905262938af10a4a2bbc44488850b16165428e81fd0432052419a833b0516278a0a4c54f0b3a172432a8643056e1a3c75087f30fe21fbc3d6877f0f961d8429785310bd217ac1a685d905fe074406182990292051c3718742a00340047fb867f2009238e7fc88e2914f1494293806100be00bc2b488a6a00b188c30e88df0d163fc4085900382fa06045e548e38c4618747f788e2a00331c45e88ff102ea061c6218e451811238e47181c31fe21a2a7ffcc790a5a32ea471cfef1e05237e46f8bd102d605f45e78fd71795237e0c08175030e310c7eb8c0891bb262c2a7898c914f164c2928527006a237c46e88e307da153c4538be507b633a27fccff9027e016c0e14ff782d63fda74fce9f05313b2630e85bb0d49056e311861d07623b220abc15b02ae3a3a7fec21d03c13fee6318c5d058e30227fccfef1f412e961958a8912662bd42c9862b0b763fe40a2814b1ff61b142548ba49ff718743524ff995ea188c2c58af90d8a1b0c0d48c5a9fef31640be8181184a2f947fac0e91fe701ec7474ff18a4a149c03580690ad13fbe03280d3019a1f327f6c06503853fae1d885fb1fd3035c2194fe78c96))) (q (ReplayFast.packedGroup 6 0x9b284ac74906fd1dd63ba8480a11b05b48465093875a0dba848c3a707093f7e0ee8fdf03c1423e1d58494a11b01d40474ed3823e3b4c088508b844a01ba827c1210422043c174875d0e313d5e08e8f57209d38263658e089ccf0374733508980f2031404c4f95807a3e52843c00d002a01ba009c00b002601ba7d9cfb3020542161ed808ea107018c033849ca103018c03282eca0ff00f41a58f14a0fb08942b54fa9824a3ea203ec07d00fe166a832c3af026e41927eec27b0145084e1098fdca0f70fcc05250478052411a767c02902520e648234927924e245c18d899a86fb0d2c29e837c965b03147204b1f875e144c21a46f99d9e1be459684c1098a2c7a767cedb0df112e676784b920f6133c2658944a0f712e44af84d1163d12e625e84b50972250a83cc0df02e21164387507788c2044283ac0df058e03fa839c0df02e204a422a907182021e4c240506f827a041a719c0671c6541b60ff81c503b13d5e7ab8100a0d710cc21685af07d9399e0be81b91cce040271bc0d71c6d41a603b80a28ebf1d7c68381691a1d013e2dd861d009e1ab2833c461187d41962378494a0c72bbc2a78af0a0c3020474748dd91ba262282fcc7912153fce72b8ff2a0bb0fcc559505b807e014c14982b0a0b32a2419c8a5a98f340b463c8cb30592304a82bc0b317f941562f38c6ca0a738d46155051981204a46374b778aae2dda827c0dd021d4086292852715fe2bf4807c55715f52d0e2a78b428727403c674839319ed3b9e8108ee7190d41361648f68a09717e42b25049825a049461150478fc21c2c0805045806600bc13550438b2a149429581e104c9410605c903f80ea023281ec5250a563e2281dc13d09393e7e0358f9ea073030c05a8bfca06f044461d503587560dba819c0d30272070a818c19b052540b68168c170586302a816c2c5058e31ea815c0cd03854086105820518e9406e016802b18fd403e1cd839719c90a060e28280a01340240bd8169180d402660b816518993ff6292852906e13fbe05c80c117c125264a5855112913b7e8118b5e9d9300a40168c1a9caf004c02980989af3316c62c4c0584420bd25d2c03b006e2fc25c1c07901592dee72b81f68fff179c3ff4b27964e32b41008c9a964f083c1028c8a964b0e948044b2382860e9424e4a4d98d205946284a478bf63c12520cc1d08c2301251fc1650293037c76f404f8292013c76486d305dd265e28c86a4829318742dd86a50292144402749958a9e2c32449cb7b0a9e2e0a0a9cb27164a15445914149809e18742dd89670292318c0278153199122160748108869b153c58341538a4a149c3698565198a054c5d289970aae15644ca4153830205f40b58bdb18263ff46254149809e16ec11f834d0422054c51f812b029219b45208d79148e221412d825502fa302c6078c230056144c610839b0bce224c3ee4a4782920d342dd804f148235e451f81530a4a14a430e8e49184e0dc40bc8ceb17ce31dc12d82c71911290630e89678daa1a920a4c04f02921b54764414982a6052402786230c3a259c72486871fdd259e3698966947f054c1a6804f0a4a149c6398c090da61b5462d818717a2096c12a8ffb18c228fc5238a410a9e293251fc5250a4e19b4637851318da179c51f8a458aa229120a9c34d009e054c63986d30daa259c33690019ec231ba0a9c34d009e04ac0a986d30daa316c0b58967110a19b47fe850918ad3ff672280550bb1316e6bc8ba482a7013c27d861d047e3924085810900c60064074809918b62f9c0b381529fdf1494294837112762bfc50c8aa7201e2b321a6c149069a340279cc929125a0d8449a4c779416284c1b08a06869b052402784fb0a4e14ac36986d51e7200c41a6890b1fde38d40fb8c769ff33b540514153817201d4046815303713fbe018834d18e201a408380db01ce30fc095896703760b8c7d6871e9e7331c4612817d1216259c0e8c2e31241052602785250a4e3b2436986d50ac9013e2c985250a4e16ec0a4866b009e074479c8ff91fde31c47fe856b07660ec41d68c6f18da31a41f283d508a62c827fec069021607442dd8149009e3ce47fc8fef18e240547fd8a109fdf19ac29285270a5640047f781c300d601a409c81e10ad640145084ff9809e05242928527176b2ed45784f39809e149c79c8af09edb0ea48064f3983a216ec7fc81490cd62ec4638804f0a4a2ed62a88aee9763149429382251eda15aa4cfc5250a563ff246fc5250a4e22264c58551131122160da88df03022f8c3368bda853f0a7c5d7855917690a7e2a88557176107460e8804f029214942938933110e222c5778af10aa23fda0e8c04f029219ac29285270b760a7c2b583b1075a164c1f281d112650a7e111822503fa0a7c0a4866b0a4e14942b285e5009e18742dd823f0d4a17dc44288891422267c1718a5a933f330c65f8c9f025a0e643ee429f829219ac293852507663ce2027c1490cd61494293829f009e0ebc4cf8f399e7215aa80cc3fd0705402e2968c689af3149c4cb8557126d31de61f8c9b198a0b544904a29823e04424cfc5250a560a7c02783af029219ac24e806903c2050c09b811b1ec214a41b78a290c3a16ec3528d79133e31dc7ff8cbb182611640be89629af331c46128ce9200a408263bc5290a4a0dbc6bc85930a4e08fc108900b07da) (q (ReplayFast.packedGroup 6 0x1fc427582af15aa10e423d8cdd0f951e2e8938a8908c61ade21d8a5b15f2194c31c83390572186418a8b308c9f389c18144639512118c2788ae088c710ec52d82b908c639dc578864f0f16296c32984f509ee2b548868ab288c710ec52d82b90d261adc27a84f70d762b54559846307761e74251814b1265449e8938af68f7319343dc512b8b863a32888c08302c5441631c843922211dde29385651a01116e23d84390c721ddc3be910508b53e3619d85d1045a3e32882d1050f9d0b062ac859d0c9a18e43f987f108921eb43be8531058219c2224c5590a3e193434786390fe61fc43d6877d08921f2a894c5cf15652cc63478fe715de284428f8b310d65118e21c863908c63a6c5785127899e24ca7b9c5cf0d5d3b162a88f4e975f0c7c11585a91d8928ee2ac8bae88c7194423d84390f1a1df42318f250f9d289618f8f729447288c51d840d144944964a383611311448e2d686c70d4944862668990a23f03347d04d839b06187a88ec66b08ba11ec1578e0ea23705747ec46198d1e18627e2c7f11e21367e44a8d9e8cdf15647dc84530cdd3ad63b18eb48c33184430c87cb0fd63ad63f88fc48c2315ec3084a019d6a128a35ac6970bc21ad20b0c2b71401057e0b0815f1d1d446634b85e11c9d442e22587e4a0d7442c1894f6380c200d4017805b20d63d8a88bc41d077e0fa288ac6bf03653dbe7b781c2a21b11ec8864185830a3462794c32b1e5143ae86083b321d5444e1a18e609f83194c7e045478bba151a888c6511f061f3a1b9c3ab06e5443e01a80330a7544361bd8462a21708d419946158af6185417e510986660c3a883c39b0de144162a6835d0a69440e11c8341061d44063308546889319bc2248fb8a1ff166413347358e6a1c5a87ec65321f925de2698976a1fb0ad422550fb896a133c4c150f98b6a14e274dc5211d3503ae0758108a1ef169c29747cf8c721f3a86ac63921a9193e31c864ea1eb178c1e3859aa1e701ec0b150f186de0f9a3e7c6510f9d43be0608ed2a1db03dc0b150eb80d215ba874c59d0ab217a2873d08903653a6e32d87ca8c9f14843278e9aa1cb177433285489b0722146c1444b8c72112a871c3ab06d54386019802f04c539362d78e4c9e9b194c7a64ebf8cce3afa86fc06900c60aa286ec2210551436e1dd84a29d4b171475247bf8b3a15647dc87bf0bd54366067809ca1af16042c783e49d2b16e474a4efda1ae05f477e455f8abe19842a44efda1ae05c46d84d119dfa05f40c08d10a1af357c0b58d6aa1ab194423d8672a1a715340e68536a1a301b424c50cf81a24282866c40907cd432e11182b2a1930d6c31850c581ae0aca1adc35b088918be31783070951430e1f383eb006a3a4a74dc69108761f22178ce9b0a6e0bc429d50bb8c9a195c5af4fd984720d041894fbb80f6026a7c4c3c31ca53d1e7c28fe49db308a47834eb38fbe15e486147e98c86156485642698b7a3f647c482688e7b0c9411482971c523c1c39e87e89cff39fc7414427884e3b6233dc67b1d663d1a18bc2b7062e3eea5bbc55916ed42b617186530ce13f462cf8fd08eeb0e543ba4e67823e399a080c129020141fe1c5907ea0b7015c82d50438b06410a71fc5251c7d0d6602283588ecf19643b34ed381ca3b4a7dec5cf1f7918462ba86108f9b160c3e6507b8572431283bc1232175040e09381029d8f01047635075824e41d2241c0b70905419605b907a86fb0e5c1be504d824641da7f9c1ff20993ebe0178ff29ecf08147d74f65862e3d9a766c3251ec9148e3278ecc869f148c1a75041876242b27fcc50720c93da60ff8f689f7316747dc4f8182ce4102252c5cb0949094e10d82529eff02dc7c047c581863dfa2a0c6550a811eae08e87c483eb08540fa47a58bae1eaa3ccc6930f490d561aa87988f1308843c44741816a0a747fc874097071b4c8534b2d80f22cb21a8c3a106a103160628b829e3f0eac8064e6f87423c7a0e3c1c71cdd39ae1d08e6aa18f178c05582928ecf0ce43b386b0a18b08ac19c82fc9fa339fc7e85071825241c2861c43105f915ce2b885731f1943061d9849c9d73088475c509b86d6426c1b750bf81a2027285ec5b90d5942ee23080e5022542e601c81230de1176e03680670552176c15950b7840a14b40e281d6a16b192429b4f7781be04a40b88f76a167033c8504103858e040a858c0d5038542be768808e930f2e8c4be895f0982261a71bc0d51e0502161118e3681070214041859aa15b17ec3ed4ec782663b1a3bac77506c542ae2f083470d85429e3238e4885230e8c1c14289852216441444fe78b663f9a24bc7f7092d0f8e34c83e300f63aac03e4f2da14e0f923d3cf2d07d514163dc87a70a0903b609c81071c8a03b425450a180f639025d1d0a1095612c4257896a96cb25f45b284cf174542a685489610996251a854c4d1099e2c82853c5bd1c820f9a3c7c37b0a9e1e3a852c1910951428e1bd85510f1d3d5e06e8f56a14342844c884b512c1428625e84b716e5427e3f0879709093e460608fc8946b19b41638a3481ef03dc7c8408f80e6023a84ec51903853fb60348fec811f02c4047509b8b6a14da126c24d0b3542660e281eaa12f0054006813d075e01ba3c9c3a500dd120e03b907a83833e540e0410182021e4c24140f18cf219d4078426d8cd60bba131c2630b12) (ReplayFast.packedGroup 6 0x1d4a3d1cef51c151e762d791168ccb169c7a745d78a2e3f4a2bdc03b1f69151e09290468a470b8c50e442d875e10b2249c6650a8d113e21183eb07ce3e741e090930f8d1126211860488871e743d187cb0fd615ec180431b8ca60ae4349852308920c6c22785d705c6124c22184c3097e24322ebc47b087218e433585d68927113c21c831b089218e4329866b05721a4c1778b31171e281c25984d7141d113e291831b0926288426689108637112429186390ca619ac15c869316620c6c22182af08fe12ac2618cfd089e10e437a87d121aa0b8c2788912889f0c6c221847f089219ac29182af19fa130c31c865305721a4c48882e30ce6383c3e987c9089e367a18dc4490a4618e4329866b05721a4c506843908f60c6c17185d7a1aa1f4c3e48cc719fa050c86882f286370c6c267890a8637283459884490ca60ae4349847b14363c4c509851f063644142eb8a16941b2cc42918a3309270b8c22485230c72194c33582b90d260bbc4978a0d198e124c3a584470de928ce48884b709ae28ca5c7c2e321aa331c7c14b318a46075c49f8adf143a11ec2494b0f899a2aaa554c4b7099a2a724bdc4cf096a24c22ebc54d0bad222e5c784b712f511260eb8449096a133c260893f1262135c2314449889213c422481d7127e130c26c8462889311243b186c908861f0625584c312611d8e57584b71279175e2eb87c68eab1b243678b0e8e9b130455446bd898612fc49446b38b66443a355c5590d621f04226452389d613d422444938c72194c17186bd0e9a19ca226c5c5081e17a2224c1d715da075c25b893e863718e4226831a878f0ae4776431b8a3e3e0c3584317845a0bf216dc5a11d490b662e2840f21d1075e24982d90fde1d840eb8639125a1acc4dd41d785b21fbc3b082db1202075c4d842db9eca41ea16cc2d9078e16ec16d86330d590b6e18b82d90b760f1c19c82b90636118c22486ab0daa148c17182da8a471fc418b84490a460c6c231877d0e9e43542698a0c8a471d3c32982b90d26222c35e87630a3e24d2224c2d9078e3f9a18dc3170ca61fc43be847f0ce60b8c5984317847e24b450581d78fe21df43aa83390ca60ae417181d685b7284c2248a1685b30b64291831b0642242a16cc7ef0ec20c5c3f8877d0eaa0ce432982b9143624f4171863b03af42b416d82d9040a075a3b2c7611d2e1d9266ec4bf15512c660ce9030943f103c2f647f78b8617a222fc6990a4e177c72741d78fe21df4339874f06323e341658619059a075c22f87190f551d967a584a28e5b163c1f646e98c7642b2358c6371f8d193e2078413163118462098a1e8aef15dc49e41d7838a075a2bbc14b15d515d63f587f70eca1ba421e8e830aee128a291c6530c6a1ae2252c55709490f1e2ba83c70c76282a0ebc7370e5a07b429181d6878f0c543298575078e193c2bc86110d61193e19c8e830fde1d8479b892d02962b0a1e3c3150aea193c17183390572194c75a874f059a186421b8cdd0af20f1a66ec3391d061fbc3b08f3702e224b2327c57514150f1e18a87670b9e15d4329864f078e2ab2308c7eb0fee124a2bac5750c720c5419c865305721864308843b141d15d618a857519b9259e2d6896699bb110c3088b318986242a3b1c6390ca60ae4349874f0f961af421d89308c2b15e4741457589a618e419c865305721a4c2ba86b10c2a15e474187f10e9e1f2c21c8a0c8aeb18e419c865305721a4c3b187eb0e9e1fdc2ba8a0d925e1af4506488b941e284c21d8f488d6f08ac35b457588721f2c2ba8e828ea7173c74146bd8c720ae474346b985720ce42b9869f1e4a39fa35bc5c30ecd0c5e19c86b3062e2472231ca5b0887118c35b834508862b8421d8af90d1e1ae432986390cd61af418a893314220bbc17182b501fa331c59846bd88862b8421d8af90d1e449c35c86b70ca6118c31c8e3915de147c1a089e319ba1fc47a68a1088872be434786b90ca6118c19a866b08860c5450882ef05c60ad4663911d08962b543f884e722523a0a35cc6b70ca6118c19a86390cd6222c18a893314220b8c15a80fd059a1d2c3a88e230ea61f6416c90ad21aa079c2a68ad51d420d0c35e86b913c615240f48af09d432be436e8ea11d7e2bc2445c78b08871adc445888702ba110a35bc9330d6e12dc57046b789e22a2435b831515f2184450846b7a24e1adc57084631eaa2a7c26689329eab06a430f4e7f8ae639fa792c7df0af210c43584e8785c603f418c82cc8cdf18e433745b18b621802713c74f0595382e2d78035005e445c7b14d8b8b023e741f683a908652d4e2e185cf16a53616020803f0365337619e8f548c230b8c19c82b90c9a1a4c75a861121f91ace18e907a8c9f0ce415c84a9028a193c359444988923f92598c6f5166106f61db85e91e4a0fda0ddc1bb009206f265acfc11f9d189e09a8118889b11342ac8e871f71118e3358a5b224e1a54231878b1266284417782e301fa32d466e8af9067a278c275911b055e2b5431086270c5a11ec0758d8a996b19ac4998a5b0c72337457c868f1c4e0c5450882ef05c60ad407e8d85196a0b347b0874b1c16111c7e04e278cd6118c4998a5b14220bbc17180fd1b0a221408482bd06193376278878a96631d2c166478b95c212dc49944638cd6118c3c58ae11512296c57c833905721a4c32986390926)))) (q (q (ReplayFast.packedGroup 6 0x3bfc1774c0d9eba2c425d8c22121892e1e5888f5d15252c4e8088c08952702a46748ad10152225422c8c24951b14b46424a6f9a0233ac2968c88947f3e1463849f18a5a2c0a46ac15502b23a3a45ccee5162921be5498b12908310a44f540a9844a02a47f882ec8ac3334c6668457182d0a8e51f8c4881532ec433f86830152291c15186230b16164c3158527008200fc02288f5080e11d445c8eaf11a90a8e5d8867f0a4e14ac11281f7193a21041518525176219fc34185292126404c56842a381522ec42b082251cbe0a8c4f548418a4e10a66cf8a6681532ec42b08a8d0cfe1a0c293852b044a07dc2c585250b0614a43028449083e10a41b68ea50152210472f886f13e22e1c0f48a6e970f14942948bb10ac219fc546858b08920db411285830c0a10a4293852b03ee1a0c20f8ea50152210472f9013170d27c629285291762158433f8a8d0b1611241b682250b06181421485270a5607dc341841f1d4a02a44208e5f13e121be64c8c93181a115c56848418a4e010443788f5108240740f488d5193230bc2308c9481532ec433f8a8d0b1608942c186050b2a3c24054889b084d02a62948bb10ac219fc546858b0c5608942c18605085216547848e5f0a4e14ac0fb828b051a188c316861d00ba3c040d280a91ee12a365468af8948f14942938a46951b41ec5d8867f0d06149c295822503ee2a347f54a478762291a7f5c58b0b2a0a2c8638feb21452a3683d85270a5608940fb858b0b2a42b454685fb03620a32546cbb10cfe1a0c0ce8a8ca15b149c2928fa71e09428e58c8a8ca11703547d0507b8a5214948498bb10cfe1a0c293852b044a07dc176813b193a422c83d89f1a02627c2845cbb10d0619fc2948525212629be8098a6ea0f7149c6cf506b80263902739ce7302f2059c6035061844a269282ac2230c253d3e292852b1e9d40c65ee83d919c9404e8098c26a0172f44630824318b93f9662e8c6305863192739ce7318113f3e1d986129f8f017c02d82a89f73019c0328612983331f465b82c718313ed6311861d0d1617dc34443e187c20db2238c5270a5211c41c24c7598ea14b46494ee9864a3ba27c5cb870aa22e2a7c2d00b18b93e0e2028e6a949714942938a430a9e292a7b5c1d313952f9e6448caf04862f9a7b2cc8919920b1c6134f638a4a149c03380650ad13a9629385291d493d7629285271606153c5854f5b93d60a5c4e54f558bce32ba7a9c6230c3a1a1c34585090db53d46292852b04a23d3e10d81de9e9731c482a8c609e93145c7814f378b2614942c1852907523cce1f58370941b31a45ee8c51017204945064f2b8d120ecc3f14f2581de418277cc3b30ad13bb68418d17875e10ca4d6cd1715e926961d88612933b26b44ce855113493b762448f509a2f118c5ba4a2b945635dc0c08d16945705f45154ec587720eec54b4e8d81a64372065c3af01952db67468ba3130e130c5b64d3188c62bd2515c1871a611f065158ac48f171f043c549bd93c20a5c4de430da0d60c323fdc32506521fea2b1c5610ac601ba705c3b71f7921ee2e78e0a84d70cbc135479390f621fc0374765808a1e4a30ac5bb0d59182e2e8860a8aeb16ec19582351eba1ab2181c43d0aea1d9418187ef0c293ace21e90da934f253c20989a69cff0e8c1c246eb8cb61baa30cc4390cae18623d0c51f0b4a1e8471d46138a4e14942b5460f8f5a1992305c6130c16183c7c5460b9d06182c30942bb8b3e1a7a11dc2bb04760c4a73dc07d012d1bae2e58e7a8c2f1a8c79985ea8c1b04244428f5a8af301ec01245718c2e18342bc85710dd60bf2709c5731cfe3acc34f4445878611126c9cd9308b2384a75fc5cb2145156e2ac855116090d7e1af855b0a5d3ad625784c912bd3a961d383828faf147c3eb4ea18b320f92549c43f14cd29a654981d714d138ae0ae8e2a9d1b13244c3447f88fe118a3ebc5a70fad2e265c487b88d6319343dc8f6b0d611ae618f86b89d0f2b342558af49c9f3be487b4e4d8cb2298a70dc54f1c3538e632c86b89c4f130423145f38be6166a5c4c7f30fe21eb43be866e970319347c287b88eab2ba42ac8ae28d9f1b3c87d875496f32de45c485511701224e5bb889292f72b2c563855915991d8e3b18acf125a12f4561476392f61d8a160c2c10f7119be326866e874b0e941c24e0f8762422a705c64d0d5d360e36886a48f930ad432287c8815702ac2034c158c06181c2d686d88f9f1f3c7b58e8c850307fc1404c1180e6028a5c7c25521652cc632386a4961f0eac01a803f01923ae256fc09b013a3eec86c8f590032018c0838efc8fb3349c0c38d6c8a470efc20e83e4887f19ac5988b15127e2b4421f87d905de148c50e80fd15be2aac30f8d831d162214261818315f214446b64adf899a24fa3ecc93f0ea31d2c568443f95a224fc21f874b896e2bb221fcad1127e2c3c18a8ad1143a18e449f8523056a3d4c3a887d90e9638ac21f90d515bd1d2e18a8ad1143a18e449f8523056a3d4c3a580fd0cd60bbc4428c11182a130c7e08af908722e3a6cfc1e916152cc6598893e99fb389c3f24cc784723caa5c7c4d315bd2cc62678ad09467075c18d8ad0944313645764a0d9dba3e02224c5af0891281e06e90468a933a0410985489223169c76247778a4a1dda34cc6991c9d243634c90f48fa71a6472647538cae) (q (ReplayFast.packedGroup 6 0x3c321fac20305aa07aa17ec58b0b2a0bf414985cd051d0bf65fc8cd704f601cc05883f50e061ccc00385270a5607ec64982fd186e039406e82d718a2306c0f58203020a32ea17ec0db011201040d18c511e1a037c0188c1a84f7149c295826f04f60bf21fac5270a56028c7ee826f05fb07ec64942df816602fc5f941f984322692098c551132902a62b88131066a27ac054858b0b2a149c71e903d051502a616f83f514ce04c42ca85250b06149c29580a905a20bf463d8c8f16f607e217ec2fd05be0cba054c2df07ea0bf4054832f19650bf62b882fd13d515c65338131066a165431683371522227444d88d5062510c62f58e89057510a616b8c3285c333141688c9a85bf0b7c53341318262299a0acc5f905c104c60ac89eb02620bf644d84468263149c585865d0a4a2c0c16f8b150c7a16943468429052a04c418a851d15220ae471d87e70fca1f7c3bf87cb086215c417e822b13960a845888f5d0bd5190e31185250a4e187479586868b9b149c2958543842a07da223c73f0086111a13ec27d18c5111e2c58595068223bc39f44298852111c2e6864305be04c418a81590b16165429285270a562c0c54885a50c7a0ae42a1828d03ee0a1c0fe8cad18021dec78e85e500ee1d023bdc77b10dd150e21484470362150a3bdc0a91ea5173621485cd10a616542c58f090e7f18b46cf44478c86111c57c84c9127d190e16f8b148b9b0b7c09884290b9a190c0a282df026216543168313065d190e2ca858b08523c2416f81310152149c2e6828b051e313c71e8553183117361a0832e8aa700c42958529010203a401245438b161654145828719c1111e2a680a90c4618744378f5d0d0e1b5c588442982b227aa20ec1ab01f10b867b190ca85bf149c585865d143a160c30e86a50a56013c29281e30a3a0ad4581886f139607e432186d117822c447ae8c870cca19f43d48c850dea111c56842878a4e14ac10c81f6826305645ba841d0262332a0fcca1d1ed62c0a098c131035e30d2098c131015232cc29285270a5600e416a8121191e07dc0fd828703f207f410c8bf71942335405a88511486292c2a98ee2826302a465985270a560b7c0988c8f03ee07ec14381f91c7a01a410c8bf7194231e466a82e11c8a3132170c0771eba1d02098c0a919660b84292852b05aa30d42a1842900d204c40f0902c8a8702a465985250a4e14ac29480e7205a40540f08cd500da14f46678117070910a60d08195035631346328bf7016641a476a871f036e041c804441d87ea013c50e89cb064624fa1faca1d162a0c9c49f43b9985e30fc29e8c388693311c61482d5189509f68038c5e82b3149c295826f03f605641a4884119210566137827d02b2149c29581fb0152188c30e889d113621bc2148c47127e05ac62f80d312da437c155856303861a1c28b868a84fb227444d88d482b309bc29388410a4e14ac13781fb1922056418283150ef625b42938b0b0cba17344378525160609bc29581fb19162f0c2c5858313962e1c11486d1162a38ec3d087e70e7e1ecc13e8ef70a8615341fa8603157e13bc20e8aed07722aaa3bdc86f0a4e2c2c2928b030152188c30e86870a9a3bdc3d7877b12da272c3328a1c92db164c315804f162a24fc25e84a915d905662ca862d0a5614a4188815902aa227444d80248ac3176402990a0815302a42b0896d0c46187478f900d0d0a3dd24b6c96d11da02a44cf8ee70ac200d478f900d00b201ac036838907520bd436b8c0d1936321c67d8cf7007600ac27d851118e204b47fb8f90970f3d6c588496d8ac225b45bfc52506a125b62b088ed0152149c4b68b7f07520eac5858b231ef2140c57c4b7fa01a15824b6c561201a25b4027856111da02a431185270c3a019c035806d07520eac17a86850da20acc7d08a931e962efa591cb2319d92a4e5498c6a873b2dfc1ce839b19e92dfe7bd8cfa96eb149c5854b2399ee14f464b4a9398be14f463849f1879e0dc24d7c06b201915864cf85250ac22c0a4cec397073a339a45ccc7f20da324a2b0c8b91e2e15824c9c1430d020bd245cca9311da31d429388b911ea14f458548b98b16160c0548b870442180c300806d0a4e14a445c8561070a38d480e48ed8a4e14ac10b45618a4e2c2c5c385611ee21584549855111da25b2212c58b0b26160c2128fd50c0525b64ce896d135e13044c9499d933a2dd42678bb8933b13242618b8c91db2a4c5c385250a4e1b4436a8b7f15ea130c4ce48b98d023b9459145618ac22a4c5c380a90b1614942c185270a5617fc3008fa70442035c7a881f71172050c4768c75161614f447a889b0ec922e60548a93202622e247acce30a5a320245cc6230c3a1a145bf456195262e1c05486230b16160c30e88f51e022a4c5c385950c5a14942c1886f0da2158409d899f05da08840828265062222e466689f118f5158647a8a930a4a267c568856116063fac63f8c1b059228727f5c52d1f17321422b8c0a9ee31b5c4374f018c021a14602813b20262dfe29285271f162dfa47acb870152162c2c188f51dca141c2ff4ee58286162c2c186810a263abe602860291eb050c47a86811d4b0bd4036849c91eb050c5498b870152162c2c185270a5614a430e85ff0c021a9c7d3822101ae07dc84380131c4a00943b288f5193a14f46794d9f91aa3f62644c6230c3a) (ReplayFast.packedGroup 6 0x189a0d7c0a501aa06ba039c0a501ae01cc0be8c69035f04fc0e181a18a3233aa039c1af03421c1c292852b00e62f74017807b04a62e3c63f8ccd05920bb4634812501fe036c06e8e8f008230da039c1af00e602e40588c6903ff06345fc4073835e068476881ff011a01cc20ec1a717f107fe052823f083906be0d08ed118a206bc5ee816d03fe11c465241ff817607fc81f44718dca31440d78bdd014a06847688f81047e07fc652841d8442035c15985fd19d506be62882a9014a10744cf8c7f08e206bc103820b194a291c6744471814a11c42398ce910a61972238c0d1005e339c4ce82fd071e33a409a8ce3044a3762154c03b0551107605280d103421c1c7d085151eee339a0d7c0a518a2037c0d0870718d2293409280ff133e31fc1648ccd035e32941108a470f1217f464441af98d204946288029017e1bc438181af17f241a413a82a991da324a0d7c02f01f618ac316852b0a5200fc03c8025035a03e2052c1a10e5203ec014862b0c5a14ac2948ce5035e23b4649803b050202946528201055231a4092857119ae11c413a8bf9007e1ccc39f802f00f21074012473f8e660aa44768c93014a3294100803b035e00a45ee81ff14191cce0528ca511da324c014803b03421ca41408201055231a40928ce5035e15c466b847104ea06945fc447199ca11c40d78ee28ae3080401d82731dc611c62388cea85530aa40528ca511da324c0ce8cd704e6162c2ca828b0b26160c1f2890506b305c40c38c511f1e2f72154c0a5194a23b464981a10e520a0476880cd018e2f745fc81ff00e602340b6819118a107fe292852b047e090c7c38c7e814b0684768835917f20aa45ee80a518d207fc2b89031011d15c60b6818f18a107fe0528c6906b22fe41548bdd00e6068439488ed19260a04768858b0b2a0a4c746823f030e0232052c35917f20aa45ee807303421ca44768c93050200ec0d78ce51da200a4092857102f231fc04781ff0de21c8c38180a5081606e2154c35917f208840d0872911da324c140803b035e00a42c585950a4a14ac30e8253019e31fc0ff873304aa1e245c782a918a209bc14980770e7e31a409286f10e06028a39fc13f03863d641a08fbf06611cce295852504a631fc11088ed192606843948707199a0b247f9823f1fb601ec62880df02de03fc08e87bb186d0d660d08707007e267c63f82ed18d204941ac802f00f23a3c06d8741199a0b240bd80fe86b300a44768c9303421ca4140899f18fe07fc0d7803b05da31a409286f10e462f740bc8e6485033394292852b018602dc05e8ca517f22f743a082530ef6333463f823f1fe506be1c48280834323b40148c93007606bc61b811d0342197437683590e7e33921acc1af186e03741ac8713075e0e8c3998ce68e7f030c0608ca50dcb31a4176c221027e0bb21acc1af186e1c4c06e86230c5a18a4293861d0dca339c80e83590e67413467146e5835e30dc38981430f56117428384948cbb149c294838905020bf42398ce9072239646714473844a1a0c4d242fd8712188c31686290a4e1874673838f203a1972140c5250a4e0a04672429d81623042140c3990726339c341907c835f06bc09a8c93050209cc7548ca48503324c3a182fd194a08041408ce5018633ac14e84718a4a149c2f285e719d219fc2b2428199d6324c17e8ca5040200ec01485271c8633a442984710dda02fc05a828088e30494634851921150bf611087ba85bb030405b828198d2064c5fc41eb880a11cc1c341a18402081465281a119d106ae01d82050dd90686292852719d619fc825419597f20bf46088f9301fd021e60d85cd1926149c043903d03d231fc163891882b3021c0ac82d5032a30da0acc1a1108233a4675866d02b106560ca819319ae09ec5fc41a199d6068416e86230c3a298c2eb868a8343034c043826f044633ac2fc82b0810f021c67541598bae339a043c47119d2021c292852714ba297c2a786e50bfa2982043c1eb02b200c4101803b0b261654292852b05aa0b4461b8cd70082039c74787af035606840438c6917f23144129812b050241a480d8f3c88e3149429382230bf215a41d886e505aa0b4461b81af835e335a0f5c5250a4e0e24675873319d20e4c4ce839101ae17f42898e4b19c5056616e86230a4a149c30e903d03d60b5461b81590712214c44e8ce920aa1f8c34485fb08e233941c68ce282b305646754281816606ac5fc41598e7e31a481e81eb05a2335c60d8c7f058e049c76482030076149429389cf142628541428bf901661f84140875b047e0bac0ac88ef8aa233a244ec5250a4e0e24429873319d1214e1c4899d072221462388ce28e7f40f43d781eb9836049c1018c7f038a0b1c0f586f70eae0b92372c203207a31fc0e281eb0dee1d5c3728c690e7e214460d812705c9214671a903d18fe1b94634873f040607140f586f70eae30dc09082e48e7f0b1c428813918351b9667280c1025631fc0e2901b040600ec292852703d61bdc37283890e7e0e4a428d03d18fe0b1c60d81c51c6a041c61b80db05aa04841fa8735021d210633585250a4e412c67547af85aa0b4461b819519ad1dee03c8fda8e8301e404b473f99d61cce11185f90ad115c67a88f4f199a08fc0bf808c85fb022417e81a90ae119761ac8ce28ae3036c62880df01ca306c61b80310082))) (q (ReplayFast.packedGroup 6 0x38c054416d85f20b5c48f40e38a4a149c4998937126a24e42e48ead0b3a153c3f98ce90efe3d8c7f8867d0bd2070c673850318d1005e00b8ce901f6149429384b115de2bc42a78af2802f33ac453858b0b261494293867d0cfe339c65d812f01c633941cc8179194a1f8c1d38f9f19c631a4281801717f2101c82e401799ca030400b80011836154c0ca8c5102da05a41048ccd1ea231fa0bccce50a4e14a410680c302f22fe40ca816d007a00e467181eb186d06562c98583004e2f740bdc3e5211105e667280c3041a00dc0b69015203505b60008c1b1cda0a1c0b68c9281c704bc7f88f63114e000460d80310a4a149c1d88e4b010a038c219856919c632941ff8219043e00f41c78bf91926406c05a8e6d02db0b5471a8c3682b31494293866b0cda33a4099c5f70ac9044e2a78ce881f7000460d811312fa04cc02780fb18d205ac0c08c510ac22f72099cb6502272db40008c1b009e03ec634811317ba1584628816b1261044e07d8c69030224c207dc5830002306c2c981390322070c62880cd01aa3cd45ee903102ea2512052cc69011b04e48584075807e154a039cce3000f149c2948e7e8003001c000807302fa31a2039c07500e62f7406680070002164c2c181a107ca0d6203ac075194a067466b807317ba03342c585950a4e14ac0e18069026607dc61b8c9305163b82039c007000205b40bc8c5118d2063c0398007000201d40b68c5102f231a40468c93194a32ec2c5859519ae0a2c13982d113a502362c585950a4e14ac0c7818d051e07ea03ac007000201cc65d85270a5601d45ee8179011a31a203ac0731976149c2958075011b05642a18c9280eb001c0008c69149a05ec5c78ccc802f00ec01b8194800f01cc65d820d0412329481e8c7e8003005c67280731976049c0008c3701ba01d45ee808d01fe1c2c003872b035d02360398cbb0a4a14ac16382c518fe3334043c25b03c501d60008c3701ba00e400b8ce500e632ec0938029178e162c29285830a5602f400380ff058e0b1463f903d1cd240540f18ca5192633a41c98603047e013c16a85e7012229f414d8a8107a209dc13887a0800f037401c8ce500e632ec09380290a4e14a4382870b0e221f841c48393071a338c1c2845d02260b541438c928003005c67280731976049c07d80290a4e010404680a50eb61c2c16e800117f200dc376872900ea31fc163907501fe314406d800703aa07640cf8bdd0486329448c808705ce2104477419f8a5614a4017857880eb005c67282dd011a00045fc8073207a329401b8cbb024e00a4292852b1cd240540f18c9319d208fc3ff4001802e339416e80a50e16023402080731976049c01485250a56067c652800118fe00cc7928c5101be03fc1628e69202a078c6668c9319d208fc12d81ab17ba3b4403a4001814a1c2c0cf8ca5002e339416e808d008201cc65d812700520b1c83a80ff18a200040038f250dda00bc3948bdd048607520cfc073197640f463f9075033e3142052c01719ca1cac05281af818602dc1408ca5032b2fe46498103842a0a0c74c40e18c06179c58640a58052005c672808d00e632ec09387e10076324c0398cbb0a4a39a463f82c70ff902361c48399071a21446734017814a314406f80731976049c00b80ff0e0e1c840468c6901c2329405f81b681c301cc81e80a518a2037c65d8127002e03fc386875d0e161cac071852705d621042e68ceb19d222e42fe8559148902360398cbb011a05642e68c92811b023463f80a518a2037c0398cbb024e005c07f870b0dfa32940708bdd048601d2070cca5011a31fc06a80a518a2037c0398cbb024e005c07f870d0eba1c2c38280e3081200a42c585250a4e040c47f87fd1232245c85f8b2d1c8203840e78bf900e20f8c37080b512260ef448787e1093e11541bb834f073d040e0468c7f014a314406f80731976049c00b80ff0e1a1d74385872b01c6149c11f81db1ed2324c48c80e1050e33a2070c0731976049c2a882ea811b029462880df00e632ec093801701fe1c343ae8525207a39a46528c930f5e394203ac0750176023200bc0a518a201cc65d80e3024e03ec01486230c5618b431485250a4e14ac294861d058e0b1463f8ccd006640f40f09015002e078c734825b194a01b4674823f19262f7405d803b207e1bec3788f9510a6338c80c8f0e814b01cc65d85250a56038463480d502060b1c63f903d03c24054034909d0149040e0708c6902062f740d780731976049c0d38bf9031e335c13d8194835f02c40ff410381c231a406a90a1121e013c22a891d19ce130428a891481c30384059841c81c301cc65d812701c206da071c5250a4e07f4108820d19d232942fd83b10ad103860398cbb178e147439187250e8e038463f8073197640f4652820d024e00a429285270a5614a480a81e31cd20784674823f192601b47ca829919c609d41c183fd17f1038639187590e421ca4383812700520824163810301fe0bac1728001000e038c07086530c721bc40ea81d90dea169c3d4835e814b188c2c585830c3a33a4343860118b501ce67581af18d205f44968525126a149c49b80a51c8601cc67489330a9e1544260893912761b4449e407389f601cc65281af18d202fc0be81250552029401485271c86144c6748ce7041e267422a8a070de6411c61b845d01b6) (q (ReplayFast.packedGroup 6 0x14942c18527135e255c4aa854f0aa225644ad80e10bfd023e04f8b7f183a00a467885930b16101c13d80b7006e1494294808f06da0eac677812907361494293895712aa153c2aa8f9f09f6105a047cbdf005209ec1cd85930b16027c20380b7006e149429383cf011e3c7c4ab89550df633bc2aa81290de109ee292835119d9005e001809f000200d4311858b0b2614942c185270c3a0dd400b827501da3db42038cf71e3e255c4aa880d0a9e15444ac895b0bfe1a2c36b86031f3e1f0a13bc11d140d07fe292852703fd09d67b68c6c83ff17ec3f140d381a6038636b81c2802f000c2c983750b16027c20484071255000e00085930c56005c0018c4303fe06e463680b709523c7c63784fd073203841e7827518d60fcc20a87851daa120a13ac0b70a4e39ac1f884150dfe1e12070c1b918da027c2c585930a4a14a41b68067074202742038c6b009e03820ffcc4302ea2f42001c001000607fa139cd011eaa33e2138c055038507fe79b900c81c30fcc13840038002149c0018e6b09e61f52001c001002e06e400180e119d9000e00b8003000107ae2e4860880070334001850b1e05065e71687aa800707ac0668ffd079e07fc05b838d032e26bc0e184fb082a1e1c3c287151daa120c8328c571852000c826427184e22c6c25e8b1684e312ec2688b4e83d707ac0ffc1b918aa05c46108139205607ee2888cf883d7149c1f88e6b07e60386629817702e2333c60e8139201a3c7c67781b90c46162c2c1861d075a33c4083889500321a2c65e80970cda038465341db85a6413a0dcc5250a520ea41f041a18a2a38da082c04101de067a00bc0011eda06440008f1f002d01ce33e8564802f027c000858b0b26149400b8351080d005e6368c6f00e60004311862b0a4a149c30e8e6b18d60fcc00b819f01de11d4615846116922d2c0768c71152615445a688ed0d1503b629285292125005e00b8c09030e2f4200bc00101d2005a039cc6d18de027c2c58593008201140ea8c2b080e22cc6354017a01a01ac0834001802e00042848cea8003005c0008c1b01da04140748c5100e605ac0dc407399ce000460d8e35186e03b4039810501d2314406d801905fa005c0d081b98a1e31a2039c45d08c201ca0d0c123002e13ec29381111da61c6c05780bf01721dcc6528bdd090a026433584232082076a082c0010212306a076cce70002306c71a8c370246005c27d85930b0633941f280ed18d203040d080e900ea04147d78bf903722f7481890af0e410686672862b01da31a406080170a36160c2c983e50002306c71a8c3719ce13ec62884a902d612e476986d30daa06840edcc5b19d103b62c1859307ca005c0008c1b0c3a03b425c85110d490756311862b0082011423a41cf96d22edc5c284ab1755044e01f8f3e81c70ebc24a4017839e044c00b80011836164c3158527095201d45fc803701c631a405981d509fe339c6758b25034619f43408ce3186e33a465d811f072208440ed85d90086206c29e8c9283b72f740138ea683b317f47d241d58002306c00b862b0b2612a40e780310a5614a440b8e2e839f005c2c9862b095204148528c68820b000460d818117ba04142ec8cbb0082010c61b8c9305aa21620d0c5270a521174230909119c5044e0898af501c631a400b81a119ca140c67384eb055d06860718c6902262bd40d084ff19cd068600080fb1835044e0718c69002e13ac1578ce708fe339c0008c1b0062164c315852b0a5212a427f88bf1c5d03ee1d7903a81c7005c052c62b0b26429200bc001183606840528ceb039e005c07d80e315ea1b145d140e399d6005c07d85250a4e12c425784ff19ce038c36286cb0cfa266c4d181131351038e00b8ceb0d7e073c07d86230a4a149c07189a113321e94098856519d106860ea8ce5039e005c07d85930b06068467586c515ea0f9425889a683ab005c30e91230341073e00b85250a4e19ac67581cf0aca17dc36381a0839f33ac00b80fb19d20754673899d0cda32ec154899f18fe406c10581d9039e1afc66b8001183617942fe808d194a31a405f812d0fba3b8c11f824304f22f745968bf883b3000460d8ce903aa339c3368cbb027619ac2c5858319ca3abc0008c1b0cda32ec09d866b02b2140c7b78c6883ab005c67586bf01f6188c0ea83af03421e940e741a181f6164c2c181a083ab000460d866b207506861f281a0839f19ac62d84b102b1005e00b8cea82b31494293829e802f005c33581590db906be0738e8e82b3056400b80a901f606bc25884bb174615342c985250b06149c30e804f0d4a17dc1f28b33166a273431b8e4f1d5906be2c985830c3a06bc35285f707ca24cc2568928835f164c2c181a107ca17dc6754159802e03ec292852719d205640d788df095e266c2a889a2835f149429384b1097a2edc2a88bb283433b6c594415999d2005c07d80011836164c29285830a4e05645ee83ed034202346348181035612b444441ab8a4a149c4a441a197ba000460d858b0b0633948188603032a40cc63441958a0206044a34159809e005c335858b02b2436485f8c1482b3013c0008c1b0b06187435280170b260f942128e41003239d465d815920de339a0bcd0251c81005e00b8cea81c72bd425784b11355005e00b80e30da22e8c07d40e39d0e03ea00bc0170dba33aa00bcceb002e) (ReplayFast.packedGroup 6 0x32b40ed8c9e832702fc13d82df007e06d40608193195106d60be816b181e17646244193978a164c31585950c5a149c0d381b107fe31241898ca312ca2cb44a88925009e172c17d82f9032612a44af419392d614944b184a10f4104ce0d68c3080e71494293807281db1494293813280e717dc03940e1964a33c2049c5cd17a9000e1c887e08003000478f8002812333ec1058c84807723b401d400380023db400140298a4a149c3098fb50ad1000e00085250a52160c00185931e65000e00180010a4a14ac0dc8029018202fc0ac8cf5195201e41298097190633440c180ed0122308422a82c9121d02460dc8b2d009e040c2c9862b0a4a149c03a84a906a22c8c14f4029800600040dc90170a4a149c048839d05063ff41e7900d06a2016414c802919f633dc6788c2508aa259404980e706f6041420a8c590f0e1c247d4409388aa41c483980db033e3162014c2990a4a0004315828306a240347fe80030372024480b81b50b26149c0c984a9005204340e0851b01c204a414f85510a9e0aa436780a91d5a19543f8878d01260a8421c846485531dac36b896885430aa436b8985096a26aa14fc9a312ca12d44c04093a02e18ac2c984a90126070629285830a4e18744c388df131e360c46e4093a02e06d426f80928253258c761899a81c318743698fbf18b5024e28d852512e60a7c2a886d312f100a63158593000600040dc809105063ff430e900d0a4a0d4414c8193095201b402c9049202e00d4311858b0c5a160c293852b0a5203e423a802500f2024c20381df00520a8416882dd038203844b881290d490b7631585930952000c80b81b50a4e18744c589810a3612d44d181298da63efc09441c1800614941bd89550aaa0702168c95d12ca0dec4a842a199de307461c84551ccd064e03380590c56405c0da86230a4a149c082819f214211d481780db009e0a7c0c98cef19da307422a896512c61554767419380ce42840279049073a162c29285830a560b443018253054200a40c98fc885a31494293876b11ba24dc154c37b0552153c4cd8955096a13544bf42a99352256426a90fa853f1494293895d01c225d44b989710a9e154428d89770dae25e214cc0010506403403380590a4a0d4404881b9000600d47fb829902d605f4603429985364124315839d202e188c2928527020a428423a902f009e0a7c14c84cf17322e6c46985550aa2427a14fc29b02fa290214dc17d18450a6631185250a4e18745ad8b5920462d7c5ab854f0d0a1b5c5ae42838506042a0d7c041035d04a66bc8c5b000600042938c3f02523b4c22e87d4850726bc0004281873210543ca848084f702fc05c8bd6807700f401d8c9483df04ac661419383fa3a64773418d8c3a188c3458c0117fe2fd45f48bef08aa19b41638a2c82b3030482b4029805200ac605412998b233dc61f90ef01cf33ec8338cf0810332342148cb6802f14642fe86de8007000400b8081000503361698f56810303344d7808081c3222c26784b512dd0336292852900ce0332048c0ed0001020628881c28007000c00085250a522fb48498f6d18e2038462e820b005631b41cd80811e3e31bc0488c611e96030c07390b920a5039e06187871e3e31bc27e8419079e0f648448bd08123020478f8c6f18da31c401f80350c46149c29585290c3a040c62f8091017a2f4403c802501ce30ac0948c630d1619b416a8a7f1f062a4a094c081007e14a4295803518da024405e8bd100f200940738c2b1e3e31bc08180c90c4618ac29382211cbe0e846358a9308ea118456c409181c2040c0408c5f007631c4636839b18ba082c01580910dde1cdc0948c6318be31c4105852506a238d454981ef185504a61108f1681233c7c637812320a502066388c6d073630240ac8bd1017a024404081270252318c5878c6e8103038462e810318be00ec638820b005600d429285290dda3b440408c4313e24232040c10318be00fc295852901023c940128c2b01b615ec16b81a518cd0246636815917a202f46048c710736038462e820b007e00d42c585950b063d2c301900b04ce20a40c68f251856061c08e85250a5227c4048418d97a239cc4814159981206340948158831b31b4070818d0186064c630427598ce31740818c5f01b6302431585950c5a30ac07c82d7171e3eb4632830b0e0a1c9c1648ff301fe0c744fc41938206317c01f85290a5600d403c802518123174315862d035a30ac07c8b8f034a319463382c903120b5c483418da11231c40708c5d041600ac636839b031a1f843cb86f10f0e0f3c78f8c09073614942938c6f09fa115420c8b77090d0636292803d06a231aa0accf1f18dd0386638899f18c63db4311861d1e3e31bc345866d207a162c2c18f4b0c062c3200bc003002e31ca069c2251cbd03361b685930b0603542fa409f8a5614a401f8079004a18ac3168193031a03e2047c15915e9005e0cd8c02800700042c585250a4e14a4001801707e239ac047900d06e2424c78f83a9013e033428887c71e16316a066c0011f3e403204fccf707e633c2047c52707e239ac63583f304e9005e0018001002e023c5bf8c6a811f00047b685250a520004849809f0b16164c29285830a4e023c09c8b7f080e33c44ab89550a9e15444ac895b0bfe034c301408f813e162c2c98b7f080e33c404780cd0b16))))) (q (q (q (ReplayFast.packedGroup 6 0x6c463382d705f22942049c5250a4e14ac5de81b303ea2a4a040c02f0a5614a408940178126005c05d80b117e601e40cd8c60802f02f405c80ad000e01e4057800106ba1494293810d002e17340408c2b18de31c45498c6b08c22e544cf8f848103043409f80811e163012040c2210b1616542fe8b190561005e05e810d017202b400380b3012602c403c86230a4e187434585cd0102053c00b8c3d187e30cc1dc80fe829f188c30e868b029e318a00bc5cd021a02b40038017011a04420a7c52718de31c454980ff8cda29fa00bcf4f009e1734311810d0c3a1a2c05680070a4e005c3a28a7f14e63de4230819b17f502062e68623021a187434580ad000e09f404080ff1e9e013c00b8c4105aa327207fc6230c3a1a2c2928527026630f461f83b901fe06e2099c6230c3a1a2c0a78132810317345fa81990101053e000835d0a4a0b5464a8c9b18ea11843368b96815b188c31580ad08e904ce66182d519310446000861d0c461a2c2928527029e3e2c0998f79022233ea0a7c5250a4e29ac53689fd029e4012099c00108ae11fc5208a72817b024c05880bd00f231b40cd8bfc8173024c05e80b919f202f403c8c6d0176175c65441118a5a29ea05cc0af01663c0c05c40ff80020d742968c751ffe0b5461640c187fe3e6205cc3af0166024c05d80b100f202bc5f68c6107fe10cc2fe8c728167024c0598507017a01e4636851719f102ce04980bd00f2188c31580b308ea136c0a881fb18d902ce0498079016602e407f81110182143c61541118a1e31ba07fc00106ba038e2c9858307d9030627d80bb016201e4024804d00021494293850f17da3184635810d02060d2c2308a9306fe2cac5ca877906c21e4424040b98166024c05e800106ba164c2c183e9187633b467a846119ea00041ed8453163902ce04980b1017a149c2948007070e10145fe409381262f7c03c8bd1164a066c5e480b717c2001c056c3a32039024e03c8bd10126066c5e4409381262f3403c8bd1015e02dc05a8be117ae143c05681c3021a2f945e586230c3a01ac09f8141203a40f45ed868b17c628d45e940ad816e2f8405a8bd700f22f4428784611fa62f8a049cbcd00f22f4409c809308ba11845f1850b015a2f2405b80e317c1024e0498be1016e02b45e4409380f22f44000834b179a012402680ad179202d45eb810d17ca06445e780e502221c5c3b6837f0a7a024a056c07903362f4203cc04d000202e4059813300f23fbc5e4810d02062f945ea816517be0d2c29e80c1179a069c5e780e5015a03fc1bf8749145103fe0b28bdf08ba11845f18507075e032e09e8494815b01e405c80c1179a01347f780b3179204cc0818bd5021a2f940b28bdf0a7a02b4000834b007e02bc2938bcb019611845f183af1d7240f45ed8bd3058e0b5450140cba12a1eaa056c0010a4a149c01980ad11cd030603c80b9016606b45e440ad8a5a2f4a03cc1330182032c0ac8741007e040c6688c9700f203fc0d680ac81ff14ac2928253190617646108ff3047e42ca056c0c1019630ec09981590206325c3a08cd10b2a18b462a831102d206c40b68cda80f30304065852b026614941298c8302b2040c64b803f005e01e474780db0e82012405785950c5a1c9c395870b01fe30ec0da8cdb050a069405684f706222e7a07fccd1005e04140d7900918420b2407f41b580920b5c7d640cb8266173405980cb036a064c5fd800102660434600852b0a4a094c5f7852d009a012c31185270c3a2fc429e81bb04da2eec2ae86850f6a17f43948bb1047e42da0ddcbff1802188c29285270c3a1a2c5fa81b98cda2eea0dac0b30196064c5fd800102660434600852b0a4a094c5f7852d005e02bc29383af1ff22fac2e68bf10a7a23a475c8bf505aa29ea0c9c3fb02a105961fe81508197069c065414f80020d7447a853d18e9053632c82b90605032e01f802f00f23a3c0998103021a14ac2928253008e02bc31680cb07fe02b4137827f029e05440d680db0002164c3158527185230b46178c39077207141a58f67151612a40a6873082a3149c2948290829f04cc03c80af07fe02b4142826f019600fc0178e8f01b6040c086852b0a4a094c024804b187e326c62c8c8719c206bc61281651a0217f40a780ff0e0a1c2c37b872b21323da4170823f1761053e612852b0a4a094c64382c9200a1e2466a414d800200b42928527038a14b4371814d174d04361d881fe819701e405780cb07fe02b2065c52b026614941298079007e00bc747862b0c5a043407c8103009609bc14280cb0e32053c39b8c47188a06d484c40cb81b604cc081803f009202bc514810f08ba001c0a882d705aa336465b904d044204ec0658cde82a3036c6488c9505a641346468c990442425a0a7c16b02660a141378079012e00fc0178e8f01b6040c295852504a6013402580010e321c4c38887370e3a1cbc38f8193036a324464782f9037605440a784ad095600141b141b58a561494129802f009602bc16b82d518fa32dc0e28221148e04ec0f6806f19c20e8c29e8cd883271da439b81b5032631f484c8c90836b323c84c8c7a83270be419f4133817e0b7c0608ca907fe02fc0608ca90002064c2298cab075e1164607813d04f60b7c01f80af026600bc03c8e8f01b6162c2ca80ad0a0e06c4219849d19460a2c2b1866b11da) (q (ReplayFast.packedGroup 6 0x2bc44b8239108638a43f384cb0f5a216c488866510ce156429385df10d21f4c25a8860822302bc44b80a50c9a03a428f868f021e2114714832505c60ad488540e9821e029405788970c6a1934347805d006a017c08887e50efa0bcc07488c110ca21341718325026619ca074c1110fbe388c0528897006600d408985390b5616d4094884502221f943be80a5015e225c31a864d027203a43394139815e043c192805f00ba0bcc08887e5014a225c31a864d0d1e00d409984cb10b504ce3a782e3056a112c1668457197104a63dc88c6822704443f2877d015e225c31a80a50c9a153433880e91089044605788970c6a043c2d4869f00ba016c02f80610ff5043e4128eeb112208cc05280af112e18d40178033006a170c2cf810f04ce411414a831505761f9c3bf85eb0a9a156429c888c821f02cc05785bd0207132c43a40af913202bc43a80f91106017402d805f00c21e4c25b880481f316e4017803501f103fe03a888c81f30f0c1f640af815e01d4446889701660d8402f805d05ea016c07c885701fe08fc159810305c62112081c02f006600d46f28d3b048637e207fc0a506c200bc019831b01fe170c3df8825052a08cc2dd826681ff21cc026882681f33bac41280b306c2017c02e82f5108a00cc01a81d31bca03a61718856815f232c47d8639014a1934347805d006200bc01a805f10d6213c17980af01d234ec6868bd908a2115c65a40e9919602bc02f805d05e6213c018803507b620846c340e585c60ad416540d39c461ee205cc0b907d90296052889b00ba016c02f80610f26139432f90ab0d8a221c2608898817b104c6f740bb8c923cba045c361011634d205cc3bf086502de6878d6f02ce358a052c897014a02cc438831b10ad02ce02e805b00be01843c940a580ba016c02f80610f2602942678804814b02942f083430472016c017800b002200d403080b3061e0c4c74e862d11321b1c36486a3016e1ad4147840309e210cc1f383cc816f016c02f86c706560aca059c239014a0d0c05b889901660136195804c816f178402e805b00be018473b8dec8167178402d805f0d8e0acc0d3828e815f21ac42782e311f50296436843f11f9028628f87b70e723c1a04fc6d11661024e2068e1a80eb192c359404d846616ec822404b808600fc2cc858f052501260aa82bd1fb1011e03480652139005e69889608013012403a8079001230ac00b802f015e188c30e8fa103863c0c035806902723fc43098029013e1a242fc80468093002400b800106ba164c2c1804b00ea01e40048c2b015e3c0c0048c3f00ea01e46158017009202bc00086230c3a30f40568453000e020461c804f009a42fc850868b079e30a476f808d20f2290203ac079001230ac00b800106ba164c2c1850f009730ec05b817b17d50026004804b0a1e00240578f03002e012c0498b2d014202bc720801900ea0024292852b015a3ec400381c300d601a40ef849b005204440c68133016a327a050c0170096024c85f83cf015e390400c90a100ea002402480010a4a14ac129810d0b9a3c0c0568fb1000e04440998349197a41e46094093809e0024040c0a500ef2db45d18b6480eb0024025850f015e3e82026c5830c3a265c7d0404b8012005c057800106ba164c315858307ca3d647c7804f095212e2023d03917e602dc6544009802e01e431585950c5a1494295809300ea002463680b701862fb463081030102094c3a080f9062222546328fe504fa27e41908906801301e403a8c4301ca024c34e80170092013402580af0002164c315862d0012005400c80f9013239041e784a9008e318405a8bed02ca31ac1a580a100ee0ec414380d318c609f40598fad04de1d5c3b880c505d20d8c20d8e26816701e400b809300ea310c07280090c5618b407c80af003239042c984a90d3a011c63080b517da028462e8077050e317c0e2816518d6318c13e83f50e6e1c6483b900080ef01e4000835d147e01da050c69d04b631940bb8c730a1a261a03bc62b0b2612a42928077099e12f45b340778d3a149409440478c56164c00c84a9188600041ae85250a56094c0868097147e31940bb8128801301e462180170a4a14ac0408bed016a01dc6308253021a31742e68193000201e4635834b18e2011c025802d18be2a4c0e280090dc61dbc398837d014207b203ac01700f200041ae85250a4e14ac03a8c6d0166067c0408043008a2fb405a8c6104a6043451f8a9311d102ce03c807518da005c292852b01d2069c5f680b518c2094c0008c0908b20d742928b8f021a319451f818912c501d600b80790092149429580748127005c03c80490a4a14ac04980b318da01d605b80c317da3184040807504a6069413a40b3802e02bc04990a1009e01e4000835d0a4a02cc0748c0908b202e45be896b0312319412d8a3f08e63fec51740b380f2149c0cf808100b2010c02288f317da2a4c05a81ff18c1024e00b80790092012c057800106ba14942c1852b0c3a310c07280b3017602045f680b518c2094c0868c5d147e024c02786ad0d4a17f43c482ab056609bc10a8c5f04fa043c39a9098812704340c980928177005c05785930c560064720804f09521d8a05cc00118de02b4229800716c2118463540b380f2310c00b85950c5a31b405b80c317da31840818b2d0e82317c0278c650622) (ReplayFast.packedGroup 6 0x1ac202dc9e300b6277c4ee81c509d227820e9c9dd038b12ac4f141c193ba10ec2ac851f0d22273c08789d2837b277c23d86b083772a9414b89d8837316dc85a41b5827a423a08ac2d3022905b619e816c8363196c1bd85cb077610f43c083f68017002c79241af8016111a0d6c00b11a906960058764833f002c213419b80163b1a0ccc00b1fed055e0058156832b002c220419380161f320c6c00b1d6d05ee0058e92804b002c012406f801601ba057c17b07b602ba0bdcd3707aa34d20b6c1e902d9043e374810f0fa105b63758e7d0ea5048e091846107e60a020b4cfeb0001059e1ec819482cb1a343d0415f88c629a20acc5c30f9d053e34d8cc680530ec4014413989823372094c5af089d044e2c78d8a821f18ec7e040ff8c763d3207cc64d1e8d035e016907e817b010c82d4085810a0ca419389b081770cac7f340b38c1e1fca052c00b02be3aaa050c4c91035027e32386ac8127116406e811d0e1d022e0058e0e810b3b34485406180ce01942b6405f8a7e1ec41fb405d875e076202dc59d0ca211f435540358b8a1dfc3c1840d037900ce00e802102c500be4018ea68023002c0378eb904461a1a007c00b01ae021475c868680170044005800f00be00d4017810f00ba153402d88f7115a0294475854f006623c202dc10f10ea016c412800b1066211402e854d014a018439e888c80bb00d444880f9021e211400885c7113221d4320859f00b6209419282970861016e005805b00be00d415880110272017203ac2971db1018601a889080bb0cbc8704035802222647788011017621d2019c1f321c900c635285bb0659004602f805d0022016c0308129110d00be019889a802300c436980110b5a2cc2008c0ff00621b4c5c180750066016c008805f00c200bc46688a1118e197c270809f116210bc46283830ad210342a78edd1c420dec45d402f8066002c01a883f11f203fc0188b83115e1b4c323805b00be1a942dd882b055a0a5c0178822806b00c45c1800b09ae13840458035106e12cc41d408b913e12cc45a403580be01d4030803109ae197c04f856900b62e0c270842f01fe00d42e9808b114a236446b83610125027e270800b001e004403085dd0179022e21d80310cbe03fc3698b830c8e01d402f80610ad21a1476e8477096622ac451878f115100c607f8031103a00cc47e84d711b612dc464402f805e00d40454031816600cc44d803106c212cc26b8113102900c626e84d70062204425b88ce8063018402e849900be01d40a7856f0142002c017800f002200d421c847b006216e47248e9507da186c1c0858f0a9621dc75f888e806300c4455809f0ab236720a7cef510e9044e089805d006200d403084d709ba212c24c88cf01fa11ec6cc41138066233426b88bc817b13741c0854a814300cc364889a813f02f4450403381f2027c08988910ba21a3c0a7882504520a5c03a888d0016016c02f82b1006621140e98de301423774191880481430c5435180a0829f03e404f81130016016c02f82b10ba200bc01985bb21c23a44133831510e2089c3b38856815f0f646fe409f813e226405786d511c6221a094c80509861e4a057c84500ea2234057805d00b600c4019805f00c2074c6be880501fa1e4a088c2b71f19028603a823f001600bc01980351f8e211444685a703a602846998ddf076a0f4c77740af813e044444c85ad015e04a441240af81f202bc4228897056e19347c68319100902be088809f113216b432380ae8223027c08888988227027c44c4111904a0034195831510e2211407c82b71f1a193444b40af8da21a9a052c033006a43e204fcef3013e02bc0a78113014a2ebc14b811110a90296089814f1de6027c00580a5105d044e00581131072133c3fc4113829e02bc2cf815910aa044c190880082b33bcc04f80af0b8600bc019833d02223f4414a831504c620920a7cef3015e179409c814f1049027e319863f0c7a027c460414f815e03e414b885702233bcc057859f0b8600bc01a8ea302221fca09cc00b00b600bc019805f0b7a08d4158826682270cec08941338fae1fca052c0a5105904a6822823510e1044e116860a815f02bc059410384f2340a057c0af112103e60058832815f02bc265887507861e8a05ec80901fa211a05dc5af1c4902be25a8882814b196435c409f806600d42da853a809b170c2f5400d8b5a027a005c0b3015e00cc01a88450016003444680750c9214ec2da81031131003641281d3009a226405285b90019029605980af00b600cc01a806110ea0d846f886d30da2221c21a80bd1121013641281d30a3e02cc05283251c761f9c3f287df0f5a1d3c29988570c8a1a3c32c82b50dea1144167400d815e2e0c04f805b005e00d403080b907cd002e42280b3015e029402d8031005e0034005800f006601841198eeb112202ec446810f10ea16f41348267062a0a5408988990d2a013402780f91706201443881631f6e220c44380fd10ee10cc0a5840f1ac9044e2ce85c3005e00d471d87e702231dfc86685ec817700cc01a80ba821f02cc266880481d300e413b40af815e225c31a810f01d2044442f88491c520c940e982e3056a33f2088c0e9015e043c05288970222044c42a8a250fce1f943ef87ad0efa388c265885b025219bc4344129805e00d43ce887b10b9044e08880e9021e))) (q (ReplayFast.packedGroup 6 0x71433e81731e063e3c844807f0926069488a407f8d9a1b1411c81730d9a38cc04c807f2112179458f801d074a1aec20386c50cfa438c142801b1f1e3c0c0e286790d0200e434b84771fbe0b4c03e825909e20bb4161402f900e00ba0b9cf610a120abc01c86c51c663c0c05ec18b047100e62f28039017a3c7c28486bf1c6605cc284804f075e3e8c276807682e7013c2c9862d061601ec17e40bd807214240e286bf009e3c7c2c585930b2a160c2f283ed0106064c12880bd035a09aa041ceab097100e62848082806f00e401b411f853a0a4422c8dd31b7e179c6e840f180ce018c24c4027805a009c16f40839c660abc33a867901e2020c12782611f1e1a5c07b86bb03d2166c7c483072191020e34b82af01e219e433a80f70cfa179435f86bb02e608cc27b81a701063d1414991191e8602f40bd835b0395020e34b8233038a069c7a2829304ae020c2cd811f094e0f3401181f682e71aec15786790cea03c40e2867d1c661794158818d09ee16f40e282af1c661a5c68b81f5050a05cc1f441f58b7a1a5c1aa8631060e07a20b9c0f7094e0bac1ad812081e31aec157869701e21afc7198173049e1a5c130859b055e3c0c33e8255038a1b140bf8207051607d41854207818a06ca078c13701e105ce35d81731c6617940c685bd040d082600f835a840f0b841f341b98412081c6ed820b1bf5063615786c509e21be20bfcf1b059d05ce157867d0cf21b141d5869702e6125402a817f21360f042f28e3305f2061627b8d1682ff1a5c125832f031a1afc186417387560dcc1b581b906a6092a05bc17f016e05cc0c28d5c85cf0b9c18741d192760744485430f927a248c485867b12090bee0c38d2c82032c9408042e58302344a156c2ad1ad50b0e16182e5142212bc50742ed85da0bea10ac21503e90c2e186832e8607193c5a8864f081a2cca17ecf2d01310bee17d818302fa365217dcdcd031235d20c5c2fd05f606240c58d0885fb060c0be81811a1d0bee69481871add0b562ac85571675097612e817d02d6359a12ec29d02e236e208fcf1b05a9047608f811c83d31a5c07b84f12221076e2f281db03d2103c4a0424b8496097216ac69721ca124c16a854485f316f41f542f582fa060468a42f38bce348a176c5e71df90ab60c38d2484bf061c697405b80b627920e5c1cb0c6108ae15689c682cb08ac18f8164849b097c12642eb8b0e43fa174ca09081e2842173c59f0b3a2c020d8cafb15ae2ad40d88ae285af0e5c1c88e188593049409582d6858b04940958d8885870b0c1648d91058e37aa161c2c9058a0b0c6bd42dd8b3e3f2c16e42e5944e292451c81b1146d0b4e2938c7905ca320c6688cbf05a633da16ec64105750b266f38d890592381a090cfdf03920b7201bc03d006d047608e8d59024235b2172c5e51446103c30842bd857a403c57f4209840e082216fc2df1a690b861d780b88597103c2098a96818b13dc06242bf8b123a8215ec55906990a4614e8dd51b960a4415e40bf817e0afa14ec2cb1ae5030e06182be823f049408f40c381860a72103c20f040e083416c8de885bf34fc2f38d3c800b00b437886fb07b642140028f1484130b6410442dd8a5618c216cc1fd1fc209da104c20904223782165cd6b0bce35d2148c4090522179c16542d79afe179c6c642a184120b1c15042d586ae0e02169c2c31426153c50a402b805614b41cb8366857b37540748da6824f0af457a41159aa6355408a8d4a823b049c092811d1b490b466588caf0c610b3e2008492859b13dc36d40039c06000c70042cb9b86371c6d1839b01d1047e095811f1ab50afe7bf87c51aa10af62ab8a3a817302e421a42b58b0a165c1f541bb837626e2156c29713d10aa610682a1824e3ecc175429f881a2aca14ec0b51a9d00de01b8d4881e303c408c4003807a000a14cc9bf052e278a148cd7501d236a2143c5af0a450a162db86490a690a0e0a0908e8387031c0e142818d2e16342c286950db21b6c33e860284fb175c301416f9886318c6048c65058a05bc485427b8b06164c1f4427784ee09ec10782011bed09ee13b8df3040a37ea13bc203042208346fa4275836e3b5c05141a5826e0692136c211220d05fe05b817f0ebd09a62908557021d05ce0b781731a1102de68f80b684c738cc781424388b20f6c0c38942848309041ec83d51a81090670e83db1a8508fe0ce86c2847324cc116c92d098224f2113c1190365088e0b88d76829f06bc0a741ff82f6394a045c13f01aa022a0b2c3bb0b8a0592080c5930b16101a06ec46101ba04020fdc9b3052e2742055c5e3015507d60e581f683e7160c35241ed81ee18c415f816283d3104c205895883b726344a3840d12a507666ab829d1a85074e0e98a9514f20cdc4fb41d383a6275c19e8a4e83a70cec19c89d4838b01b4034849482230c6408841c18fde10f41dd879a837b03140d941598c8a0adc30c406b80d63cc202dc5590b3a18dc28f8835106205642e281c113d61a3c326805b13c20eec7b987f30d622e043d6877f0afe04bc29785310fee01341ca82070482104474f405b93ba07044f5805b09a606f20e0c05b09ae07044f0415980b6276c0ac84e113d505664ed805b0ab227740ac84db13bd016e4f181c513b60b6402d87bd01a627aa0e2c9e3038a074c4f041c589ce13b44ef89eb08fa) (q (ReplayFast.packedGroup 6 0x3f5c00185e50066420c03880771e26072c8758021022e3c0c81a80bd03c2033422c80c4817b13cc776407189e600cc038807680ff2bd40af89ac80e31794776800304b20f9c789824115422a9c5558b89153100ce279803309163f5c0018071031e3e5c03b8b3100fe16ec057cfe300f70324702825d03b501c601986630006119c03880f500ee1a543f68b310b0603ca038cfd701b2098a019c0030bca009e21590a700ed000e0d381911fae13ac0d4800280470b640dc400388da13cc2f2800300271a8433c86de8007000c2f281868007008c05f848b0cfa000c02080ef08d2004c081816300f608fc0ed8237047e00cc0b190e300e202bc0fa81b70e423b440f68001210a2f82009c165035a43cc05e40038cfa122c2358023017e047401b8467038e000c06181ad0086395c72d83931e963b248018b271d4d000e011848b0cfa071c246846b08ba00cc871800301ea3eec37c8695009e398a001c037023a02fc06c823f004e076c08f81b70e3e1c4408a82370006058c06d903701ed000e0db872500e2004c13a81fd1d4e000c16b817e846f1a5437c41c788ce05940d680bd01ea0a0473140bd817a0ad487641ad8d363d020c3c4f50db9008e279802282071a6c18381ad0c61008e1d785e51f323e8c2158eed04e619e40d4846b0cea19f4081802303120a0c68882791a0a061c6a3410380460624141817d1a22060408140c38d360c1c0d68e6280470a2479182371ce2071c061802321350a0e14184b1098627b2141c9f3096e27ba139c173031103360d480cc818b387c0628dfe84d724cc35e892c84c701dc12f90a71f1e28aa12fc0771e262cc42dc85bb06e602741208943128e12ac4a241cb80f64284195816283131e2c49640cd839607840c4817d0a02033212ecd39030e3602066cd9b1c2e38340668dac84b33c4c1d5807f06e507fe0f0824303fd07d616482c483070b540fa41778a2e175c0d08f9702ee060c69081871ac9060e0c181871abe179c6b3418385e6346a0bbc17702ea05c4689417782e205d468585e71a29044e12c8113030605dc6ae42598226060c6b7420985960822127c24f20c612b4571854f15c9093e550854f154509360cc8c708497092c1268d19030e3572126c17502e23422124c24905f635ca11fc173036a179c11f824982fa0b9211fc173036a179c17d829c812b02540e44239937e2a2435b8a5a844716742d189c0842b24a4209893283eb2d0c59f41bb87661f6a0dac2f504be35d2018c031065d062605f81cb03c2399c11c401b83ea139400d41858286125200fc4f71f45006e32f801f003606a4361858109e20932089c189030605c46da40c58bce387205bc249044605ac6b4401b89ca006a03fc3e70b723c4c1f583c106dd006e2f28e33030a006a03eceb5159d006e0e28ebb055e197c00f81c50bca42ac71982b103761a5c7b0807f016e098c06284f109ee044c19a86c1068a06d4720801b00fa16e42da833103be08520dac01f049e0aba089c2af0cbe1b0c0d98137092a0eac86b40b780fe13dc27885e5055e197c00f8e33047e044c1f386c3036a0d1412790a7016d093e2de824d966201da11fc2af0cbe0a0c1f7823e849705f40b581811a0d09260be8223844636ea11ccdaf1b56179c6d640c38b021cb205fc0bf0185085617381c905d226dc6cb4209853e2a7a103c6470d5107fe69c8d450bce350a0f0c1e11b0101fe03f81f589ca0aba0f0cda10bce366a03fcf6100fd07260f081c91ae507a612a90d88377179429385251df209ca057cd731a5a090c6e8407f8cbe007c2f290ab09ca071471982b1037613942788e33003e13dc32f90ab03d21be45988f130b763f0c04e80c90bca10ac77e80af00fe250c255894683d3071400f865f0df2191c77f41bb89ca098a064c5e5053226f425681ba8023032400841e182fa05ac6b241cb9bae37220c1c17d030605ac6b141b1898224b20d2c4c109562baa00fc4f7003d06365028a0b13f60c6c50c41659e3e05ba05ec3e7003a0f143d3401f82ca3f5c28482af0d8a059400f8e331e06428419980bc82cb142415786c50cf219f435f801f031a3d840b28b2d1c663c0c2f28d171f56442405bc331016e08e20b2ce331e0617940e282b31a2e11dc27881b3026e069424a849304720eac1b4825d012a0afc8848164831b14240c6417f84f238520b9c2ad030205f4685416f8b06164c1f241658362153c54589c3156e2c240b28ae4812b3bf42f3825c80ff26f405789448073240414b8904803f072c7b0801f0d9a1b142f282cc803f00e435f85e502e601fc34086750cf21b340e280990d7607840fa80951e061b1433e8697047205bc00f849302fe06947a180c5222907860d381e10b2a126c82182931cf107862de869703d203dc78c81fe803f08e404a8f0302de007c062911900ed007e04a8f030bca345c0e28477003d05be804816e803f179434b801f049239e414985cd042a07dc7a18699041218c200fc23905da007c14e81c982e236da00fc23905da1a5c804801f09e20b0a00fc1e103920934011801f088a18c20fac17300fe19e433e8697050a0f7c35d8e3e80ff01fc0e5c509055d01fe3668e3300fe04f435f81731e06391471a90e68317062c54f874d1531062e0c58af709962b120c5c4bf098a2b3a04cc05900aa125203fc6cd1c66) (ReplayFast.packedGroup 6 0x195c08a8117007e01241a0911b220608ec31783cb0792009201fc035022a2b146988647055607fc01f83351d0a1fcc3bf80eb09de072a075c15d0d3638ac0ce8eab0c4a03ac77e403f806a04545628d310c8e05742e184ef0d5e1fcc3bf81cb0b720f0c85e862f032a0c4c02c80570086014c02a816d0b2241ac219855f007d00960258024839707fc0ec411782ba195c347832b046a07d430f860d066a3a1427787ef08562b1421c8a1103da082407e8c1e822b2b545798657022e2bdc2e1859f022a2b120a6cac5099e2bda01aca89006a03163c58ac4806b2be40a6803500ff0034038403595aa01fc0e9814d0c8e00d40eb81f30d2a013c22f8fb715663f143498ac514222bc421c82b70c8a072a01ac035137e0c740f9403583a6053406285bb009e08cc486803483db296c3e48a10806b2d4c32b8e8303da1fcc33085df15e62a7c55985a1006907b65798a9f15662bc41048e0a83a701c456a814d13c6195c0f681d31d061fbc3b0864703ae0f1c52d41fd82d6128a0eec2b70c761a4c221416182963aca018c031040d0536544814d17222ee45b98a7706720ae40ee86190c8a28f20a6caf9029a0c8406281fd1c720584709420f8092041a0ffc29915e507f631f8ac483eb0cac7af41f384722bca0f6c5c313e90786195861483bb2bdc1908a8883b32acc16d8a9e83af0c5418e8615137d058e000852502c5072e29087cb1d3619545c941c7974212ec59b416d91c2234443188e5116e05b441e40af841e02ba0e1c00106ba09ea0cac195095106ee15e8afd0ab62c320cbc1b9081e065a0dccacb08f22b6a0dbc61d0c461a2a0d2c87d08f222020cbcaad08f22aba0c8c5fd0db502ce2ac80b2831f42a459c912116e5061e6c9845308aa363a0bfc3e31c8105de0688f8e82cf2d8c53a831b1739058e5778ac506c22a7a0afccff09fe31ca0a6c6570cb229c20a0c4c30257131c54c4127950a11e4541411f8672248208bcaf712660c9c50841158c7e1822081c16b1b9d03de07a8af71266133c5624085810a24f44e48323143503d611684c909862b3a079cecb029a2992015c0010056035c64040ef961a29841718a1681b721bc5438a5903ae2ba206cc3dd0c09033625884c7165d032600083db07aa2f8203ec1a500f9030e0008397071633c205bca5305c62822053c7eb092d00f601e833280db0d04155403d854a0a9c03740138026003406c401389d6000c3c58aca80230ae415b89fe8007179400180130a4e3d4400881bb09ea00041ae85e50dba1ddc53790208023000c00980b70916123406181e90bca149429387e31fa63d4422e80110d0200f4273806d049e31c2036c013016e000c245848d0186179429285270fc63d44008868108ba3f4c0f4803d09ce029c0368fd720060852036c013016e000c245848d00da030c2f285250a4e1f8c7a880110d0211747e981e9007a013c15581010c5a09fc196403d80020d7429285270a520e0c01e830303b628fc0b590031c8a059c5e7403d80020d741c9802d19ee32fc5f08c6d19da084409583db00f200f2036c013016e01b406184e90df1030e000835d02dd01b605b801300020d740018f510bca1b6c03686430f1209ea053c5250a4e093c67b406d8a4a149c2f286db19f200440668776802333e4000835d0c461494293861d0bca122c24680110fc604045378302802713cc27a80d9016e000c2f280a704ae095412880131fa63d84077826a802701b41f583e700261b7433e83530756426a053c0d90d2a11b47b0846f016e000c2f2845d0ace0324155848b0c8e09bc73180a70d4619f40798e8101b607a406c85e50006032422e80b708de11b434a8f610ace122c155826f014e19f43238e6301e63a0435180db08ce030c0d6832c81873f4c7b080c281e7086c79040a78c8e3f4c00890a703d228ac0ed80a681df082412440db807e3f6c73d801d206a435a062d05915f100fe06283ea802300fc00840cd824e104c0c140c98ace420c758849c818b0f0487840b78bca000c1d784f31fd1029e6cd81d9032e36b2028caf508c62c8201ec03d0dda0144397876f014d02be105821104ee39a46ed40a786960d941bf409580020d747d180e3085501c657a8463158901b612c83e680bf08740ee405d8a260172005c03f001500ce3258616801f0ebc00740278b96017a001c003112a009c00181431d49009e01380030d0213ac03b90a716620984840809c804f009c00181430066430424e806d07560f9c4c980c48067009c00184eb0d021a0c03b8259214e0312013c00302860ebc24e85e509d601dc34090a700e1000e7b080271f2e000c01984eb016e0622019cf61014e009c7cb85e509ea1b7433e8003012a00ca053c5e5004e0ebc2798fa280f718740f940279ec2009a038c4f30855009e27980d9004e01c42f28f1304b20f9c066802700e202bc001848d03862cc42dd825907ce13ac06480a700f502be05780d989d601da057c02700e21794789825907ce033400184eb00e2009c06c8b310b7609641f3819d015d036612c83e71e26179406c80c9019b43ac062c1ff01890326125825e804f01c427984eb0bca009c776407180e20504064800309d605dc0c440c98cfa4302061c24b04d502f649684bf126501c6001824b006713ac0c44003834e13d40014021a1063bb417e400389d6)))) (q (q (ReplayFast.packedGroup 6 0x136407981a90ea21a3c789807b009216b44b3800d0c42012c02685cf0776019c211818d025202dc0308fd90626053419a84b71d062b1c09989dc80c342840788efa809b12dc556404b8d362ac45698ae915862b8c018847b087206340948ebf15ca175473d80d8809305b400c80f3002201c426c81a90ea23c4c26c804b009a018403185cf096e2b2c5058acd158e02cc02440678976045a018c0311539018e4d889c7138a26ec16089c080c32ae45048abb155a0b0455a404d941e2b9c5748ac305822b8a025cb830295012685d86ae806f282c56682e314a900c62668ac2803301c4008816d01e6006402484d90da61b544378fe7028a00dc2e181a9029a1abc3f887ef0efa3a5c01883411cc2188485e8109141e2ba452c87550dd100c63f9877f028a00dc7f382230b8600c402585eb0eaa12dc4bd404b852e02dc4de40498a2206a488184d90daa0aac025804902e205d2025c1130a1a1834085823d1efa3eaa00cc0710a22006201bcadb15ce2ae40e08f108033004400c8309060a05140a7807102da03cc26c86a3062a1b4c36a81a905de05340258089165a42cc7dd90cf21420f3c03380bf00c639140d1811d006e1424030807f0136170c35787f30e761dfc0f681bd00da06fc391804d1362271c17189b4809b170c2d180c50bda0134418826c80c30444147828900c216fc0f382131d021abc0dd87f30f5a1ecc2a08a1513862c14583803515f5026e03f89bd033a08ac04d89bd033a08ac3f8877d016e0a5c4ef90d513b902de25b89ba8097053c0b680710022006407984d9035202dc08a8885035e1b4c0a682ef06120c140aa81450d461a8436a81dd01de06f42e186af0a1a069c3f78e9702120fac7ce83b5009605ec14984a303e210dc33481ac822b05b403886d5055622140b940b7829e05b4038801100320c2418280f309b21a8c35081a9110a02da084cec5094612ec21e8a9a80ff2b6c57389e714c201fc55c40b7852a1b4c17781450daa077407780b70a1a069c12481110512179c10981b505e2159205bc6d305de07740de86d501de0674115809b8fde02dc74b84b7077607f4251404983ae045200cc14f00e200440b684d90d461b4c36a81a905de026c08c8019009101b605f8dc31b4637146a68dc1096e048a033ce6f07ca0f1472e80671c810126084806d009205d2084c2ab0ace083a024c0ef0a1a361411d81bd021206cc02490c28213074c14b811500920422036c0ef068201b40d9817582ea06040b58d1a82eb36c40ba8d24836706f411584b714aa0b8c0fd41198352046400cc0191c82018c0854019803204220b8c11503ae2b7a08cc119030205ac68e411983b236ca04dc16d00e21b4c0a682ef0d461b54008824b165a05c407781bd0b86081c04d81b30a1a1abc0e487f10efa07d403180cf02323bf4024822b0bce12dc0f941f5829a0bbc0b880ef0b861abc3f8877d04762cb434d8f271c820c4c00c83c50c5a04642cd80690ace39c477e828903ea08aa103c16d00e21b4c1778171037a1b540778011068201b477e819d04561fc43be81f5896e07d20fec43d158107d628681c90bce07ce52a86e903f505c60b8817d02d635820b8cdb302e235b20f6cdbd02fa35fa0a7c071029e05b20eec7d902fa060468641d982ea349a0d4c575065606a430a86211e51075e0eb89bd052e074a0ebcae709762a920e9c4bb13710676895819c839703fc3f841bd941e29641718ae8829b195c0a6419d94ae3a8c4ef418d8846164411e8fab1fb611220b6c07102cf13643b141618bbe440204dc09b013a2cb400c8063044d04462ef828e80ff0cf403f401180e2138c00841039466295202dc9dd0222282a018c05b13d100460088031096e2a0a018c011006201c2062c5a3052e08a4123403189b22a1a008c07109ca004403884d90062040c26c81610062063426c803101b60c6432b8aad15860314566410382ce1d2c5188b8b16de2d1c18c810282c32b0425b8ad281b712dc06d40318da6191c018414f8da621ba051c70101450536326865914e5052e08b84cd09762b0a08bcaa91531045655489dc8207194406240f389c601c2008c07109c601c427280f300e213640088b15151e2bac56e8abd0fea0582008c4d9022e12f451084bd09b22ac4569814b0ea61fbc3b08321065e004408a82ff1c220674081414b8672296208ac6d701b501fe1dd843d0ea61fbc74b84a303fa05140b881751ae201fc69540f380e2139403880f309b22b7425e84cf16a903ce03880f3162a136425e8aec81e701c408a8a8f09b215dc0798aea822b01c408a84d9022f12f45434115822e0c8408a8e38822f0c845298f110fde1b9c08a84cf05762b2a08ac63f0c82282a062c43d029607740b0407f9c6a06f2038c933004b01c4012807f018a0d14362865f0d86160459840c5804a13dc01280c509e201c47048347022a2b52062c0c509ee0092062cad51512009403f8117018a2b840a78af515e6052c21e8af115660eec0a6414f8d8a197c8558114829b128c3cf84a4822f2b5401284f7004a13c408b83470229045e012807f1cee1b14038411595122b845598a5b13c6052c21e83bb14021e6203fcaf700fe0316278802480ff12f4570402592662be4012807f029900960128ad4807f0efc0a74025804a031201ac5590cc90096579803502ba) (q (ReplayFast.packedGroup 6 0x7aa00dc02700be102400c85250a4e006c02786c5126a24dc49c89010152169c2a785c90ced006e002802700d2017c1d780950026006400d40878a4a14ac043401b92661b6c00d84ed135212bc4c14027803200041ae86230a4a18740138687020e29bc49a4027800a017c1d780690026032c00286830b062cc4034801300020d74719808301c601dc7558e470002309c22c8026810701a42c18b31031501be000835d02de3aac4058156805b00040168079024a3f22034c00500cf141c02f406188b21daa02fc01900020d740b78102802712240094027803219ac311862b0c5a18741688c2719923d94154400b8b2a160c133800106ba1494037400787ae2f92002c00b00be00140db8027003200041ae85930b06391400a80690bb200a4003400b801600140db80270032018480a8c791229018602f8005004e0c540db854d003200041ae85830a4e018420480291f6a0ec403280b9219e262c4c68915009e170416e899080c30064000835d02de021202fc027000a06dc05380291f6a017c000835d0b0601941d880b900d201840bc800b800a06dc0538029043e0064335800b036e00a410f810d003219ac00084ff1846330c6428cab08b20b1c154406180020d742c180a7004e00147da81b7005201941d880b900d2017c0bc866b004e00140db80a700523ed402f8219021a162c2ca80eb01b207fc05a828c80bf3aac02780768057080c1008c9e801730240608c6305423172002c8950009001e1f48ff50109001600c8001019a029c02f80670cfe00ac6378c09018231c41ca8007020a23b40058bd118be2fb45d2820501620012003c00118de0e5400c866b015a30ac00380dd18d500ae00c800106ba164c2c1802b07da040a015c027019a029c02f8067020a02b400380d10b0600ac04f80790cfe006429285270a56433c0308253042e2c9c07a80190cd6149c078898a80c302b400380610b2a18b4292858304ca03bc0418221032217f415880910112444c0b48926805719fc06f90cf009e00aa083c00106ba188c31586290a4a187410e812081bf00041ae85930b060fb404ec019020500ae03c80190a4a149c29580d1020a02747c780ad079e001c01d80830122037c01589650aaa258a06fc0190a4a05a4260899a812313fc67d408992ba1dac07340838a4a25844c4897102d2039a033c02702be020a02fc08902be19fc000835d0a4a14ac033804f00be02440608a3f158d024600c800106ba149403c84ff0122308c62b8cfb190a116406f899d0a5a041a033c02700cd041e4618546820700042928f3881e30004016803b00c23de42298ec081b3036400040eb803219ac0758000814f3fd405340c588a640a2053c00106ba05bc01381628113009c00c8932810b0004292912512c1020e00c800106ba404c4b04027804e031430e86230205009e07880c50a1a0314000835d0106006433586230a4a160c293861d0d0a056c0138089166204341128f05026a029c20f819302a202140308ccf19a6305c61a818701b9040e286868881e3031409d850d004f102400c86230a4a160c293861d0d0a056c2a6810d044a3c1420f8423033e206c0ea8813101a202c32d837b076e009a041c6230c3a020c078868881e7206440783611015020e06286230a4a160c293861d01e21a140ad8f0508462cc404140f18a1a0312030c061000103be004800106ba335460b8c7b186a061c10580e881d731bc60481491885036665582a3181d02ce05981ef18dd03368249050818b00041ae816f0a361b4c26c84b8818300041ae8b12817f31ac0be8c1c816f09540bc40b5836e3ed40608028816704bc0968c62814f064c19940a3853631ba04ec25b00bd026e027809c8113188c2c585250a4e1874342851b0d120ec4086817708923c1203fcbb515e9005600a8055020d01be5378be7138101b602c80570c2501ae2f785f280cf3aac03b4063800201bc74c811b174a035c0158cf080c30e2c1ca8cee80b739541c1405380b621ba00cc01909d6014a02dc64d1c99014e02684df003101363c587c0809703340e3403180a609c2012c06b2161006600c8031009a00c456084c309b2009201bc4b109862daa018c031203e0062018c4f1003200c42618a0a8063006401b8031098601265668103150500c600c901f0032130c02480630c8e00dc00c803115a22a0c32b82b70632016c02590bd001a0cb45658f1108be103c28287ef15921d847de857d02d60c02025c12b003101260318647006e0064018806108f206940938ad110f20adc18c865700b604ac85e800d065a06e40cb8f1108be1fcc3f78ac90f061dfc3b0806d14a900de00c803109f60184024866b055e13e423e866b028238ac261886f05de10dc01b8a550d1e3c4466081ca8093006425880190092130c56640498032018c025864700921b447248140809305740a083c3217a15d4317911b055601242618aca80930f0c85e862f223605742ba84c310fe26ec4ee8195052e03aa018c0610032130c556401980321394038401980620064031804900e23a2c26c806680630064031804900e23a2c26c803080db173c03683390ece15cc17f857d046208bc2f6814707ee0fe41bc80b5014501b619d80a7062d018e07a816c80c303cc25880f309de012a026c4b115a5012e2618ac2809305b400880710032) (ReplayFast.packedGroup 6 0x108c224864b0252435c30385d521260eb400e856b00ca3902003c5ad0d2a3efc74584490c96001c094400b839a00ca004c01912090006000806a800f000473d4005800217c2001c93b124628cc4904001800200ac018800a8003001c00581a100020024003800b0b16160c13e85fe8003001c015800b000a00041ae85930c56160c30e800d0d5a3e5c0d08f9b07da0324852800300962532006c02b0102002a004c02b001e001e015800b000a162c29285830a4e3e7c7f6856b000e002404690330c050026003802b00160204027852b0a4a3fb40ef8f9f000a149c2b5807b0c3a160c000835d0b16164c2ca8529001a00541e7816f01c63cd414385fd0336447c596805b03ee0024011828d00c50056015800b01023e7c29280050a4e3fb42b5804f0036005461240078056002c0408f9f0a4a00142938fed0ad601ec02786dd002e006c0128f5919f633dc27e8006802f00041ae816f003e038a00ac00b00023d641218be4801f002c0138f0280170014000835d0a4a149c295802b0016015c021804500da003c5498c7111c223a47c281df009e0284479400f80160054005805500b200ac002849d0052003405184ff117d002e000835d006e05bc00b83af0056001481d8001001600846388397002e0d7401b816f075e0f3c01580050b26160c29385291812127422c811b028604dc0078c63001230ac143821101ae016c05f80e88043002c000835d006e05bc00b807318e5002e01b800106ba0014015800b002e03ec0b7400b805a1534000835d006e05bc00b83af00560014311862b0c5214942c1861d1e7612740a180210d5a01dc09080a50032002a010c017000a00041ae803702de0ebc015849d0286046c0168525072e153403c802100ee01ec00c8c5b0bfa02bc0174021800a0abc000835d02de153407180d10b16164c75583e302fe13a42738b8f0042013c36c85b0805b00041ae803702de005c1d783cf0056001481d800500023cec24e802d026e06646128c3f0126038201bc02b0036005c01580050002149429582af21063cec0168c71006e33dc1d7842d093a139c09e81430df2013c0f1900518ed00de002800107aa1404028402d800a3f3a00bc02b000a00041ae85250b06149c30e801700fe00b40718037098613042558453001a1764755803b0d5a021c546897e807700142928527175a073c2a88ba8806f00041ae802d01c600ac00285270a4a005c03f8ff50076013c8678eab006e00f42928527204d00f6015804c806f001401b8968807700ac00285270a4a005c07a807e805b00ac00b801b800a149c292807f0036131c135401b805a130c0d58005129d005e00d802b000a09346388091002d006e015800500020d7429285270a52159401d83cf02de108414380ed021a41840fc838302be02cc00d8af508c62dc45a28cf30696035c1bd80790eea31ba01dc02b000a00ec076807b02be063a01dc02b000a3fd402880c9031e009c04d402b82ce01ec286816700f61424000835d02de059c00285270a4a18744b38565005633ec67b845307aa2a62015c00106ba05bc007803b08a600aa01dc0050a4e14940c18b3d02622d02016c0050a4a149c0a9402b87aa33d2014c1d5000a01b402280410a4a149c409881f1032206c2a880e6800f0014000808f000e0142013c0051f71006e0158c8b041a3232009c0191215001e0038cf6801f0014292852711260014292852716f1002e0028c791212243c483831b123500160058005003200041ae800f0a1e05bc030400f801600c4002400b801e002c00d400f80be143c002400b800a002c0d0800e8017003c013800b000a188c30e86870a2e3e5c0e185270a52004c1d280190b16160c7a48fd31fda031c301849b020203244a5894d03b62c8a005c027001e1a04083800500ce3e5c7e9800a804f003c33e8583166200041ae816f000a164c3158067214a1be2007c0050c46187402f80d5001e1a2c785813f2139003e002805f0c4618740458689008e00a2006c0c5000100160068f6100090036013800f001a006481e905e804f003c75e8004801f001404e800106ba05bc0078513001a006e2c1809f01ed003e006800f000a0064311861d0d0e40547b0905e801f00140a1810b001a0014341899f0b2a160c13286810b16180404e800106ba05bc07183af013e006c7d1818509ce01f4007401b800a1a0c4768b270d020064293852909f612241d2803b018631cc0168c26801f14945088af715de3ba44df400d800a00041ae85930b06006c007813d001a038c7ea80b6801b149c294800500260e9400d859303d2020c02e8027019201a401e804f001a1b1415580ab09f101a600c806e807b1be4013c0050a12020a007c01b000a004c000835d0c46164c2c1861d001e05940718fd5021a095401386870bfa144c0e282b2804f0ebc0c284230f11003e00280130036003c71981c50132009c027800d0565009e19780a500ed003e00785090009003e00d80050026006431185830c3a2cc4013809900d21a1c0a1800f007901a601385831662006c00c810d007b02140f481390192250a013c0050036123c248858316620064030803d0032009a030c0010a4a03ca013c0010a4a149c3f18d0100c2309a00dc527000a004c18a80190a4a009c00d86cb0da202a449a8937125e24f42d2863d0cb6))) (q (q (ReplayFast.packedGroup 4 0x2636a801b09ca1b4c43785c300a61abc0048fe7062a192c2d986d30022005400bc019127500563f880130efa1d3c37490d3005500263698009005a1fc400a877d15fe005c56b90d5158d00b627286d310de170c02986ae802b004436987f10efa006448587e91275004627286d310de1b545308a63002229744fd82c114a900464fd84e50da621bc36a8a610012295c53185b30c9624843dc87f114aa03f422d40098012006449040098012134c00a80208013134c00884e50da621bc34786d50b66192c05d8fe7062a0084017833d001200b400980190c8a24e449d8931087609a449b86670bbe15242a68b80805f014c437802d002600643228939127603e4742854d0fe214dc3a781cd0055004601784e50da613ec001801109a6036a017c6d309ca012200ac6d50da600543478013003224c449c8935127610ec28f8559021e248200ac4e5002900b600c81d0800f00d406987a8800b001449f4001800e07942ed8000804b0094494402b8c760392014c0391271009e275892e804b02f400ec92d096613644984005823e248a000c1e90b72025c1e2801d019e0954793800500020f94740836e804724ac1bd893680430064496401f8b8a287a00dc0191271001e36a8006802f2bfc50982e314b9005600c893e801f13d4038400d9f7e) (ReplayFast.packedGroup 3 0x8a002c647217a0c5400c8009127e248c00281591259003600c80010c8e392413540098006005c00c8fcd000209aa001c0010032000c00784f105ed000e0018007803200040c4400389d6000c00c893f00320004497866b125a0abc00384ef1255001e21c847d0d1e006443d80070fe1000e00c8002800f19ac17781d11242330407f4003926600062728021001a0024745801d0036004400a8019121624d4001832b120200040038938802b005400d84b712750076437801b9706003600680191251003600c801c8003002434a8e8b001a0004094401589b20064498401180123c4a005c5a3062a1cec3bf800b0489)) (q (ReplayFast.packedGroup 2 0x400c826b003200343688939001224fc003800f09ce24bc89587f30e76170c32385b9217a001418a81e1007e2404482802900ea08a40058934801f00640038027000200343688019127200944958009127e24cc323865722561fcc3f8877f0f1a00140f089010b4624b400f844d1c6200a42a6837502c2) (ReplayFast.packedGroup 0 0x19000600040d88932800300040b34003927a00060098003002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23294 : (runProg 6 (evenMask 217) (s23294,get4 s23294 0) p23294).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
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
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [48, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [48, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h90 h91 h96 h106 h111
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s23294 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3990 u78 78) u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z976 4),(R (R Z5320 u90 90) u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u111 Z2014 111),Z6094,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨Z2907,Z7667,Z2907,Z2907⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4435 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1160,(R Z5504 u91 91),Z1160,Z1160⟩,⟨Z2264,Z6374,Z2264,Z2264⟩,Z3097⟩,⟨⟨Z462,(R (R (R Z4755 u32 32) u78 78) u96 96),Z462,Z462⟩,⟨Z1472,(R (R Z5641 u32 32) u96 96),Z1472,Z1472⟩,⟨(R u46 Z2469 46),(R Z6710 u64 64),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3384⟩,⟨⟨(R u46 Z667 46),(R Z4878 u78 78),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1813,(R Z5779 u106 106),Z1813,Z1813⟩,⟨(R u117 Z2737 117),(R Z7117 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4042 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1013 68),(R Z5354 u90 90),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2068,Z6146,Z2068,Z2068⟩,⟨(R u121 Z2934 121),Z7821,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z291,(R Z4474 u106 106),Z291,Z291⟩,⟨Z1212,(R (R Z5592 u32 32) u96 96),Z1212,Z1212⟩,⟨(R u46 Z2304 46),Z6454,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3197⟩,⟨⟨(R u4 Z554 4),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1510,(R Z5665 u106 106),Z1510,Z1510⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6773,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3470⟩,⟨⟨(R u79 Z743 79),(R Z4895 u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u68 Z1848 68),Z5819,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2756 53),(R Z7172 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4252,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1077,(R Z5405 u90 90),Z1077,Z1077⟩,⟨(R u121 Z2126 121),(R Z6230 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u4 Z352 4),(R Z4566 u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1290,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1290,Z1290⟩,⟨(R u46 Z2360 46),Z6513,(R u46 Z2360 46),(R u46 Z2360 46)⟩,(R u111 Z3257 111)⟩,⟨⟨(R u68 Z590 68),(R Z4838 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u79 Z1593 79),Z5698,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2635,(R Z6862 u64 64),Z2635,Z2635⟩,Z3545⟩,⟨⟨(R Z784 u32 32),(R (R Z5121 u32 32) u96 96),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u117 Z1903 117),Z5899,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2807 53),Z7427,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4338 u91 91),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1122,(R (R (R Z5439 u32 32) u91 91) u96 96),Z1122,Z1122⟩,⟨Z2198,Z6302,Z2198,Z2198⟩,(R u121 Z3027 121)⟩,⟨⟨(R u1 Z395 1),Z4656,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1397,(R (R Z5625 u32 32) u96 96),Z1397,Z1397⟩,⟨(R u111 Z2435 111),Z6594,(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3317⟩,⟨⟨Z645,(R (R Z4861 u78 78) u106 106),Z645,Z645⟩,⟨Z1729,(R Z5759 u106 106),Z1729,Z1729⟩,⟨Z2709,Z7057,Z2709,Z2709⟩,Z3591⟩,⟨⟨(R Z914 u90 90),(R (R Z5239 u32 32) u96 96),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1963,Z6006,Z1963,Z1963⟩,⟨(R u117 Z2847 117),Z7510,(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4002 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z984 4),(R (R (R Z5341 u32 32) u90 90) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2030,Z6110,Z2030,Z2030⟩,⟨Z2911,(R Z7696 u64 64),Z2911,Z2911⟩⟩,⟨⟨Z228,(R (R Z4443 u32 32) u96 96),Z228,Z228⟩,⟨Z1176,(R (R Z5514 u32 32) u96 96),Z1176,Z1176⟩,⟨Z2274,(R Z6398 u64 64),Z2274,Z2274⟩,Z3101⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R (R Z4785 u78 78) u90 90),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1481,(R (R Z5645 u32 32) u96 96),Z1481,Z1481⟩,⟨(R u111 Z2486 111),Z6733,(R u111 Z2486 111),(R u111 Z2486 111)⟩,Z3415⟩,⟨⟨(R u46 Z671 46),(R Z4883 u78 78),(R u46 Z671 46),(R u46 Z671 46)⟩,⟨Z1818,(R Z5783 u106 106),Z1818,Z1818⟩,⟨(R u117 Z2741 117),Z7122,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3710⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4175,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1027 53),(R (R Z5373 u90 90) u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2076,Z6170,Z2076,Z2076⟩,(R u121 Z2939 121)⟩,⟨⟨(R u79 Z321 79),Z4494,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R Z1229 u96 96),(R (R Z5596 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2346 u110 110),Z6470,(R Z2346 u110 110),(R Z2346 u110 110)⟩,(R Z3207 u110 110)⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1520,(R Z5670 u106 106),Z1520,Z1520⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6783,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3489⟩,⟨⟨(R u111 (R u79 Z747 79) 111),(R Z4899 u78 78),(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨(R u68 Z1857 68),Z5826,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2762 53),Z7200,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4274 u90 90) u106 106),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1105,(R Z5410 u90 90),Z1105,Z1105⟩,⟨Z2138,Z6246,Z2138,Z2138⟩,(R u121 Z2974 121)⟩,⟨⟨(R u68 Z366 68),(R Z4578 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1305,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1305,Z1305⟩,⟨(R u46 Z2364 46),(R Z6530 u64 64),(R u46 Z2364 46),(R u46 Z2364 46)⟩,Z3293⟩,⟨⟨Z607,(R Z4843 u78 78),Z607,Z607⟩,⟨(R (R Z1601 u91 91) u96 96),Z5719,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2661,Z6910,Z2661,Z2661⟩,Z3550⟩,⟨⟨(R u65 Z845 65),(R (R Z5125 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1914 117),Z5954,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2817 53),(R Z7433 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4354 u91 91),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1126,(R (R Z5466 u91 91) u106 106),Z1126,Z1126⟩,⟨Z2219,Z6318,Z2219,Z2219⟩,(R Z3050 u91 91)⟩,⟨⟨(R u65 Z418 65),Z4676,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1419 u32 32),(R (R Z5629 u32 32) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u111 Z2439 111),Z6622,(R u111 Z2439 111),(R u111 Z2439 111)⟩,Z3337⟩,⟨⟨Z655,(R (R Z4865 u78 78) u106 106),Z655,Z655⟩,⟨Z1750,(R Z5763 u106 106),Z1750,Z1750⟩,⟨Z2715,(R Z7067 u64 64),Z2715,Z2715⟩,Z3611⟩,⟨⟨Z935,(R (R Z5244 u32 32) u96 96),Z935,Z935⟩,⟨Z1973,Z6030,Z1973,Z1973⟩,⟨(R Z2880 u64 64),Z7520,(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4014 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z990 4),(R (R (R Z5345 u32 32) u90 90) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2040,Z6125,Z2040,Z2040⟩,⟨(R u57 Z2920 57),(R Z7740 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z254,(R (R Z4454 u32 32) u96 96),Z254,Z254⟩,⟨Z1180,(R (R Z5520 u32 32) u96 96),Z1180,Z1180⟩,⟨Z2287,Z6414,Z2287,Z2287⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R Z515 u15 15),(R (R Z4790 u78 78) u90 90),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1498,(R (R Z5649 u32 32) u96 96),Z1498,Z1498⟩,⟨(R u111 Z2490 111),Z6739,(R u111 Z2490 111),(R u111 Z2490 111)⟩,Z3422⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R Z4887 u78 78),(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨(R u4 Z1828 4),Z5800,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2745 117),Z7131,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4201 u32 32) u96 96),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1043 53),(R (R Z5381 u90 90) u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2080,Z6186,Z2080,Z2080⟩,(R u121 Z2945 121)⟩,⟨⟨(R u4 Z335 4),(R Z4514 u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1233 u96 96),(R (R Z5600 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u46 Z2352 46),(R Z6492 u64 64),(R u46 Z2352 46),(R u46 Z2352 46)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4830 u32 32) u78 78) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5685,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2582,(R Z6792 u64 64),Z2582,Z2582⟩,Z3500⟩,⟨⟨(R u111 (R u79 Z751 79) 111),(R (R (R Z5075 u32 32) u90 90) u96 96),(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨(R u68 Z1863 68),Z5839,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2783 117),Z7295,(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4309 u90 90),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1113,(R Z5429 u91 91),Z1113,Z1113⟩,⟨Z2145,Z6262,Z2145,Z2145⟩,(R u57 Z3002 57)⟩,⟨⟨(R u68 Z373 68),Z4596,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1346,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1346,Z1346⟩,⟨(R u46 Z2368 46),Z6546,(R u46 Z2368 46),(R u46 Z2368 46)⟩,Z3301⟩,⟨⟨(R Z622 u15 15),(R (R Z4849 u78 78) u106 106),(R Z622 u15 15),(R Z622 u15 15)⟩,⟨(R u65 Z1689 65),Z5732,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2668,Z6976,Z2668,Z2668⟩,Z3570⟩,⟨⟨Z873,(R (R Z5198 u90 90) u106 106),Z873,Z873⟩,⟨Z1928,Z5970,Z1928,Z1928⟩,⟨(R u53 Z2821 53),Z7462,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3858⟩⟩,⟨⟨⟨Z175,(R (R Z4370 u32 32) u96 96),Z175,Z175⟩,⟨Z1130,(R Z5474 u91 91),Z1130,Z1130⟩,⟨Z2224,Z6342,Z2224,Z2224⟩,(R Z3074 u64 64)⟩,⟨⟨(R u65 Z427 65),Z4702,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R Z5633 u32 32) u96 96),(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R (R Z1443 u90 90) u91 91) u96 96)⟩,⟨(R u111 (R u79 Z2443 79) 111),Z6646,(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,Z3353⟩,⟨⟨(R u46 Z659 46),(R Z4869 u78 78),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R Z1763 u106 106),(R Z5769 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2721 53),Z7073,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3632⟩,⟨⟨Z956,(R Z5276 u106 106),Z956,Z956⟩,⟨Z1977,Z6050,Z1977,Z1977⟩,⟨Z2895,(R Z7545 u64 64),Z2895,Z2895⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4028 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1006 68),(R (R (R Z5349 u32 32) u90 90) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2056,Z6134,Z2056,Z2056⟩,⟨(R u57 Z2929 57),Z7797,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4462 u32 32) u96 96),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1203 u32 32),(R (R (R Z5588 u32 32) u96 96) u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2292 u106 106),Z6430,(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R Z543 u91 91),(R (R Z4794 u78 78) u90 90),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1506,Z5657,Z1506,Z1506⟩,⟨Z2500,Z6764,Z2500,Z2500⟩,Z3428⟩,⟨⟨(R u79 Z739 79),(R Z4891 u78 78),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u4 Z1836 4),Z5805,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2751 117),Z7147,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3732⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4214 u106 106),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1064 117),(R Z5395 u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u57 Z2086 57),Z6206,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u4 Z345 4),Z4552,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1248 57),(R (R Z5604 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u46 Z2356 46),Z6501,(R u46 Z2356 46),(R u46 Z2356 46)⟩,Z3244⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4834 u32 32) u78 78) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1566,Z5691,Z1566,Z1566⟩,⟨Z2609,(R Z6828 u64 64),Z2609,Z2609⟩,Z3527⟩,⟨⟨(R Z780 u15 15),(R (R Z5115 u32 32) u96 96),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u53 Z1879 53),Z5852,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2787 117),Z7305,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z4320 u32 32) u91 91) u96 96),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1118,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1118,Z1118⟩,⟨(R u46 Z2154 46),Z6286,(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R u57 Z3012 57)⟩,⟨⟨Z384,Z4634,Z384,Z384⟩,⟨Z1363,(R (R Z5620 u32 32) u96 96),Z1363,Z1363⟩,⟨(R u111 (R u79 Z2431 79) 111),Z6574,(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,(R Z3313 u96 96)⟩,⟨⟨(R u79 Z639 79),(R Z4855 u78 78),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u65 Z1700 65),(R Z5755 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2677,Z7038,Z2677,Z2677⟩,Z3583⟩,⟨⟨Z888,(R (R Z5235 u32 32) u96 96),Z888,Z888⟩,⟨(R u46 Z1939 46),Z5985,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 Z2835 117),(R Z7488 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1137,(R Z5493 u91 91),Z1137,Z1137⟩,⟨Z2243,Z6358,Z2243,Z2243⟩,Z3090⟩,⟨⟨Z436,Z4718,Z436,Z436⟩,⟨Z1450,(R (R Z5637 u32 32) u96 96),Z1450,Z1450⟩,⟨(R u111 Z2448 111),(R Z6670 u64 64),(R u111 Z2448 111),(R u111 Z2448 111)⟩,Z3373⟩,⟨⟨Z663,(R Z4873 u78 78),Z663,Z663⟩,⟨Z1777,(R Z5775 u106 106),Z1777,Z1777⟩,⟨(R u53 Z2729 53),Z7087,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3642⟩,⟨⟨(R Z968 u91 91),(R (R Z5313 u90 90) u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z2001 u47 47),Z6070,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2903,Z7635,Z2903,Z2903⟩,(R Z3982 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z3997 u32 32) u78 78) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z978 4),(R (R Z5322 u90 90) u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u111 Z2018 111),(R Z6098 u64 64),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨Z2908,Z7676,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4438 u32 32) u96 96),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1161,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1161,Z1161⟩,⟨Z2266,Z6378,Z2266,Z2266⟩,Z3098⟩,⟨⟨Z466,(R Z4764 u78 78),Z466,Z466⟩,⟨Z1473,(R (R Z5642 u32 32) u96 96),Z1473,Z1473⟩,⟨Z2472,Z6713,Z2472,Z2472⟩,Z3385⟩,⟨⟨(R u46 Z668 46),(R Z4879 u78 78),(R u46 Z668 46),(R u46 Z668 46)⟩,⟨Z1814,(R Z5780 u106 106),Z1814,Z1814⟩,⟨(R u117 Z2738 117),Z7118,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4046 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1015 68),(R Z5356 u90 90),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2070,Z6150,Z2070,Z2070⟩,(R u121 Z2936 121)⟩,⟨⟨(R Z302 u15 15),Z4478,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1218,(R (R Z5593 u32 32) u96 96),Z1218,Z1218⟩,⟨(R Z2321 u47 47),Z6458,(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3199⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1517,(R Z5666 u106 106),Z1517,Z1517⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6777,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3471⟩,⟨⟨(R u111 (R u79 Z744 79) 111),(R Z4896 u78 78),(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨(R u68 Z1851 68),Z5821,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2757 53),Z7190,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4254 u90 90) u91 91),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1088,(R Z5407 u90 90),Z1088,Z1088⟩,⟨(R u121 Z2128 121),Z6234,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u4 Z353 4),(R Z4567 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1299,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1299,Z1299⟩,⟨(R u46 Z2361 46),Z6514,(R u46 Z2361 46),(R u46 Z2361 46)⟩,Z3259⟩,⟨⟨(R u68 Z592 68),(R (R Z4839 u78 78) u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1594,Z5699,Z1594,Z1594⟩,⟨Z2639,(R Z6873 u64 64),Z2639,Z2639⟩,Z3546⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z5122 u32 32) u96 96),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u117 Z1905 117),Z5903,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2808 53),Z7428,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4344 u91 91),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1123,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1123,Z1123⟩,⟨(R Z2210 u47 47),Z6306,(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u121 Z3028 121)⟩,⟨⟨(R u1 Z396 1),Z4658,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1398,(R (R Z5626 u32 32) u96 96),Z1398,Z1398⟩,⟨(R u111 (R u79 Z2436 79) 111),Z6602,(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,Z3319⟩,⟨⟨(R Z650 u78 78),(R (R Z4862 u78 78) u106 106),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1734,(R Z5760 u106 106),Z1734,Z1734⟩,⟨Z2710,Z7058,Z2710,Z2710⟩,Z3593⟩,⟨⟨(R Z915 u90 90),(R (R Z5240 u32 32) u96 96),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1966,Z6010,Z1966,Z1966⟩,⟨(R u117 Z2848 117),(R Z7511 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4004 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z986 4),(R (R (R (R Z5342 u32 32) u90 90) u96 96) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2032,Z6114,Z2032,Z2032⟩,⟨(R u57 Z2914 57),Z7700,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z248,(R (R Z4444 u32 32) u96 96),Z248,Z248⟩,⟨Z1177,(R (R Z5516 u32 32) u96 96),Z1177,Z1177⟩,⟨Z2276,Z6402,Z2276,Z2276⟩,Z3102⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R (R Z4786 u32 32) u78 78) u90 90) u96 96),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1495,(R (R Z5646 u32 32) u96 96),Z1495,Z1495⟩,⟨(R u111 Z2487 111),Z6736,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3417⟩,⟨⟨(R u46 Z672 46),(R Z4884 u78 78),(R u46 Z672 46),(R u46 Z672 46)⟩,⟨(R u4 Z1822 4),(R Z5787 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2742 117),Z7123,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3718⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4186,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1032 53),(R (R Z5376 u90 90) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2077,Z6174,Z2077,Z2077⟩,(R u121 Z2942 121)⟩,⟨⟨(R u79 Z327 79),Z4498,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R Z1230 u96 96),(R (R Z5597 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u46 Z2349 46),Z6474,(R u46 Z2349 46),(R u46 Z2349 46)⟩,(R Z3208 u110 110)⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1535,Z5675,Z1535,Z1535⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6784,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3493⟩,⟨⟨(R u79 Z748 79),(R Z4901 u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u68 Z1859 68),Z5830,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2780 117),(R Z7237 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4282 u90 90),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1107,(R Z5411 u90 90),Z1107,Z1107⟩,⟨Z2140,Z6250,Z2140,Z2140⟩,(R u121 Z2977 121)⟩,⟨⟨(R u68 Z367 68),(R Z4582 u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1310,(R (R (R Z5613 u32 32) u96 96) u106 106),Z1310,Z1310⟩,⟨(R u46 Z2365 46),Z6534,(R u46 Z2365 46),(R u46 Z2365 46)⟩,Z3295⟩,⟨⟨Z609,(R Z4844 u78 78),Z609,Z609⟩,⟨(R u1 Z1663 1),Z5720,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2665,Z6911,Z2665,Z2665⟩,Z3563⟩,⟨⟨(R u65 Z851 65),(R (R Z5126 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1917 117),Z5958,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2818 53),Z7442,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4362 u91 91),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1127,(R (R Z5467 u91 91) u106 106),Z1127,Z1127⟩,⟨(R u111 Z2220 111),Z6322,(R u111 Z2220 111),(R u111 Z2220 111)⟩,Z3052⟩,⟨⟨(R u65 Z421 65),Z4686,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1420 u32 32),(R (R Z5630 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u111 (R u79 Z2440 79) 111),(R Z6626 u64 64),(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,Z3341⟩,⟨⟨(R u46 Z656 46),(R (R Z4866 u78 78) u106 106),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R Z1760 u106 106),(R Z5765 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2716,Z7070,Z2716,Z2716⟩,Z3613⟩,⟨⟨Z938,(R (R Z5246 u32 32) u96 96),Z938,Z938⟩,⟨(R Z1974 u110 110),Z6034,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z2881 u64 64),Z7525,(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4016 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z999 68),(R (R (R Z5346 u32 32) u90 90) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2044,Z6126,Z2044,Z2044⟩,⟨(R u57 Z2922 57),Z7743,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z264,(R (R Z4455 u32 32) u96 96),Z264,Z264⟩,⟨Z1181,(R Z5544 u106 106),Z1181,Z1181⟩,⟨(R Z2289 u106 106),Z6418,(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z517,(R (R Z4791 u78 78) u90 90),Z517,Z517⟩,⟨Z1499,(R (R Z5651 u32 32) u96 96),Z1499,Z1499⟩,⟨Z2497,Z6742,Z2497,Z2497⟩,Z3424⟩,⟨⟨(R u79 Z736 79),(R Z4888 u78 78),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u4 Z1831 4),Z5801,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2747 117),Z7132,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4202 u32 32) u96 96),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1053 117),(R Z5382 u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2081,Z6190,Z2081,Z2081⟩,Z2946⟩,⟨⟨(R u4 Z339 4),Z4520,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1234 u96 96),(R (R Z5601 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u46 Z2353 46),Z6494,(R u46 Z2353 46),(R u46 Z2353 46)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4831 u32 32) u78 78) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),Z5687,(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨Z2585,Z6794,Z2585,Z2585⟩,Z3501⟩,⟨⟨(R u79 Z752 79),(R (R Z5078 u90 90) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u68 Z1864 68),Z5841,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2784 117),Z7296,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4310 u90 90),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1114,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1114,Z1114⟩,⟨(R u46 Z2147 46),Z6266,(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R u57 Z3003 57)⟩,⟨⟨(R u68 Z377 68),Z4613,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1347,(R (R Z5617 u32 32) u96 96),Z1347,Z1347⟩,⟨(R u111 Z2428 111),Z6550,(R u111 Z2428 111),(R u111 Z2428 111)⟩,Z3302⟩,⟨⟨(R Z623 u15 15),(R Z4852 u78 78),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u65 Z1692 65),Z5734,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2669,Z6986,Z2669,Z2669⟩,Z3572⟩,⟨⟨Z882,(R (R (R Z5209 u32 32) u91 91) u96 96),Z882,Z882⟩,⟨Z1931,Z5974,Z1931,Z1931⟩,⟨(R u53 Z2822 53),Z7466,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4406,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1134,(R Z5478 u91 91),Z1134,Z1134⟩,⟨(R u111 Z2233 111),(R Z6346 u64 64),(R u111 Z2233 111),(R u111 Z2233 111)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u65 Z428 65),Z4704,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1444 u90 90) u91 91),(R (R Z5634 u32 32) u96 96),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨(R u111 (R u79 Z2445 79) 111),(R Z6650 u64 64),(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,Z3355⟩,⟨⟨Z660,(R Z4870 u78 78),Z660,Z660⟩,⟨(R Z1764 u106 106),(R Z5772 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2725 53),Z7076,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3633⟩,⟨⟨(R Z964 u91 91),Z5285,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1984,Z6054,Z1984,Z1984⟩,⟨Z2898,Z7567,Z2898,Z2898⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4032 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1008 68),(R (R (R Z5350 u32 32) u90 90) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2058,Z6138,Z2058,Z2058⟩,⟨(R u121 Z2930 121),Z7806,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4466 u32 32) u96 96),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1205,(R (R Z5589 u32 32) u96 96),Z1205,Z1205⟩,⟨Z2293,Z6442,Z2293,Z2293⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z546,(R (R Z4796 u78 78) u90 90),Z546,Z546⟩,⟨Z1507,Z5661,Z1507,Z1507⟩,⟨(R Z2506 u110 110),Z6767,(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3430⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R Z4892 u78 78),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨(R u4 Z1837 4),Z5809,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2752 117),(R Z7162 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4222,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1067 117),(R Z5399 u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u57 Z2089 57),Z6210,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u4 Z346 4),(R Z4554 u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1279 121),(R (R Z5605 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u46 Z2357 46),Z6502,(R u46 Z2357 46),(R u46 Z2357 46)⟩,(R u111 Z3245 111)⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1568,Z5693,Z1568,Z1568⟩,⟨Z2611,Z6831,Z2611,Z2611⟩,Z3531⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R (R (R Z5117 u32 32) u96 96) u106 106),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u53 Z1885 53),Z5854,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2788 117),(R Z7306 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4322 u91 91),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1119,(R (R (R Z5436 u32 32) u91 91) u96 96),Z1119,Z1119⟩,⟨Z2160,(R Z6290 u64 64),Z2160,Z2160⟩,(R u57 Z3013 57)⟩,⟨⟨Z387,Z4638,Z387,Z387⟩,⟨Z1364,(R (R Z5621 u32 32) u96 96),Z1364,Z1364⟩,⟨(R u111 Z2432 111),Z6578,(R u111 Z2432 111),(R u111 Z2432 111)⟩,(R Z3314 u96 96)⟩,⟨⟨(R u79 Z640 79),(R Z4856 u78 78),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u65 Z1703 65),(R Z5756 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2680,Z7042,Z2680,Z2680⟩,Z3585⟩,⟨⟨Z890,(R (R Z5236 u32 32) u96 96),Z890,Z890⟩,⟨(R u46 Z1942 46),Z5986,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2836 117),Z7501,(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1146,(R Z5494 u91 91),Z1146,Z1146⟩,⟨Z2245,Z6362,Z2245,Z2245⟩,Z3092⟩,⟨⟨Z440,Z4722,Z440,Z440⟩,⟨Z1461,(R (R Z5638 u32 32) u96 96),Z1461,Z1461⟩,⟨Z2454,Z6682,Z2454,Z2454⟩,Z3375⟩,⟨⟨Z664,(R Z4874 u78 78),Z664,Z664⟩,⟨Z1782,(R Z5776 u106 106),Z1782,Z1782⟩,⟨(R u53 Z2732 53),Z7089,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3647⟩,⟨⟨(R Z969 u91 91),(R (R (R (R Z5314 u32 32) u90 90) u91 91) u96 96),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u111 Z2008 111),Z6074,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨Z2904,Z7641,Z2904,Z2904⟩,(R (R Z3986 u78 78) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z980 4),(R (R (R Z5327 u32 32) u90 90) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u111 Z2021 111),Z6102,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨Z2909,(R Z7677 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4441 u32 32) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1163,(R (R Z5512 u32 32) u96 96),Z1163,Z1163⟩,⟨Z2267,Z6382,Z2267,Z2267⟩,Z3099⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R (R Z4771 u32 32) u78 78) u96 96),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1476,(R (R Z5643 u32 32) u96 96),Z1476,Z1476⟩,⟨(R (R Z2479 u47 47) u64 64),Z6716,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3412⟩,⟨⟨Z669,(R Z4880 u78 78),Z669,Z669⟩,⟨Z1815,(R Z5781 u106 106),Z1815,Z1815⟩,⟨(R u117 Z2739 117),Z7119,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4138 u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1016 68),(R Z5366 u90 90),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2072,Z6162,Z2072,Z2072⟩,(R u121 Z2937 121)⟩,⟨⟨(R Z303 u15 15),Z4482,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1221,(R (R Z5594 u32 32) u96 96),Z1221,Z1221⟩,⟨(R u111 Z2334 111),Z6462,(R u111 Z2334 111),(R u111 Z2334 111)⟩,(R Z3205 u110 110)⟩,⟨⟨(R u4 Z557 4),(R (R Z4816 u78 78) u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1518,(R Z5667 u106 106),Z1518,Z1518⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6781,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3472⟩,⟨⟨(R u79 Z745 79),(R Z4897 u78 78),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u68 Z1853 68),Z5822,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2758 53),Z7191,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4262 u32 32) u90 90) u96 96),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1098,(R Z5408 u90 90),Z1098,Z1098⟩,⟨(R Z2131 u106 106),Z6238,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u68 Z361 68),(R Z4570 u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1300,(R (R (R Z5610 u32 32) u96 96) u106 106),Z1300,Z1300⟩,⟨(R u46 Z2362 46),Z6526,(R u46 Z2362 46),(R u46 Z2362 46)⟩,Z3291⟩,⟨⟨Z599,(R Z4841 u78 78),Z599,Z599⟩,⟨(R u79 Z1595 79),(R Z5710 u106 106),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2658,(R Z6883 u64 64),Z2658,Z2658⟩,Z3547⟩,⟨⟨(R u1 Z814 1),(R (R Z5123 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1907 117),Z5907,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2809 53),Z7429,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4346 u91 91),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1124,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1124,Z1124⟩,⟨(R Z2215 u47 47),Z6310,(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u1 Z398 1),Z4672,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1415 u32 32),(R (R Z5627 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u111 (R u79 Z2437 79) 111),Z6606,(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,Z3327⟩,⟨⟨Z653,(R (R Z4863 u78 78) u106 106),Z653,Z653⟩,⟨Z1735,(R Z5761 u106 106),Z1735,Z1735⟩,⟨Z2713,Z7062,Z2713,Z2713⟩,Z3595⟩,⟨⟨(R Z916 u90 90),(R (R Z5241 u32 32) u96 96),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R Z1971 u110 110),Z6022,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2859,Z7514,Z2859,Z2859⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4008 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z987 4),(R (R (R Z5343 u32 32) u90 90) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2033,Z6118,Z2033,Z2033⟩,⟨(R u57 Z2917 57),(R Z7722 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z249,(R (R Z4446 u32 32) u96 96),Z249,Z249⟩,⟨Z1178,(R (R Z5518 u32 32) u96 96),Z1178,Z1178⟩,⟨Z2278,Z6406,Z2278,Z2278⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z493,(R (R Z4787 u78 78) u90 90),Z493,Z493⟩,⟨Z1496,(R (R Z5647 u32 32) u96 96),Z1496,Z1496⟩,⟨(R u111 Z2488 111),Z6737,(R u111 Z2488 111),(R u111 Z2488 111)⟩,Z3418⟩,⟨⟨(R u79 Z733 79),(R Z4885 u78 78),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u4 Z1825 4),(R Z5788 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2743 117),Z7126,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3719⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4194 u91 91),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z5379 u90 90) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2078,Z6178,Z2078,Z2078⟩,(R u121 Z2943 121)⟩,⟨⟨Z330,Z4506,Z330,Z330⟩,⟨Z1231,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1231,Z1231⟩,⟨(R u46 Z2350 46),Z6486,(R u46 Z2350 46),(R u46 Z2350 46)⟩,(R Z3209 u110 110)⟩,⟨⟨(R u4 Z564 4),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z5680,(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨Z2576,Z6787,Z2576,Z2576⟩,Z3495⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R Z4902 u78 78),(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨(R u68 Z1860 68),Z5835,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2781 117),(R Z7282 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4290 u90 90),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1108,(R Z5412 u90 90),Z1108,Z1108⟩,⟨(R u46 Z2141 46),Z6254,(R u46 Z2141 46),(R u46 Z2141 46)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u68 Z371 68),(R Z4586 u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1311,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1311,Z1311⟩,⟨(R u46 Z2366 46),Z6538,(R u46 Z2366 46),(R u46 Z2366 46)⟩,Z3296⟩,⟨⟨Z619,(R Z4845 u78 78),Z619,Z619⟩,⟨(R u1 Z1668 1),Z5722,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2666,Z6934,Z2666,Z2666⟩,Z3564⟩,⟨⟨Z864,Z5131,Z864,Z864⟩,⟨Z1919,Z5962,Z1919,Z1919⟩,⟨(R u53 Z2819 53),Z7451,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3841⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4366 u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1128,(R (R Z5468 u91 91) u106 106),Z1128,Z1128⟩,⟨(R u111 Z2221 111),Z6326,(R u111 Z2221 111),(R u111 Z2221 111)⟩,Z3072⟩,⟨⟨(R u65 Z422 65),Z4690,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R Z5631 u32 32) u96 96),(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R (R Z1441 u90 90) u91 91) u96 96)⟩,⟨(R u111 Z2441 111),Z6630,(R u111 Z2441 111),(R u111 Z2441 111)⟩,Z3351⟩,⟨⟨Z657,(R (R Z4867 u78 78) u106 106),Z657,Z657⟩,⟨Z1761,(R Z5766 u106 106),Z1761,Z1761⟩,⟨Z2717,Z7071,Z2717,Z2717⟩,Z3620⟩,⟨⟨Z940,(R Z5269 u106 106),Z940,Z940⟩,⟨(R Z1975 u110 110),Z6042,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z2883 u64 64),(R Z7530 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4018 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1002 68),(R (R (R Z5347 u32 32) u90 90) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2052,Z6127,Z2052,Z2052⟩,⟨(R u57 Z2927 57),Z7785,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z270,(R (R Z4456 u32 32) u96 96),Z270,Z270⟩,⟨Z1182,Z5571,Z1182,Z1182⟩,⟨(R Z2290 u106 106),Z6422,(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R Z518 u15 15),(R (R Z4792 u78 78) u90 90),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1500,(R (R Z5652 u32 32) u96 96),Z1500,Z1500⟩,⟨Z2498,Z6746,Z2498,Z2498⟩,Z3425⟩,⟨⟨(R u79 Z737 79),(R Z4889 u78 78),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u4 Z1833 4),Z5802,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2748 117),Z7135,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4203 u32 32) u96 96),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1058 117),(R Z5387 u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2082,Z6194,Z2082,Z2082⟩,(R u57 Z2947 57)⟩,⟨⟨(R u4 Z340 4),Z4522,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1239 57),(R (R Z5602 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u46 Z2354 46),Z6497,(R u46 Z2354 46),(R u46 Z2354 46)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1553,Z5688,Z1553,Z1553⟩,⟨Z2607,Z6821,Z2607,Z2607⟩,Z3503⟩,⟨⟨Z758,(R (R (R Z5089 u32 32) u91 91) u96 96),Z758,Z758⟩,⟨Z1871,Z5843,Z1871,Z1871⟩,⟨(R u117 Z2785 117),Z7297,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3794⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4314 u91 91),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1116,(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),Z1116,Z1116⟩,⟨(R u46 Z2149 46),Z6270,(R u46 Z2149 46),(R u46 Z2149 46)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u68 Z378 68),Z4620,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1349,(R (R Z5618 u32 32) u96 96),Z1349,Z1349⟩,⟨(R u111 Z2429 111),Z6562,(R u111 Z2429 111),(R u111 Z2429 111)⟩,Z3304⟩,⟨⟨(R u79 Z637 79),(R Z4853 u78 78),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u65 Z1694 65),(R Z5753 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2670,Z7003,Z2670,Z2670⟩,Z3575⟩,⟨⟨Z885,(R Z5215 u91 91),Z885,Z885⟩,⟨(R u46 Z1935 46),Z5978,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2833 117),Z7477,(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4422 u32 32) u96 96),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1135,(R Z5480 u91 91),Z1135,Z1135⟩,⟨Z2239,Z6350,Z2239,Z2239⟩,Z3084⟩,⟨⟨(R u65 Z430 65),Z4708,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R Z5635 u32 32) u96 96),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u111 (R u79 Z2446 79) 111),Z6654,(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,Z3357⟩,⟨⟨(R u46 Z661 46),(R Z4871 u78 78),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1765,(R Z5773 u106 106),Z1765,Z1765⟩,⟨(R u53 Z2726 53),Z7080,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3637⟩,⟨⟨Z966,Z5294,Z966,Z966⟩,⟨Z1990,Z6058,Z1990,Z1990⟩,⟨Z2901,Z7576,Z2901,Z2901⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4038 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1010 68),(R (R (R Z5351 u32 32) u90 90) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2059,Z6142,Z2059,Z2059⟩,⟨(R u121 Z2932 121),(R Z7807 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4468 u32 32) u96 96),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1207 u32 32),(R (R Z5590 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2294 u106 106),(R Z6446 u64 64),(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3158⟩,⟨⟨(R u4 Z548 4),(R (R Z4797 u78 78) u90 90),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1508,(R Z5663 u106 106),Z1508,Z1508⟩,⟨Z2507,Z6768,Z2507,Z2507⟩,Z3443⟩,⟨⟨(R u111 (R u79 Z741 79) 111),(R Z4893 u78 78),(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨(R u4 Z1838 4),Z5815,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2754 53),Z7165,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4228,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5401 u90 90),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u57 Z2095 57),Z6214,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u4 Z347 4),(R Z4558 u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1280 121),(R (R Z5606 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u46 Z2358 46),Z6506,(R u46 Z2358 46),(R u46 Z2358 46)⟩,Z3246⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1571,Z5694,Z1571,Z1571⟩,⟨Z2623,Z6857,Z2623,Z2623⟩,Z3534⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R (R Z5119 u32 32) u96 96),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R u53 Z1888 53),Z5855,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2789 117),Z7423,(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4326 u91 91),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1120,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1120,Z1120⟩,⟨Z2189,Z6294,Z2189,Z2189⟩,(R u57 Z3014 57)⟩,⟨⟨(R u1 Z389 1),Z4650,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1394,(R (R Z5623 u32 32) u96 96),Z1394,Z1394⟩,⟨(R u111 Z2433 111),Z6581,(R u111 Z2433 111),(R u111 Z2433 111)⟩,(R Z3315 u96 96)⟩,⟨⟨(R u79 Z641 79),(R (R Z4859 u78 78) u106 106),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1712,(R Z5757 u106 106),Z1712,Z1712⟩,⟨Z2690,Z7053,Z2690,Z2690⟩,Z3586⟩,⟨⟨(R Z911 u90 90),(R (R (R Z5237 u32 32) u96 96) u106 106),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1954,Z5998,Z1954,Z1954⟩,⟨(R u117 Z2843 117),Z7502,(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R (R Z4431 u32 32) u96 96) u106 106),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1155,(R Z5495 u91 91),Z1155,Z1155⟩,⟨Z2248,Z6366,Z2248,Z2248⟩,Z3095⟩,⟨⟨Z459,Z4726,Z459,Z459⟩,⟨Z1469,(R (R Z5639 u32 32) u96 96),Z1469,Z1469⟩,⟨(R u46 Z2465 46),(R Z6685 u64 64),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3376⟩,⟨⟨(R u46 Z665 46),(R Z4876 u78 78),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1788,(R Z5777 u106 106),Z1788,Z1788⟩,⟨(R u53 Z2735 53),(R Z7094 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3651⟩,⟨⟨Z970,(R (R (R Z5317 u90 90) u91 91) u106 106),Z970,Z970⟩,⟨Z2010,Z6078,Z2010,Z2010⟩,⟨Z2905,Z7661,Z2905,Z2905⟩,(R (R Z3987 u78 78) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3999 u32 32) u78 78) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z982 4),(R (R (R Z5340 u32 32) u90 90) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2026,Z6106,Z2026,Z2026⟩,⟨Z2910,Z7691,Z2910,Z2910⟩⟩,⟨⟨Z225,(R (R Z4442 u32 32) u96 96),Z225,Z225⟩,⟨Z1172,(R (R Z5513 u32 32) u96 96),Z1172,Z1172⟩,⟨Z2268,Z6394,Z2268,Z2268⟩,Z3100⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R (R Z4784 u78 78) u90 90) u91 91),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1479,(R (R Z5644 u32 32) u96 96),Z1479,Z1479⟩,⟨(R u111 Z2485 111),Z6732,(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3413⟩,⟨⟨(R u46 Z670 46),(R Z4881 u78 78),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1817,(R Z5782 u106 106),Z1817,Z1817⟩,⟨(R u117 Z2740 117),Z7120,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3691⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4174,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1023,(R Z5371 u90 90),Z1023,Z1023⟩,⟨Z2073,(R Z6166 u64 64),Z2073,Z2073⟩,(R u121 Z2938 121)⟩,⟨⟨(R u79 Z315 79),Z4486,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1224,(R (R Z5595 u32 32) u96 96),Z1224,Z1224⟩,⟨(R u111 Z2336 111),Z6466,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3206⟩,⟨⟨(R u4 Z560 4),(R Z4820 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1519,(R Z5669 u106 106),Z1519,Z1519⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6782,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3488⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R Z4898 u78 78),(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨(R u68 Z1854 68),Z5823,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2760 53),Z7196,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3758⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4266 u90 90),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1100,(R Z5409 u90 90),Z1100,Z1100⟩,⟨(R u46 Z2137 46),Z6242,(R u46 Z2137 46),(R u46 Z2137 46)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u68 Z365 68),(R Z4574 u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1302,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1302,Z1302⟩,⟨(R u46 Z2363 46),(R Z6529 u64 64),(R u46 Z2363 46),(R u46 Z2363 46)⟩,Z3292⟩,⟨⟨Z605,(R Z4842 u78 78),Z605,Z605⟩,⟨(R u79 Z1599 79),(R Z5716 u106 106),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2660,Z6886,Z2660,Z2660⟩,Z3548⟩,⟨⟨(R u65 Z840 65),(R (R Z5124 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1911 117),Z5923,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2810 53),Z7432,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4350 u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1125,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1125,Z1125⟩,⟨(R u111 Z2216 111),Z6314,(R u111 Z2216 111),(R u111 Z2216 111)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u65 Z415 65),Z4674,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1418,(R (R Z5628 u32 32) u96 96),Z1418,Z1418⟩,⟨(R u111 Z2438 111),Z6610,(R u111 Z2438 111),(R u111 Z2438 111)⟩,Z3331⟩,⟨⟨Z654,(R (R Z4864 u78 78) u106 106),Z654,Z654⟩,⟨Z1738,(R Z5762 u106 106),Z1738,Z1738⟩,⟨Z2714,Z7066,Z2714,Z2714⟩,Z3596⟩,⟨⟨Z917,(R (R Z5243 u32 32) u96 96),Z917,Z917⟩,⟨(R Z1972 u110 110),(R Z6026 u64 64),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2878,Z7516,Z2878,Z2878⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4012 u78 78) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z989 4),(R (R (R Z5344 u32 32) u90 90) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2038,Z6122,Z2038,Z2038⟩,⟨(R u57 Z2918 57),(R Z7726 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z250,(R (R Z4450 u32 32) u96 96),Z250,Z250⟩,⟨Z1179,(R (R Z5519 u32 32) u96 96),Z1179,Z1179⟩,⟨Z2285,Z6410,Z2285,Z2285⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R Z514 u15 15),(R (R (R Z4789 u78 78) u90 90) u106 106),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1497,(R (R Z5648 u32 32) u96 96),Z1497,Z1497⟩,⟨(R u111 Z2489 111),Z6738,(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3420⟩,⟨⟨(R u79 Z734 79),(R Z4886 u78 78),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u4 Z1827 4),Z5794,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2744 117),Z7129,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3721⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4198,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1041 53),(R (R Z5380 u90 90) u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2079,Z6182,Z2079,Z2079⟩,(R u121 Z2944 121)⟩,⟨⟨Z334,Z4510,Z334,Z334⟩,⟨(R Z1232 u96 96),(R (R Z5599 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u46 Z2351 46),(R Z6490 u64 64),(R u46 Z2351 46),(R u46 Z2351 46)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),Z5683,(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨Z2581,Z6791,Z2581,Z2581⟩,Z3498⟩,⟨⟨(R u111 (R u79 Z750 79) 111),(R Z4903 u78 78),(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨(R u68 Z1862 68),Z5838,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2782 117),(R Z7292 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3786⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4306 u90 90),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1110,(R Z5424 u91 91),Z1110,Z1110⟩,⟨(R u46 Z2143 46),Z6258,(R u46 Z2143 46),(R u46 Z2143 46)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u68 Z372 68),Z4590,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1313,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1313,Z1313⟩,⟨(R u46 Z2367 46),Z6542,(R u46 Z2367 46),(R u46 Z2367 46)⟩,Z3298⟩,⟨⟨(R Z620 u15 15),(R Z4846 u78 78),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1680,Z5730,Z1680,Z1680⟩,⟨Z2667,Z6940,Z2667,Z2667⟩,Z3566⟩,⟨⟨Z871,(R (R (R Z5195 u32 32) u90 90) u96 96),Z871,Z871⟩,⟨Z1924,Z5966,Z1924,Z1924⟩,⟨(R u53 Z2820 53),(R Z7452 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4368 u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1129,(R (R Z5472 u91 91) u106 106),Z1129,Z1129⟩,⟨(R u111 Z2222 111),Z6330,(R u111 Z2222 111),(R u111 Z2222 111)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u65 Z424 65),Z4692,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1442 u90 90) u91 91) u96 96),(R (R Z5632 u32 32) u96 96),(R (R (R Z1442 u90 90) u91 91) u96 96),(R (R (R Z1442 u90 90) u91 91) u96 96)⟩,⟨(R u111 (R u79 Z2442 79) 111),Z6634,(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,Z3352⟩,⟨⟨Z658,(R Z4868 u78 78),Z658,Z658⟩,⟨(R Z1762 u106 106),(R Z5767 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2718,Z7072,Z2718,Z2718⟩,Z3621⟩,⟨⟨Z941,(R Z5270 u106 106),Z941,Z941⟩,⟨(R Z1976 u110 110),Z6046,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2892,Z7540,Z2892,Z2892⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4024 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1004 68),(R (R (R Z5348 u32 32) u90 90) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2055,Z6130,Z2055,Z2055⟩,⟨(R u57 Z2928 57),(R Z7786 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4458 u32 32) u96 96),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1186,(R (R Z5587 u32 32) u96 96),Z1186,Z1186⟩,⟨(R Z2291 u106 106),Z6426,(R Z2291 u106 106),(R Z2291 u106 106)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u79 Z532 79),(R (R Z4793 u78 78) u90 90),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1505,Z5655,Z1505,Z1505⟩,⟨Z2499,(R Z6747 u64 64),Z2499,Z2499⟩,Z3427⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R Z4890 u78 78),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨(R u4 Z1834 4),Z5804,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2749 117),(R Z7136 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4206,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1062 117),(R Z5388 u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2083,Z6202,Z2083,Z2083⟩,(R u57 Z2948 57)⟩,⟨⟨(R u4 Z341 4),Z4528,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1242 57),(R (R Z5603 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u46 Z2355 46),Z6498,(R u46 Z2355 46),(R u46 Z2355 46)⟩,(R u111 Z3243 111)⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1564,Z5689,Z1564,Z1564⟩,⟨Z2608,Z6823,Z2608,Z2608⟩,Z3505⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z5102 u32 32) u96 96),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u53 Z1874 53),Z5845,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2786 117),Z7301,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z4318 u32 32) u91 91) u96 96),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1117,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1117,Z1117⟩,⟨Z2151,Z6274,Z2151,Z2151⟩,(R u57 Z3011 57)⟩,⟨⟨(R u68 Z379 68),Z4630,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1358,(R (R Z5619 u32 32) u96 96),Z1358,Z1358⟩,⟨(R u111 Z2430 111),Z6570,(R u111 Z2430 111),(R u111 Z2430 111)⟩,Z3307⟩,⟨⟨(R u79 Z638 79),(R Z4854 u78 78),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u65 Z1698 65),(R Z5754 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2671,(R Z7026 u64 64),Z2671,Z2671⟩,Z3581⟩,⟨⟨Z887,Z5228,Z887,Z887⟩,⟨Z1937,Z5982,Z1937,Z1937⟩,⟨(R u117 Z2834 117),(R Z7478 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4426 u32 32) u96 96),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1136,(R Z5492 u91 91),Z1136,Z1136⟩,⟨Z2242,Z6354,Z2242,Z2242⟩,Z3086⟩,⟨⟨(R u65 Z431 65),Z4714,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1446 u90 90) u96 96),(R (R Z5636 u32 32) u96 96),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨(R u111 (R u79 Z2447 79) 111),Z6666,(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,Z3359⟩,⟨⟨(R u46 Z662 46),(R Z4872 u78 78),(R u46 Z662 46),(R u46 Z662 46)⟩,⟨Z1768,(R Z5774 u106 106),Z1768,Z1768⟩,⟨(R u53 Z2728 53),(R Z7081 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3641⟩,⟨⟨(R Z967 u91 91),Z5297,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1998 u47 47),Z6062,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2902,Z7586,Z2902,Z2902⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4040 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1012 68),(R Z5352 u90 90),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2064,Z6145,Z2064,Z2064⟩,⟨(R u121 Z2933 121),(R Z7817 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z281,Z4470,Z281,Z281⟩,⟨(R Z1208 u32 32),(R (R Z5591 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u46 Z2302 46),Z6450,(R u46 Z2302 46),(R u46 Z2302 46)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u4 Z551 4),(R (R Z4799 u78 78) u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1509,(R Z5664 u106 106),Z1509,Z1509⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6769,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3469⟩,⟨⟨(R u79 Z742 79),(R Z4894 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1839,Z5818,Z1839,Z1839⟩,⟨(R u53 Z2755 53),(R Z7166 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4250,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1076,(R Z5404 u90 90),Z1076,Z1076⟩,⟨(R u121 Z2121 121),Z6226,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u4 Z351 4),(R Z4564 u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5607 u32 32) u96 96),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u46 Z2359 46),Z6510,(R u46 Z2359 46),(R u46 Z2359 46)⟩,(R u111 Z3247 111)⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1574 u15 15) u32 32),Z5695,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2634,Z6861,Z2634,Z2634⟩,Z3540⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z5120 u32 32) u96 96),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u117 Z1900 117),Z5865,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2806,Z7426,Z2806,Z2806⟩,Z3827⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4330 u91 91) u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1121,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1121,Z1121⟩,⟨Z2193,Z6298,Z2193,Z2193⟩,(R u121 Z3026 121)⟩,⟨⟨(R u1 Z392 1),Z4654,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1396,(R (R Z5624 u32 32) u96 96),Z1396,Z1396⟩,⟨(R u111 (R u79 Z2434 79) 111),Z6582,(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,(R Z3316 u96 96)⟩,⟨⟨Z644,(R (R Z4860 u78 78) u106 106),Z644,Z644⟩,⟨Z1726,(R Z5758 u106 106),Z1726,Z1726⟩,⟨Z2694,Z7056,Z2694,Z2694⟩,Z3589⟩,⟨⟨Z913,(R (R Z5238 u32 32) u96 96),Z913,Z913⟩,⟨Z1957,Z6002,Z1957,Z1957⟩,⟨(R u117 Z2845 117),Z7504,(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1158,(R Z5500 u91 91),Z1158,Z1158⟩,⟨Z2254,Z6370,Z2254,Z2254⟩,Z3096⟩,⟨⟨Z461,(R (R Z4752 u78 78) u90 90),Z461,Z461⟩,⟨Z1470,(R (R Z5640 u32 32) u96 96),Z1470,Z1470⟩,⟨(R u46 Z2467 46),(R Z6686 u64 64),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3382⟩,⟨⟨Z666,(R Z4877 u78 78),Z666,Z666⟩,⟨Z1789,(R Z5778 u106 106),Z1789,Z1789⟩,⟨(R u53 Z2736 53),Z7107,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3652⟩,⟨⟨(R u4 Z973 4),(R (R Z5319 u90 90) u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u111 Z2012 111),Z6082,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨Z2906,(R Z7666 u64 64),Z2906,Z2906⟩,(R (R Z3988 u78 78) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23294 ok23294)
