import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s40824 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3350935) (lf 6936768487716607623190) (lf 90117)) (node (lf 88255274378863047984037892) (lf 9060712544) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140200551866527) (lf 16643981366) (lf 140200551866527) (lf 140200551866527)) (node (lf 130857723248810) (lf 1022424880303865918) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1384593) (lf 3539315) (lf 140750239547418) (lf 1384593)) (node (lf 26941055082509) (lf 16107044892) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124497688531337228) (lf 126459138850916) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 9445818463007429755056) (lf 8560009903114404757516) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14026940557) (lf 1080950780913909790) (lf 8560081973902582349860) (lf 14026940557)) (node (lf 11215841098488869093392) (lf 117658348077086) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14564384919) (lf 1022407284762116108) (lf 14564384919) (lf 14564384919)) (node (lf 136905641238745) (lf 7674566188674247294990) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 18143888236565) (lf 9060483126) (lf 7674701319752812838968) (lf 18143888236565)) (node (lf 31339772813337) (lf 11677728814) (lf 31339772813337) (lf 31339772813337)) (node (lf 1892455) (lf 124807723647002) (lf 1892455) (lf 1892455)) (node (lf 3260687) (lf 1153011674492731412) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1138823) (lf 3490125) (lf 7674701301061115166742) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 136348368339064) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15369543875) (lf 12482871354) (lf 15369543875) (lf 15369543875)) (node (lf 1957999) (lf 1022435876628267088) (lf 1957999) (lf 1957999))) (node (node (lf 42334217707533) (lf 3408255) (lf 8560036935707285307424) (lf 42334217707533)) (node (lf 130304007577741) (lf 117654187327516) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714383) (lf 113256140750924) (lf 16040714383) (lf 16040714383)) (node (lf 135256306630834) (lf 7010591487311040937996) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 10182836929063844724740) (lf 1026915281966759980) (lf 6789194543922755797030) (lf 10182836929063844724740)) (node (lf 1080961228892078224) (lf 9150512888952648220702) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14564384969) (lf 1022407284896333838) (lf 14564384969) (lf 14564384969)) (node (lf 68727329366077) (lf 7010591488410552565774) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 34636831121431) (lf 1116994971095728186) (lf 8560226102284798001212) (lf 34636831121431)) (node (lf 1531963) (lf 1035923578652721198) (lf 1531963) (lf 1531963)) (node (lf 1908841) (lf 1044959918857977888) (lf 1908841) (lf 1908841)) (node (lf 3244315) (lf 1153024868632461332) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1220741) (lf 3375457) (lf 882793492458504218) (lf 1220741)) (node (lf 7046766629) (lf 1035922479140667420) (lf 7046766629) (lf 7046766629)) (node (lf 8486466157489772093574) (lf 1026922976333529146) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16040911055) (lf 6051198665889813790732) (lf 16040911055) (lf 16040911055))) (node (node (lf 81605370651179753903570950) (lf 102263507337244) (lf 7231970441589584003104) (lf 81605370651179753903570950)) (node (lf 26941189316623) (lf 1117019159478976540) (lf 26941189316623) (lf 26941189316623)) (node (lf 101553901350691461298454544) (lf 1144027563506270286) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8121147495) (lf 6124985643284297842702) (lf 8121147495) (lf 8121147495))) (node (node (lf 963857191877664902) (lf 963865986695086126) (lf 7674701309857208188966) (lf 963857191877664902)) (node (lf 31339638464533) (lf 810742497369554988) (lf 31339638464533) (lf 31339638464533)) (node (lf 17114456223) (lf 124804502077460) (lf 17114456223) (lf 17114456223)) (node (lf 17114783983) (lf 5903633724897170210836) (lf 17114783983) (lf 17114783983))) (node (node (lf 10671546511) (lf 15436128358) (lf 8560262135479863541828) (lf 10671546511)) (node (lf 1548349) (lf 125356405981236) (lf 1548349) (lf 1548349)) (node (lf 108807751488355205353373736) (lf 1022421580158320678) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3227943) (lf 882787994900316182) (lf 3227943) (lf 3227943)))) (node (node (node (lf 335889) (lf 3228009) (lf 936845484885409818) (lf 335889)) (node (lf 3959791659) (lf 1144013269854748700) (lf 3959791659) (lf 3959791659)) (node (lf 15638012103) (lf 136353267253326) (lf 15638012103) (lf 15638012103)) (node (lf 132507191877809) (lf 828739301008424972) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1140973581) (lf 136347495137287) (lf 7674737335355692335136) (lf 1140973581)) (node (lf 105015105904783) (lf 8486285987109820284958) (lf 105015105904783) (lf 105015105904783)) (node (lf 1613973) (lf 131949717749856) (lf 1613973) (lf 1613973)) (node (lf 2039929) (lf 720654007852548110) (lf 2039929) (lf 2039929))) (node (node (lf 14563877015) (lf 1026919680013271092) (lf 7674701315354766327856) (lf 14563877015)) (node (lf 103915996881045) (lf 9150512896649229615148) (lf 103915996881045) (lf 103915996881045)) (node (lf 1876069) (lf 1022407285433204758) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 1044916484389945364) (lf 3547567) (lf 3547567))) (node (node (lf 88521290481808) (lf 131950321729612) (lf 88521290481808) (lf 88521290481808)) (node (lf 12685099188) (lf 9150611980239078457396) (lf 12685099188) (lf 12685099188)) (node (lf 9150666052578913616040) (lf 1022421581366280248) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3408183) (lf 8560009908611962896406) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 155655) (lf 3227973) (lf 6936804516513626652694) (lf 155655)) (node (lf 99517413499043) (lf 1035953267681312868) (lf 99517413499043) (lf 99517413499043)) (node (lf 139650796044446) (lf 113256140750902) (lf 139650796044446) (lf 139650796044446)) (node (lf 7584194637) (lf 1022435875420307518) (lf 7584194637) (lf 7584194637))) (node (node (lf 1646761) (lf 3449251) (lf 6125057710773940551712) (lf 1646761)) (node (lf 90673421238057828838834188) (lf 113254932774940) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 43435743043599) (lf 139653278580836) (lf 43435743043599) (lf 43435743043599)) (node (lf 958515) (lf 7231862344203410636812) (lf 958515) (lf 958515))) (node (node (lf 7674638256168252850316) (lf 810742499852582956) (lf 7674674287159932289060) (lf 7674638256168252850316)) (node (lf 97318524526761) (lf 131951999451166) (lf 97318524526761) (lf 97318524526761)) (node (lf 16577650839) (lf 1022420478901846028) (lf 16577650839) (lf 16577650839)) (node (lf 141303956185273) (lf 7010501416418004992014) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 33537051025429) (lf 131950321729590) (lf 1153035866164822072) (lf 33537051025429)) (node (lf 11511308765289750364184) (lf 136351119769646) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 108203214782563297027211302) (lf 127558583386138) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227925) (lf 6936768486617095995412) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335435) (lf 3457359) (lf 7674737329858134196246) (lf 1335435)) (node (lf 783718705347707014) (lf 927828389891653660) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 56630687899719) (lf 125356808634426) (lf 56630687899719) (lf 56630687899719)) (node (lf 7584210991) (lf 1044959922616074328) (lf 7584210991) (lf 7584210991))) (node (node (lf 81000834017446539126980612) (lf 3539327) (lf 7010555469509138186272) (lf 81000834017446539126980612)) (node (lf 130304812884109) (lf 117656066375708) (lf 130304812884109) (lf 130304812884109)) (node (lf 62127843434573) (lf 1144027563506122828) (lf 62127843434573) (lf 62127843434573)) (node (lf 8121131061) (lf 7674692288364302270476) (lf 8121131061) (lf 8121131061))) (node (node (lf 12147925139) (lf 1116987274514333740) (lf 7969786164642314584102) (lf 12147925139)) (node (lf 3557187603) (lf 1080950779504492574) (lf 3557187603) (lf 3557187603)) (node (lf 16711885001) (lf 1022420479036063758) (lf 16711885001) (lf 16711885001)) (node (lf 1711436586065690684) (lf 7674692289463813898254) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 34636696870927) (lf 13825064965) (lf 1153029269497610302) (lf 34636696870927)) (node (lf 94905178124558541550600218) (lf 1035923580129165358) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 57731273498665) (lf 1022418281489170468) (lf 57731273498665) (lf 57731273498665)) (node (lf 3490079) (lf 1153030366190682132) (lf 3490079) (lf 3490079)))) (node (node (node (lf 188423) (lf 3490145) (lf 1044923081459761178) (lf 188423)) (node (lf 11342766245) (lf 1144008871808172060) (lf 11342766245) (lf 11342766245)) (node (lf 5436416071) (lf 13825065036) (lf 5436416071) (lf 5436416071)) (node (lf 16040714415) (lf 7010429357724455305228) (lf 16040714415) (lf 16040714415))) (node (node (lf 113809185431691) (lf 229383) (lf 1153024869437767712) (lf 113809185431691)) (node (lf 34637770711055) (lf 131949717749788) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912791167120) (lf 1035945568885276758) (lf 114912791167120) (lf 114912791167120)) (node (lf 8523800663) (lf 1153002877996924942) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214797335) (lf 1026916381478387758) (lf 1153035864956862502) (lf 2214797335)) (node (lf 93091568025198314593337364) (lf 837764095133827116) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1585320401054597152) (lf 1022413882368851988) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 141304358969585) (lf 7010438369321756573716) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 1318945) (lf 16643981317) (lf 8560226107782356140102) (lf 1318945)) (node (lf 33539064438813) (lf 12080611380) (lf 33539064438813) (lf 33539064438813)) (node (lf 136905372803303) (lf 1022431475763118118) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457325) (lf 1044917583901573142) (lf 3457325) (lf 3457325)))) (node (node (node (lf 598057) (lf 3391851) (lf 846777889042399258) (lf 598057)) (node (lf 12550774955) (lf 136347495350300) (lf 12550774955) (lf 12550774955)) (node (lf 14564335817) (lf 125358687682646) (lf 14564335817) (lf 14564335817)) (node (lf 141303419347153) (lf 972854491231764492) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 2214731789) (lf 774706006386376734) (lf 7969930276531855818784) (lf 2214731789)) (node (lf 131404458745999) (lf 98966650126366) (lf 131404458745999) (lf 131404458745999)) (node (lf 1761367) (lf 9371981942711529554020) (lf 1761367) (lf 1761367)) (node (lf 13872496543863466164280) (lf 855761998686928910) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12416458905) (lf 1116991672560844852) (lf 1153029268558086192) (lf 12416458905)) (node (lf 9002839869819446395028) (lf 98967723868206) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 107598678076773038304280612) (lf 1022421579084578838) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227913) (lf 6789122476433113088020) (lf 3227913) (lf 3227913))) (node (node (lf 10805772432) (lf 1026933971449659397) (lf 10805772432) (lf 10805772432)) (node (lf 34638576148527) (lf 9371981916323250487348) (lf 34638576148527) (lf 34638576148527)) (node (lf 909411) (lf 1022435875017654328) (lf 909411) (lf 909411)) (node (lf 3178809) (lf 7231862349700968775702) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 548875) (lf 3162439) (lf 1153022669743390742) (lf 548875)) (node (lf 8412490009117514285188) (lf 1117018059967332359) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1597507) (lf 126450683084854) (lf 1597507) (lf 1597507)) (node (lf 7315693613) (lf 1022431477776384068) (lf 7315693613) (lf 7315693613))) (node (node (lf 1812045835) (lf 3391869) (lf 7010501426313609642016) (lf 1812045835)) (node (lf 103915460059301) (lf 8322121756) (lf 103915460059301) (lf 103915460059301)) (node (lf 12322920481182758518798) (lf 139653412798566) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 679987) (lf 7010510422517748121612) (lf 679987) (lf 679987))) (node (node (lf 1812127763) (lf 11543085061) (lf 7674692301558441803812) (lf 1812127763)) (node (lf 132503030849681) (lf 927828389892030494) (lf 132503030849681) (lf 132503030849681)) (node (lf 53332287348809) (lf 1022431474018287628) (lf 53332287348809) (lf 53332287348809)) (node (lf 9445854497302812360888) (lf 7674593210272011567118) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 33537319477261) (lf 12482723845) (lf 7674701321951836094524) (lf 33537319477261)) (node (lf 136901614280873) (lf 95663954690094) (lf 136901614280873) (lf 136901614280873)) (node (lf 135805324288167) (lf 1022413883174158368) (lf 135805324288167) (lf 135805324288167)) (node (lf 3162391) (lf 6936804515414115024916) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597603) (lf 3424599) (lf 1153035863883120662) (lf 1597603)) (node (lf 1035923583015338118) (lf 1116979577059786780) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217821732469624815622) (lf 12483264570) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8523735119) (lf 6124958620587021942796) (lf 8523735119) (lf 8523735119))) (node (node (lf 79174300680324) (lf 94566925828124) (lf 1153018272367902752) (lf 79174300680324)) (node (lf 8707709976289488486540) (lf 131948912312348) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843418185) (lf 8322285644) (lf 62127843418185) (lf 62127843418185)) (node (lf 16712114405) (lf 1153025967607234572) (lf 16712114405) (lf 16712114405))) (node (node (lf 47832447049751) (lf 95661135872005) (lf 7010591501604692099110) (lf 47832447049751)) (node (lf 12148170899) (lf 9150611968144450551838) (lf 12148170899) (lf 12148170899)) (node (lf 2089175) (lf 936826794463068174) (lf 2089175) (lf 2089175)) (node (lf 14093884496544902529086) (lf 1153025967741452302) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10551816850933027094542) (lf 14362386518) (lf 1153035866567475262) (lf 10551816850933027094542)) (node (lf 105016045559979) (lf 1035926877187260468) (lf 105016045559979) (lf 105016045559979)) (node (lf 66527500754985) (lf 1022425978070679588) (lf 66527500754985) (lf 66527500754985)) (node (lf 3277089) (lf 1153049057888632852) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1237127) (lf 3457381) (lf 882795691481792538) (lf 1237127)) (node (lf 11879653541) (lf 12080021532) (lf 11879653541) (lf 11879653541)) (node (lf 5973286981) (lf 15435874380) (lf 5973286981) (lf 5973286981)) (node (lf 13577312605488510992464) (lf 1153002877862707212) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 113811198697611) (lf 8926265372) (lf 7969849211738563002400) (lf 113811198697611)) (node (lf 105015240155307) (lf 6420241643651337650206) (lf 105015240155307) (lf 105015240155307)) (node (lf 131955422724240) (lf 9372026971011221946454) (lf 131955422724240) (lf 131955422724240)) (node (lf 7986667575) (lf 6493929531958414721038) (lf 7986667575) (lf 7986667575))) (node (node (lf 3825410069) (lf 1144009971924451374) (lf 7010591507102250238000) (lf 3825410069)) (node (lf 101716973740181) (lf 125355869110316) (lf 101716973740181) (lf 101716973740181)) (node (lf 1585320401054597152) (lf 1022424877485293588) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 17249059056) (lf 1153003977911222292) (lf 17249059056) (lf 17249059056))) (node (node (lf 53328528793617) (lf 1089660) (lf 8560262142076933308496) (lf 53328528793617)) (node (lf 68723570810925) (lf 927840485727911988) (lf 68723570810925) (lf 68723570810925)) (node (lf 136904835899593) (lf 1022418282294476848) (lf 136904835899593) (lf 136904835899593)) (node (lf 3178801) (lf 6493974572352735019030) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1253511) (lf 3408241) (lf 936852081955274778) (lf 1253511)) (node (lf 11745452171) (lf 102261024309276) (lf 11745452171) (lf 11745452171)) (node (lf 5302231115) (lf 14362312790) (lf 5302231115) (lf 5302231115)) (node (lf 141303419314353) (lf 6125039685380314759180) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 5436088337) (lf 10604290078) (lf 1153040262600785952) (lf 5436088337)) (node (lf 8781505959783715651726) (lf 86867861487646) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 48934106488855) (lf 9372063008604333998182) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303956299993) (lf 972855590743392270) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 32437673631771) (lf 1144013270325116980) (lf 8560262124484747264048) (lf 32437673631771)) (node (lf 34638441930775) (lf 11677384750) (lf 34638441930775) (lf 34638441930775)) (node (lf 134705812644005) (lf 1022435872735952918) (lf 134705812644005) (lf 134705812644005)) (node (lf 3195149) (lf 7674566191972782178324) (lf 3195149) (lf 3195149))) (node (node (lf 12013838499) (lf 113258624155726) (lf 12013838499) (lf 12013838499)) (node (lf 69823216705583) (lf 102261024309302) (lf 69823216705583) (lf 69823216705583)) (node (lf 614443) (lf 1022424880169648188) (lf 614443) (lf 614443)) (node (lf 3309881) (lf 6494001593950499291158) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 7674692293861860409366) (lf 1138821)) (node (lf 1368103) (lf 1117019159478976517) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 1035953265466703926) (lf 1613893) (lf 1613893)) (node (lf 16175177957) (lf 1022431477910601798) (lf 16175177957) (lf 16175177957))) (node (node (lf 11476787339) (lf 3506557) (lf 6789149504627947126816) (lf 11476787339)) (node (lf 97318390243469) (lf 1035941170838618140) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730831) (lf 16644014200) (lf 16040730831) (lf 16040730831)) (node (lf 2007219) (lf 7674638245168773726220) (lf 2007219) (lf 2007219))) (node (node (lf 97866602414227) (lf 927836090164428844) (lf 7674728330355460833316) (lf 97866602414227)) (node (lf 1080961229026328744) (lf 927828391100006430) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 12691792317210438467608) (lf 1022398488803180558) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 9445854496202495295672) (lf 7674638246268285353998) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 18144022454295) (lf 102263641866298) (lf 7674728343549600366652) (lf 18144022454295)) (node (lf 136351858458776) (lf 8855364992568851546158) (lf 136351858458776) (lf 136351858458776)) (node (lf 9076870068535266394310) (lf 1022424878290599968) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3293463) (lf 1153022669609173012) (lf 3293463) (lf 3293463)))) (node (node (node (lf 172037) (lf 3277145) (lf 792721498568917018) (lf 172037)) (node (lf 3825541159) (lf 94561624227868) (lf 3825541159) (lf 3825541159)) (node (lf 127008023109831) (lf 1080966172667117626) (lf 127008023109831) (lf 127008023109831)) (node (lf 17114734831) (lf 7674485122781442850828) (lf 17114734831) (lf 17114734831))) (node (node (lf 25840603766799) (lf 98959536390151) (lf 7969822190140798730272) (lf 25840603766799)) (node (lf 26941189349415) (lf 1080989262411497500) (lf 26941189349415) (lf 26941189349415)) (node (lf 62128917192777) (lf 8855401038958056620110) (lf 62128917192777) (lf 62128917192777)) (node (lf 16443547829) (lf 1153049057351761932) (lf 16443547829) (lf 16443547829))) (node (node (lf 84023517546408279848181766) (lf 11677319173) (lf 1153022670817132582) (lf 84023517546408279848181766)) (node (lf 1482805) (lf 95669054717996) (lf 1482805) (lf 1482805)) (node (lf 2089119) (lf 140747018625038) (lf 2089119) (lf 2089119)) (node (lf 17249067255) (lf 1153035863346249742) (lf 17249067255) (lf 17249067255))) (node (node (lf 105014166282383) (lf 786439) (lf 1153030369411907652) (lf 105014166282383)) (node (lf 104466222637234) (lf 12080218164) (lf 104466222637234) (lf 104466222637234)) (node (lf 66527500738601) (lf 140752723410980) (lf 66527500738601) (lf 66527500738601)) (node (lf 3260709) (lf 792716001010728982) (lf 3260709) (lf 3260709)))) (node (node (node (lf 204807) (lf 3457383) (lf 140748628738074) (lf 204807)) (node (lf 15637815465) (lf 1035926877187244060) (lf 15637815465) (lf 15637815465)) (node (lf 7047159881) (lf 117661569302606) (lf 7047159881) (lf 7047159881)) (node (lf 132507192074449) (lf 7010438364923710062604) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7600842263877932630150) (lf 125353386082332) (lf 7674728328156437577760) (lf 7600842263877932630150)) (node (lf 131403519221927) (lf 6641611579735509680158) (lf 131403519221927) (lf 131403519221927)) (node (lf 16443449541) (lf 1144039658134208608) (lf 16443449541) (lf 16443449541)) (node (lf 17114783975) (lf 7305586271203111387150) (lf 17114783975) (lf 17114783975))) (node (node (lf 5973155865) (lf 98964972601396) (lf 7010609521500759752752) (lf 5973155865)) (node (lf 103916265447589) (lf 139649520484396) (lf 103916265447589) (lf 103916265447589)) (node (lf 1876195) (lf 1044959918052671508) (lf 1876195) (lf 1876195)) (node (lf 3326211) (lf 828743699054936084) (lf 3326211) (lf 3326211))) (node (node (lf 87046200935750735069642768) (lf 17046741118) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 11658900734476825231388) (lf 98964368785460) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 9150666052579048063144) (lf 1022431476434206768) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3309873) (lf 7231844335302459260950) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1253509) (lf 3506545) (lf 891817184522125338) (lf 1253509)) (node (lf 1417261) (lf 14362001436) (lf 1417261) (lf 1417261)) (node (lf 12249124497688531386436) (lf 16107044960) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9445818464107210014896) (lf 7010483400919983849484) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 11879456911) (lf 86867861291013) (lf 6936723459416915230756) (lf 11879456911)) (node (lf 62125695688749) (lf 7600896314765679738910) (lf 62125695688749) (lf 62125695688749)) (node (lf 12618104419557713788998) (lf 1022398488668962828) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 136905775325369) (lf 6936696425724523053070) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10404224882845128286226) (lf 9060319286) (lf 7231970454783723536440) (lf 10404224882845128286226)) (node (lf 93696104730989123407855638) (lf 837765194645454894) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003074085041039229092) (lf 124805710135322) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326221) (lf 6789140490831622602772) (lf 3326221) (lf 3326221))) (node (node (lf 8338730055520019054755) (lf 125353386082400) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 69823216672799) (lf 786486) (lf 69823216672799) (lf 69823216672799)) (node (lf 1941675) (lf 1044959920737026108) (lf 1941675) (lf 1941675)) (node (lf 3473723) (lf 7305658333195195957270) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 7010555464011580047382) (lf 155653)) (node (lf 88255274414891845003001860) (lf 139646433230853) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140200551768223) (lf 1015862) (lf 140200551768223) (lf 140200551768223)) (node (lf 1941613) (lf 1022425979815510078) (lf 1941613) (lf 1941613))) (node (node (lf 1646737) (lf 3252619) (lf 140751447654426) (lf 1646737)) (node (lf 33538393350157) (lf 16643981340) (lf 33538393350157) (lf 33538393350157)) (node (lf 1695823) (lf 131956697071716) (lf 1695823) (lf 1695823)) (node (lf 974965) (lf 1153009474932572172) (lf 974965) (lf 974965))) (node (node (lf 11879587985) (lf 1144001175697211422) (lf 1153018272636338212) (lf 11879587985)) (node (lf 91882494582086001678942224) (lf 10603986974) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311441649815) (lf 1022408384273760268) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905641238713) (lf 7969714093854136991758) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 18143888236557) (lf 125353251864630) (lf 7969849224932702535736) (lf 18143888236557)) (node (lf 66524279136309) (lf 125356003328046) (lf 66524279136309) (lf 66524279136309)) (node (lf 57731273252903) (lf 124807857881114) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326223) (lf 6494001592850987663380) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1204359) (lf 3359055) (lf 7969849206241004863510) (lf 1204359)) (node (lf 88859811120685952419553286) (lf 86865042718748) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1026930679425286276) (lf 113262180548666) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7584211047) (lf 1044959922079203408) (lf 7584211047) (lf 7584211047))) (node (node (lf 42334217805837) (lf 3441023) (lf 1153012774809681952) (lf 42334217805837)) (node (lf 103915460010125) (lf 1035945568885194780) (lf 103915460010125) (lf 103915460010125)) (node (lf 1071971074416623758) (lf 1026933971449659468) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2007157) (lf 1153022669072302092) (lf 2007157) (lf 2007157))) (node (node (lf 10182836931262867980292) (lf 1035922481221517356) (lf 6936768496512700645414) (lf 10182836931262867980292)) (node (lf 1466419) (lf 8855401012569777553438) (lf 1466419) (lf 1466419)) (node (lf 16711885015) (lf 1022408384407977998) (lf 16711885015) (lf 16711885015)) (node (lf 1711436586065756268) (lf 7674674275065304383502) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 34636831121423) (lf 1144016568994218042) (lf 1153035866433257532) (lf 34636831121423)) (node (lf 34638710399003) (lf 1080959575597514798) (lf 34638710399003) (lf 34638710399003)) (node (lf 62129454243941) (lf 140752723378208) (lf 62129454243941) (lf 62129454243941)) (node (lf 3277083) (lf 7674701299961603538964) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1351813) (lf 3408225) (lf 891800691847462938) (lf 1351813)) (node (lf 3825606697) (lf 1080958476085461020) (lf 3825606697) (lf 3825606697)) (node (lf 8486466157489704943750) (lf 1080966172667281466) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911023) (lf 6124985642184786214924) (lf 16040911023) (lf 16040911023))) (node (node (lf 81605370723237347941498886) (lf 102263641554972) (lf 7674692299359418548256) (lf 81605370723237347941498886)) (node (lf 61026184060967) (lf 126452159528988) (lf 61026184060967) (lf 61026184060967)) (node (lf 132505178595529) (lf 9150611994532729618510) (lf 132505178595529) (lf 132505178595529)) (node (lf 8121147479) (lf 6493920524759159963662) (lf 8121147479) (lf 8121147479))) (node (node (lf 963857191810515078) (lf 963865986829303854) (lf 7969849215037097885734) (lf 963857191810515078)) (node (lf 64325255864341) (lf 11543167020) (lf 64325255864341) (lf 64325255864341)) (node (lf 139652339712158) (lf 1022405086275698708) (lf 139652339712158) (lf 139652339712158)) (node (lf 17114783935) (lf 6051207677487115059220) (lf 17114783935) (lf 17114783935))) (node (node (lf 12819095703) (lf 15436144742) (lf 1153040265016705092) (lf 12819095703)) (node (lf 33539064504365) (lf 126455917625396) (lf 33539064504365) (lf 33539064504365)) (node (lf 132506789404901) (lf 1022424878693253158) (lf 132506789404901) (lf 132506789404901)) (node (lf 3260711) (lf 891795194289274902) (lf 3260711) (lf 3260711)))) (node (node (node (lf 598033) (lf 3260777) (lf 972874282441244698) (lf 598033)) (node (lf 3959808043) (lf 102258474139676) (lf 3959808043) (lf 3959808043)) (node (lf 14027399365) (lf 13825441870) (lf 14027399365) (lf 14027399365)) (node (lf 141303419347177) (lf 846753699786342412) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 2214731791) (lf 136348502523932) (lf 7969885240535582031904) (lf 2214731791)) (node (lf 105015105872015) (lf 9150368773764572102686) (lf 105015105872015) (lf 105015105872015)) (node (lf 2007189) (lf 1144046255204073568) (lf 2007189) (lf 2007189)) (node (lf 66528306077785) (lf 747675606019424270) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10805780629) (lf 1026919677798285319) (lf 7969849220534656024624) (lf 10805780629)) (node (lf 6936804533563976614036) (lf 963864886579478572) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64328477483045) (lf 1022408384944848918) (lf 64328477483045) (lf 64328477483045)) (node (lf 3383707) (lf 140747420680212) (lf 3383707) (lf 3383707))) (node (node (lf 10805821592) (lf 136348368306252) (lf 10805821592) (lf 10805821592)) (node (lf 12685099180) (lf 9371972909123995729972) (lf 12685099180) (lf 12685099180)) (node (lf 909421) (lf 1022424879901212728) (lf 909421) (lf 909421)) (node (lf 3424567) (lf 1153009475603660822) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548871) (lf 3260741) (lf 7010591492808599076886) (lf 548871)) (node (lf 99517413531813) (lf 1080989263820882020) (lf 99517413531813) (lf 99517413531813)) (node (lf 1144019321196232862) (lf 117654187327542) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 7584194605) (lf 1044959920871243838) (lf 7584194605) (lf 7584194605))) (node (node (lf 7379454317793767374980) (lf 3187075) (lf 6493992592248802672672) (lf 7379454317793767374980)) (node (lf 97318390292645) (lf 6443073564) (lf 97318390292645) (lf 97318390292645)) (node (lf 12322920481182758551622) (lf 131956831289446) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 974947) (lf 7674584201973245181964) (lf 974947) (lf 974947))) (node (node (lf 1204243) (lf 810742494416699399) (lf 8560118002699601379364) (lf 1204243)) (node (lf 97318524526737) (lf 136350046027806) (lf 97318524526737) (lf 97318524526737)) (node (lf 135804116066455) (lf 1022421578413490188) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956054201) (lf 1153011674090078222) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 33537051025421) (lf 136348368306230) (lf 1153040264211398712) (lf 33537051025421)) (node (lf 94300641405253634983526424) (lf 11677958190) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 131407277777095) (lf 17181728794) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277077) (lf 7010555462912068419604) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597579) (lf 3490127) (lf 7969885235038023893014) (lf 1597579)) (node (lf 8486285992611741450374) (lf 86867861291036) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56630687948871) (lf 126456320278586) (lf 56630687948871) (lf 56630687948871)) (node (lf 8523735143) (lf 140752723837016) (lf 8523735143) (lf 8523735143))) (node (node (lf 81000834017453136398098436) (lf 9060139013) (lf 7674638256163890004000) (lf 81000834017453136398098436)) (node (lf 6936768500368374268044) (lf 1144031961552699420) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62128917192783) (lf 1080981565829988428) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389566565) (lf 7969840193544191967244) (lf 8389566565) (lf 8389566565))) (node (node (lf 12147957909) (lf 94566926483500) (lf 8560081975002093977638) (lf 12147957909)) (node (lf 3959873587) (lf 86869740879902) (lf 3959873587) (lf 3959873587)) (node (lf 16711884953) (lf 1022421578547707918) (lf 16711884953) (lf 16711884953)) (node (lf 14020088513050675347516) (lf 1153024868229808142) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 34636696838159) (lf 13825515598) (lf 7674737351848366751806) (lf 34636696838159)) (node (lf 94905178115550791936065562) (lf 1116988373421981742) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66528037642343) (lf 1022420480512458788) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178785) (lf 8560226080294565445652) (lf 3178785) (lf 3178785)))) (node (node (node (lf 319495) (lf 3514795) (lf 140748226035738) (lf 319495)) (node (lf 11879653543) (lf 11677319196) (lf 11879653543) (lf 11879653543)) (node (lf 5973286983) (lf 14362001484) (lf 5973286983) (lf 5973286983)) (node (lf 9372026984762097385646) (lf 7231790286609372577804) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 96217938927759) (lf 1105948) (lf 7231979448788838760480) (lf 96217938927759)) (node (lf 91277957943850287122169894) (lf 1144046255204073500) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1080978823360086160) (lf 117656066457686) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 8523800631) (lf 675618011176157198) (lf 8523800631) (lf 8523800631))) (node (node (lf 3825410071) (lf 1035923580867362862) (lf 8560262118987189125158) (lf 3825410071)) (node (lf 93091568025196665124454420) (lf 113261241024556) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 193520556769312) (lf 1022418280415428628) (lf 193520556769312) (lf 193520556769312)) (node (lf 141304291852528) (lf 7231799298206673846292) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 18144022470681) (lf 16644087928) (lf 1153035867104346182) (lf 18144022470681)) (node (lf 68723570860077) (lf 139650057355316) (lf 68723570860077) (lf 68723570860077)) (node (lf 132506789404841) (lf 1022435873809694758) (lf 132506789404841) (lf 132506789404841)) (node (lf 3408175) (lf 140747554897942) (lf 3408175) (lf 3408175)))) (node (node (node (lf 79791760605869320014184452) (lf 3457387) (lf 855785088431357978) (lf 79791760605869320014184452)) (node (lf 11611234443) (lf 8321941532) (lf 11611234443) (lf 11611234443)) (node (lf 15638077641) (lf 126458199326806) (lf 15638077641) (lf 15638077641)) (node (lf 141303419347121) (lf 1044912086343434252) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 3288473613) (lf 810734803405406238) (lf 8560226086891635212320) (lf 3288473613)) (node (lf 7010555477762724118670) (lf 810734799445983262) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48934106587207) (lf 9372026978707803340900) (lf 48934106587207) (lf 48934106587207)) (node (lf 13872496543863466033208) (lf 882783596853805070) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14563942553) (lf 1116991671687872519) (lf 1153030368069730352) (lf 14563942553)) (node (lf 9002857884217955877012) (lf 7600869301964008489006) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 107598678076771388835266596) (lf 1022424877619511318) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260681) (lf 6936696429023057936404) (lf 3260681) (lf 3260681))) (node (node (lf 2617548835) (lf 1035941172919189582) (lf 2617548835) (lf 2617548835)) (node (lf 34638576148511) (lf 9150666023434607001652) (lf 34638576148511) (lf 34638576148511)) (node (lf 909387) (lf 1044959920468590648) (lf 909387) (lf 909387)) (node (lf 3211577) (lf 7305649325995941199894) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 286739) (lf 3211591) (lf 7010609507207108591638) (lf 286739)) (node (lf 8412526037914533249156) (lf 1144039658604183652) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4765294659) (lf 131948912312374) (lf 4765294659) (lf 4765294659)) (node (lf 8389501005) (lf 1022435875822960708) (lf 8389501005) (lf 8389501005))) (node (node (lf 1812062219) (lf 3416479) (lf 7231862355198526914592) (lf 1812062219)) (node (lf 95119232770189) (lf 139646433067036) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448519) (lf 136355548954736) (lf 14027448519) (lf 14027448519)) (node (lf 111830139851395718072385586) (lf 1153012773467504652) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10134659219) (lf 11543814188) (lf 1153024869706203172) (lf 10134659219)) (node (lf 132503030833321) (lf 86867861667870) (lf 132503030833321) (lf 132503030833321)) (node (lf 66526963769431) (lf 1022435872064864268) (lf 66526963769431) (lf 66526963769431)) (node (lf 9445854497302812229816) (lf 1153012773601722382) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 33537050976269) (lf 12483338298) (lf 7969849227131725791292) (lf 33537050976269)) (node (lf 136901614280857) (lf 927837187193028654) (lf 136901614280857) (lf 136901614280857)) (node (lf 128108608413863) (lf 1022418281220735008) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211543) (lf 7010591491709087449108) (lf 3211543) (lf 3211543)))) (node (node (node (lf 7158066364012550996100) (lf 3178841) (lf 1153040261929697302) (lf 7158066364012550996100)) (node (lf 1384489) (lf 86869740339228) (lf 1384489) (lf 1384489)) (node (lf 98531217821735768226848774) (lf 139650460008506) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8523735087) (lf 6493893502061884063756) (lf 8523735087) (lf 8523735087))) (node (node (lf 94567463469188) (lf 95666437472284) (lf 6936804522011184791584) (lf 94567463469188)) (node (lf 8707709974640019669132) (lf 8322285596) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192781) (lf 139646433230924) (lf 62128917192781) (lf 62128917192781)) (node (lf 2040053) (lf 7969876222341210996748) (lf 2040053) (lf 2040053))) (node (node (lf 84022336846697872777953286) (lf 95666437537838) (lf 7231952430489609371686) (lf 84022336846697872777953286)) (node (lf 12550824099) (lf 9150620975343705309214) (lf 12550824099) (lf 12550824099)) (node (lf 1761439) (lf 1022431474152505358) (lf 1761439) (lf 1761439)) (node (lf 1720444884832141374) (lf 1153029266276384782) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 88521357582479) (lf 14362001415) (lf 1153040264614051902) (lf 88521357582479)) (node (lf 103916399648939) (lf 98964368441396) (lf 103916399648939) (lf 103916399648939)) (node (lf 66528037642341) (lf 1022431475628900388) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178789) (lf 720658405899059222) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1368199) (lf 3359079) (lf 792724797103849498) (lf 1368199)) (node (lf 12416524453) (lf 98961147199516) (lf 12416524453) (lf 12416524453)) (node (lf 7047028805) (lf 16107044940) (lf 7047028805) (lf 7047028805)) (node (lf 13577312605488510992432) (lf 5903633720499123699724) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 113811198828687) (lf 6442680327) (lf 8560145022098342395936) (lf 113811198828687)) (node (lf 97318524510351) (lf 94568603549726) (lf 97318524510351) (lf 97318524510351)) (node (lf 1777861) (lf 1035953265466703968) (lf 1777861) (lf 1777861)) (node (lf 17114800375) (lf 6936651389728249266190) (lf 17114800375) (lf 17114800375))) (node (node (lf 5972893717) (lf 98964972421172) (lf 7674674293757002055728) (lf 5972893717)) (node (lf 103915996995749) (lf 126455380754476) (lf 103915996995749) (lf 103915996995749)) (node (lf 1859683) (lf 1022425976996937748) (lf 1859683) (lf 1859683)) (node (lf 141304291852528) (lf 720657306387431444) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 53328528777241) (lf 1015815) (lf 1153040265822011472) (lf 53328528777241)) (node (lf 68723570810909) (lf 9150548929844295155764) (lf 68723570810909) (lf 68723570810909)) (node (lf 136905372803273) (lf 1022420481317765168) (lf 136905372803273) (lf 136905372803273)) (node (lf 3211569) (lf 6789122477532624715798) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1384583) (lf 3441009) (lf 972880879511109658) (lf 1384583)) (node (lf 12550758563) (lf 102262903357468) (lf 12550758563) (lf 12550758563)) (node (lf 44535388921869) (lf 139652339056726) (lf 44535388921869) (lf 44535388921869)) (node (lf 132506789224625) (lf 6493974566855176880140) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5436219409) (lf 10603446279) (lf 1153049058693939232) (lf 5436219409)) (node (lf 8781505959783715618958) (lf 1035914782559354910) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 65426915254295) (lf 124805710831654) (lf 65426915254295) (lf 65426915254295)) (node (lf 141303956299961) (lf 140747018027022) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 32437539397651) (lf 102263507337270) (lf 1153040263674527792) (lf 32437539397651)) (node (lf 31339772698647) (lf 95663954509870) (lf 31339772698647) (lf 31339772698647)) (node (lf 128108474179749) (lf 1044959918186889238) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244301) (lf 7969714097152671875092) (lf 3244301) (lf 3244301))) (node (node (lf 11476983971) (lf 117656670437462) (lf 11476983971) (lf 11476983971)) (node (lf 69823216705567) (lf 622646) (lf 69823216705567) (lf 69823216705567)) (node (lf 109412288176133264657432618) (lf 1022425979681292348) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3359035) (lf 6789149499130388987926) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204357) (lf 3375437) (lf 7969840199041750106134) (lf 1204357)) (node (lf 56628540203047) (lf 126452763689062) (lf 56628540203047) (lf 56628540203047)) (node (lf 11953832472922519257092) (lf 1080989262411497526) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16175177901) (lf 1022435875957178438) (lf 16175177901) (lf 16175177901))) (node (node (lf 93468018966667) (lf 3539325) (lf 7010510433512864399392) (lf 93468018966667)) (node (lf 130304007577765) (lf 1080977167783411740) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448463) (lf 139654620758136) (lf 14027448463) (lf 14027448463)) (node (lf 2023651) (lf 7969786150348663422988) (lf 2023651) (lf 2023651))) (node (node (lf 1220629) (lf 963864887183458348) (lf 7969876235535350530084) (lf 1220629)) (node (lf 8855234388183685070992) (lf 8412643126002923978782) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12691900403601495359512) (lf 1022399588314824718) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1024123) (lf 7969786151448175050766) (lf 1024123) (lf 1024123))) (node (node (lf 18144022454287) (lf 1026922978548154426) (lf 7969876248729490063420) (lf 18144022454287)) (node (lf 1116994424494424216) (lf 927837189072076846) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 9076870068535266394278) (lf 1022425977802244128) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3326231) (lf 7010609506107596963860) (lf 3326231) (lf 3326231)))) (node (node (node (lf 303109) (lf 3293529) (lf 828750296124751898) (lf 303109)) (node (lf 7046766631) (lf 11543085084) (lf 7046766631) (lf 7046766631)) (node (lf 7896134315035445444742) (lf 927843784262795322) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175194319) (lf 1152999579327774732) (lf 16175194319) (lf 16175194319))) (node (node (lf 43433863553039) (lf 98965106622492) (lf 8560118000500578123808) (lf 43433863553039)) (node (lf 34637904994347) (lf 1117018059967332380) (lf 34637904994347) (lf 34637904994347)) (node (lf 62128917192721) (lf 1026933971449806926) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007221) (lf 5534689832924518449166) (lf 2007221) (lf 2007221))) (node (node (lf 711652314142883974) (lf 11678031918) (lf 7010609516003201613862) (lf 711652314142883974)) (node (lf 31339638579221) (lf 783720899605282860) (lf 31339638579221) (lf 31339638579221)) (node (lf 17114521807) (lf 140752723230734) (lf 17114521807) (lf 17114521807)) (node (lf 141304358953151) (lf 1153040261392826382) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10805829775) (lf 1106016) (lf 7969930296323065118788) (lf 10805829775)) (node (lf 104466222637226) (lf 113261777895476) (lf 104466222637226) (lf 104466222637226)) (node (lf 66528037642313) (lf 1022413883576811558) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309861) (lf 828744798566563862) (lf 3309861) (lf 3309861)))) (node (node (node (lf 335879) (lf 3506535) (lf 846773490995822618) (lf 335879)) (node (lf 15637881001) (lf 1080962874132037660) (lf 15637881001) (lf 15637881001)) (node (lf 13490512069) (lf 13825212494) (lf 13490512069) (lf 13490512069)) (node (lf 132507192074417) (lf 1153003977374351372) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7600842271574581174406) (lf 126452897726492) (lf 7969876233336327274528) (lf 7600842271574581174406)) (node (lf 105015240155279) (lf 783713200205316126) (lf 105015240155279) (lf 105015240155279)) (node (lf 14564237461) (lf 1080990361923141728) (lf 14564237461) (lf 14564237461)) (node (lf 17114783959) (lf 7674521152677973508110) (lf 17114783959) (lf 17114783959))) (node (node (lf 10268893333) (lf 927840488210939956) (lf 7674692308155511570480) (lf 10268893333)) (node (lf 103916265447573) (lf 963864884029259820) (lf 103916265447573) (lf 103916265447573)) (node (lf 1892579) (lf 140752723279892) (lf 1892579) (lf 1892579)) (node (lf 3416479) (lf 846758097832853524) (lf 3416479) (lf 3416479))) (node (node (lf 10625756950164884619280) (lf 17046683655) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 103916399665325) (lf 1144013269855109172) (lf 103916399665325) (lf 103916399665325)) (node (lf 8855486620552901755048) (lf 1044959919931719728) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3424565) (lf 7305631311597431685142) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1384581) (lf 3359091) (lf 936853181466918938) (lf 1384581)) (node (lf 26941055131661) (lf 786460) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827885064449117683724) (lf 16643981408) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8892402629997261095088) (lf 7231844329804901122060) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14026940559) (lf 1026907585519583262) (lf 7010510435711887654948) (lf 14026940559)) (node (lf 62125695688745) (lf 837756398552432670) (lf 62125695688745) (lf 62125695688745)) (node (lf 12618104419557713690646) (lf 1022399588180606988) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 141303956283625) (lf 7010483402019495477262) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10404224882845128286218) (lf 113258623778870) (lf 7674692312553558081592) (lf 10404224882845128286218)) (node (lf 93696104730988573316399126) (lf 837765196524503086) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8707908163813707907236) (lf 124806381305882) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3162383) (lf 6936714443421567451156) (lf 3162383) (lf 3162383))) (node (node (lf 1351717) (lf 126452897726560) (lf 1351717) (lf 1351717)) (node (lf 69823216607263) (lf 15301640246) (lf 69823216607263) (lf 69823216607263)) (node (lf 1958115) (lf 140750105632828) (lf 1958115) (lf 1958115)) (node (lf 3506491) (lf 7674593214670058078230) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 286725) (lf 3178821) (lf 7674638250666331865110) (lf 286725)) (node (lf 88255274414894044227608580) (lf 139647037456480) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 105015844126878) (lf 17046683702) (lf 105015844126878) (lf 105015844126878)) (node (lf 7584194661) (lf 936853182742134846) (lf 7584194661) (lf 7584194661))) (node (node (lf 1384601) (lf 3408249) (lf 140751984590874) (lf 1384601)) (node (lf 33538124849165) (lf 1015836) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535523106831) (lf 136354743648356) (lf 44535523106831) (lf 44535523106831)) (node (lf 958563) (lf 6789140486433576091660) (lf 958563) (lf 958563))) (node (node (lf 14027071633) (lf 1144001175831429150) (lf 6936804524210208047140) (lf 14027071633)) (node (lf 11216124826914795094032) (lf 125354929586206) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16577650887) (lf 1022413881831981068) (lf 16577650887) (lf 16577650887)) (node (lf 136905641107641) (lf 8560009904213916385294) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 33537319477275) (lf 126452763508790) (lf 1153025970560024632) (lf 33537319477275)) (node (lf 66524279136297) (lf 126455514972206) (lf 66524279136297) (lf 66524279136297)) (node (lf 108203214782563847118798918) (lf 124808529051674) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178773) (lf 7010510426915794632724) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335431) (lf 3408207) (lf 8560145016600784257046) (lf 1335431)) (node (lf 127004935774371) (lf 10603446300) (lf 127004935774371) (lf 127004935774371)) (node (lf 1630279) (lf 117660227125306) (lf 1630279) (lf 1630279)) (node (lf 8523751535) (lf 140751447810128) (lf 8523751535) (lf 8523751535))) (node (node (lf 80999653353768227677749252) (lf 3473791) (lf 6789194540624220913696) (lf 80999653353768227677749252)) (node (lf 130304812884133) (lf 1080981565829988380) (lf 130304812884133) (lf 130304812884133)) (node (lf 1712209) (lf 1117005965339246668) (lf 1712209) (lf 1712209)) (node (lf 8389599349) (lf 7010609501709550452748) (lf 8389599349) (lf 8389599349))) (node (node (lf 10182836931263069331460) (lf 1035922481355735084) (lf 7010555472807673069606) (lf 10182836931263069331460)) (node (lf 3691421747) (lf 9150548917749667250206) (lf 3691421747) (lf 3691421747)) (node (lf 14564384921) (lf 1022413881966198798) (lf 14564384921) (lf 14564384921)) (node (lf 14020088513050675347516) (lf 1153022669206519822) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 17044242358287) (lf 622597) (lf 1153040264479834172) (lf 17044242358287)) (node (lf 94905178124558541550665770) (lf 95665833902126) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66527500755045) (lf 1022408385884373028) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391773) (lf 1153025968144105492) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1613957) (lf 3440993) (lf 936836688792256538) (lf 1613957)) (node (lf 7046832169) (lf 1116987273641295900) (lf 7046832169) (lf 7046832169)) (node (lf 1646665) (lf 102262903668794) (lf 1646665) (lf 1646665)) (node (lf 17114718415) (lf 6493920523659648335884) (lf 17114718415) (lf 17114718415))) (node (node (lf 81605370723245044522893318) (lf 229381) (lf 7969840204539308245024) (lf 81605370723245044522893318)) (node (lf 34637904994319) (lf 1144040757645852700) (lf 34637904994319) (lf 34637904994319)) (node (lf 132505178595473) (lf 9150621001731984375886) (lf 132505178595473) (lf 132505178595473)) (node (lf 8121147447) (lf 6936642382528994508814) (lf 8121147447) (lf 8121147447))) (node (node (lf 1253401) (lf 95666437881902) (lf 1153025969352065062) (lf 1253401)) (node (lf 33538661720085) (lf 94564442882092) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332287299617) (lf 1022407285298987028) (lf 53332287299617) (lf 53332287299617)) (node (lf 17114718399) (lf 6789077440436839301140) (lf 17114718399) (lf 17114718399))) (node (node (lf 12819095695) (lf 16107217008) (lf 1153049061109858372) (lf 12819095695)) (node (lf 33539064504349) (lf 131953475846196) (lf 33539064504349) (lf 33539064504349)) (node (lf 136904835916005) (lf 1022425978204897318) (lf 136904835916005) (lf 136904835916005)) (node (lf 3309863) (lf 936831191234068502) (lf 3309863) (lf 3309863)))) (node (node (node (lf 335897) (lf 3309929) (lf 1044931877552914458) (lf 335897)) (node (lf 11745468587) (lf 442396) (lf 11745468587) (lf 11745468587)) (node (lf 14564270277) (lf 139651802185806) (lf 14564270277) (lf 14564270277)) (node (lf 132507057856721) (lf 855760899175301132) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3288473615) (lf 8926494748) (lf 8560181050895361425440) (lf 3288473615)) (node (lf 131404458746023) (lf 783713204902936606) (lf 131404458746023) (lf 131404458746023)) (node (lf 16443285653) (lf 139646433460320) (lf 16443285653) (lf 16443285653)) (node (lf 66527500640313) (lf 792711602964217870) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12416393365) (lf 1035926879268028468) (lf 1153025970023153712) (lf 12416393365)) (node (lf 9002857885867424759972) (lf 94566322274348) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 57731139018789) (lf 1022418280549646358) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178761) (lf 6051252713483388846100) (lf 3178761) (lf 3178761))) (node (node (lf 10805821584) (lf 8926494796) (lf 10805821584) (lf 10805821584)) (node (lf 12685050028) (lf 8855473082258443518004) (lf 12685050028) (lf 12685050028)) (node (lf 893003) (lf 1022425979412856888) (lf 893003) (lf 893003)) (node (lf 3473719) (lf 6125057705276382412822) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 155659) (lf 3293509) (lf 7674674279463350894614) (lf 155659)) (node (lf 125906229502117) (lf 1117018059967332357) (lf 125906229502117) (lf 125906229502117)) (node (lf 139650795946142) (lf 1035945568885194806) (lf 139650795946142) (lf 139650795946142)) (node (lf 8389501029) (lf 140752723623998) (lf 8389501029) (lf 8389501029))) (node (node (lf 1138699) (lf 3219847) (lf 6789140497428692369440) (lf 1138699)) (node (lf 103915728511147) (lf 125351037075484) (lf 103915728511147) (lf 103915728511147)) (node (lf 100949364581849158054887438) (lf 136354877866086) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 974899) (lf 7969732107153134878732) (lf 974899) (lf 974899))) (node (node (lf 1543675923) (lf 94566925910060) (lf 1153022670682914852) (lf 1543675923)) (node (lf 132503030849709) (lf 10604216350) (lf 132503030849709) (lf 132503030849709)) (node (lf 1108004270018969750) (lf 1022424876948422668) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 136904835801273) (lf 6936723447322287325198) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 18143888187405) (lf 8926494774) (lf 7231979464182001549372) (lf 18143888187405)) (node (lf 11511308765289750265880) (lf 139649654702126) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 131407277777063) (lf 1022407286104293408) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293461) (lf 7674638249566820237332) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1335443) (lf 3244369) (lf 1153030366324899862) (lf 1335443)) (node (lf 1035920284480454790) (lf 1026907583170199580) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 98530627489893313900199942) (lf 131953878499386) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449927759) (lf 140753059471464) (lf 7449927759) (lf 7449927759))) (node (node (lf 95117487743115) (lf 131950321729543) (lf 7969786161343779700768) (lf 95117487743115)) (node (lf 8707709976289488486564) (lf 125351037239324) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62127843434513) (lf 125351037239372) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389566517) (lf 1153024868095590412) (lf 8389566517) (lf 8389566517))) (node (node (lf 810731505810817156) (lf 1144008872412823596) (lf 1153018272770555942) (lf 810731505810817156)) (node (lf 12550840499) (lf 1144001175227203614) (lf 12550840499) (lf 12550840499)) (node (lf 1117012018962432152) (lf 1022424877082640398) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2089087) (lf 7674701296663068655630) (lf 2089087) (lf 2089087))) (node (node (lf 10551816850933027127318) (lf 13825531982) (lf 1153030369009254462) (lf 10551816850933027127318)) (node (lf 94905178124557991190806554) (lf 1144009971320455214) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 62129454243913) (lf 1022421580024102948) (lf 62129454243913) (lf 62129454243913)) (node (lf 3211553) (lf 1153035863748902932) (lf 3211553) (lf 3211553)))) (node (node (node (lf 581639) (lf 3391845) (lf 792723697592205338) (lf 581639)) (node (lf 12416524455) (lf 1116988373152940060) (lf 12416524455) (lf 12416524455)) (node (lf 7047028807) (lf 786508) (lf 7047028807) (lf 7047028807)) (node (lf 1974385) (lf 7674512144379207122956) (lf 1974385) (lf 1974385))) (node (node (lf 113811198713999) (lf 113258757996572) (lf 7305766425083811184672) (lf 113811198713999)) (node (lf 91277957943849737030778894) (lf 136347764326428) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131955422773392) (lf 1144031961552781398) (lf 131955422773392) (lf 131955422773392)) (node (lf 7986798679) (lf 5903633721598635327502) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972893719) (lf 1080959577006932014) (lf 1153040263003439142) (lf 5972893719)) (node (lf 103916265447603) (lf 117659287601196) (lf 103916265447603) (lf 103916265447603)) (node (lf 193520556703776) (lf 1022420479438716948) (lf 193520556703776) (lf 193520556703776)) (node (lf 141304291852528) (lf 7674521155976508391444) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 18144022470673) (lf 16643981319) (lf 8560262136579375169606) (lf 18144022470673)) (node (lf 68723570860061) (lf 927840484519936052) (lf 68723570860061) (lf 68723570860061)) (node (lf 136904835915977) (lf 1044959919260631078) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457327) (lf 6051252714582900473878) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1106053) (lf 3285391) (lf 140749836845082) (lf 1106053)) (node (lf 11745452195) (lf 139646432886812) (lf 11745452195) (lf 11745452195)) (node (lf 15638143177) (lf 131955757547606) (lf 15638143177) (lf 15638143177)) (node (lf 132507057660081) (lf 140746883809292) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5435957261) (lf 86870344515614) (lf 1153035864554209312) (lf 5435957261)) (node (lf 8781505959783715651750) (lf 10603642910) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48934106587159) (lf 9372063007504822370404) (lf 48934106587159) (lf 48934106587159)) (node (lf 13872496543862660726840) (lf 891790796242763790) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 14564139161) (lf 98964972994612) (lf 8560226095687728234544) (lf 14564139161)) (node (lf 9002857885867424645268) (lf 810743596881182766) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 130307766132933) (lf 1022425977131155478) (lf 130307766132933) (lf 130307766132933)) (node (lf 3293449) (lf 7010483405318030360596) (lf 3293449) (lf 3293449))) (node (node (lf 11208532131) (lf 1080977169192976462) (lf 11208532131) (lf 11208532131)) (node (lf 69823216705591) (lf 12482723894) (lf 69823216705591) (lf 69823216705591)) (node (lf 909355) (lf 140752723574840) (lf 909355) (lf 909355)) (node (lf 3227961) (lf 7674584207470803320854) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 548899) (lf 3227975) (lf 7231970436092025864214) (lf 548899)) (node (lf 8412526040113556504708) (lf 1144039658738401380) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13356277955) (lf 8322285622) (lf 13356277955) (lf 13356277955)) (node (lf 8389500973) (lf 1044959921273897028) (lf 8389500973) (lf 8389500973))) (node (node (lf 9597722763) (lf 3441021) (lf 8560027928508030550048) (lf 9597722763)) (node (lf 103915460059277) (lf 113256140750876) (lf 103915460059277) (lf 103915460059277)) (node (lf 131405666967751) (lf 16107143280) (lf 131405666967751) (lf 131405666967751)) (node (lf 2023669) (lf 6936768482219049484300) (lf 2023669) (lf 2023669))) (node (node (lf 12013707411) (lf 11543830572) (lf 8560145024297365651492) (lf 12013707411)) (node (lf 132503030833297) (lf 1026907583170576414) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332287348761) (lf 1044959917515800588) (lf 53332287348761) (lf 53332287348761)) (node (lf 9187586568371679461560) (lf 6936768483318561112078) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10478020867438799912972) (lf 102263507484730) (lf 8560145037491505184828) (lf 10478020867438799912972)) (node (lf 101716906541208) (lf 8412643134799017001006) (lf 101716906541208) (lf 101716906541208)) (node (lf 131407143297191) (lf 1022420480244023328) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227927) (lf 7674674278363839266836) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1089541) (lf 3211609) (lf 1153049058022850582) (lf 1089541)) (node (lf 2751782949) (lf 1144001175226662940) (lf 2751782949) (lf 2751782949)) (node (lf 127008023060679) (lf 927843783054819386) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449731119) (lf 6936615359831718608908) (lf 7449731119) (lf 7449731119))) (node (node (lf 94567664820356) (lf 95666571690012) (lf 7010591498306157215776) (lf 94567664820356)) (node (lf 8707709976289488437388) (lf 139646433230876) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750395921) (lf 125352647884876) (lf 53331750395921) (lf 53331750395921)) (node (lf 16712114357) (lf 1153035863212032012) (lf 16712114357) (lf 16712114357))) (node (node (lf 84023517438318590189256710) (lf 95666571755566) (lf 7674674288259443916838) (lf 84023517438318590189256710)) (node (lf 12550824083) (lf 1116979577328959518) (lf 12550824083) (lf 12550824083)) (node (lf 2089167) (lf 1022435872199081998) (lf 2089167) (lf 2089167)) (node (lf 1720444884832075838) (lf 1153030365788028942) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 105014166282391) (lf 786437) (lf 1153049060707205182) (lf 105014166282391)) (node (lf 105015911276715) (lf 102266661453876) (lf 105015911276715) (lf 105015911276715)) (node (lf 62129454227529) (lf 1022435873675477028) (lf 62129454227529) (lf 62129454227529)) (node (lf 3195173) (lf 738672804676976662) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1630343) (lf 3408231) (lf 855775192826560538) (lf 1630343)) (node (lf 15637749925) (lf 98962489376796) (lf 15637749925) (lf 15637749925)) (node (lf 5973352521) (lf 1015884) (lf 5973352521) (lf 5973352521)) (node (lf 13577312605488510795824) (lf 6124994649384040972300) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 6420178585566483398790) (lf 9060483100) (lf 1153025968949411872) (lf 6420178585566483398790)) (node (lf 105015240155303) (lf 774706002426953758) (lf 105015240155303) (lf 105015240155303)) (node (lf 2007257) (lf 1080989262411497568) (lf 2007257) (lf 2007257)) (node (lf 16712130791) (lf 7010438366023221690382) (lf 16712130791) (lf 16712130791))) (node (node (lf 3825475609) (lf 12080021509) (lf 8560118009296671146032) (lf 3825475609)) (node (lf 103915996995733) (lf 136350985551916) (lf 103915996995733) (lf 103915996995733)) (node (lf 827491) (lf 1022431474555158548) (lf 827491) (lf 827491)) (node (lf 17249009904) (lf 738671705165348884) (lf 17249009904) (lf 17249009904))) (node (node (lf 53328528777233) (lf 1106044) (lf 1153049061915164752) (lf 53328528777233)) (node (lf 68723570745373) (lf 1026919677798645812) (lf 68723570745373) (lf 68723570745373)) (node (lf 136905372803241) (lf 1022421580829409328) (lf 136905372803241) (lf 136905372803241)) (node (lf 3244337) (lf 6936696430122569564182) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1646727) (lf 3457393) (lf 140750105313306) (lf 1646727)) (node (lf 12550758539) (lf 622620) (lf 12550758539) (lf 12550758539)) (node (lf 42336231399437) (lf 15301640288) (lf 42336231399437) (lf 42336231399437)) (node (lf 141303419117745) (lf 6789122472035066576908) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 9731956877) (lf 10604306462) (lf 6494001601647080685604) (lf 9731956877)) (node (lf 8781505959233624260750) (lf 1116979577059983390) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 47834326425623) (lf 124807724097604) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775456473) (lf 6125039686479826386958) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 85231410240267290920763402) (lf 1089590) (lf 1153049059767681072) (lf 85231410240267290920763402)) (node (lf 34638307581975) (lf 95665833558062) (lf 34638307581975) (lf 34638307581975)) (node (lf 130307497435301) (lf 140752723296278) (lf 130307497435301) (lf 130307497435301)) (node (lf 3260685) (lf 8560009907512451268628) (lf 3260685) (lf 3260685))) (node (node (lf 12013854883) (lf 117656804655190) (lf 12013854883) (lf 12013854883)) (node (lf 34638307647519) (lf 13825065014) (lf 34638307647519) (lf 34638307647519)) (node (lf 1958125) (lf 1022431477239513148) (lf 1958125) (lf 1958125)) (node (lf 3391803) (lf 6936723451720333836310) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335429) (lf 3391821) (lf 8560136009401529499670) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 1144040758250029158) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 11953940559313576148996) (lf 1117019159478976566) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906676909) (lf 1044959921408114758) (lf 15906676909) (lf 15906676909))) (node (node (lf 1155085) (lf 3359103) (lf 7305658338692754096160) (lf 1155085)) (node (lf 103915728511117) (lf 1117005965339246620) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040714439) (lf 17046683772) (lf 16040714439) (lf 16040714439)) (node (lf 2023603) (lf 1153018271025725452) (lf 2023603) (lf 2023603))) (node (node (lf 83417800140907063963435012) (lf 94566926254124) (lf 8560226089090658467876) (lf 83417800140907063963435012)) (node (lf 1080961229026328720) (lf 8486430102297896402974) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 103972048137830297584074776) (lf 124804099424270) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1040507) (lf 1153018271159943182) (lf 1040507) (lf 1040507))) (node (node (lf 34636831121435) (lf 1035930177802911802) (lf 1153029269363392572) (lf 34636831121435)) (node (lf 136351858360472) (lf 9371873826633658515502) (lf 136351858360472) (lf 136351858360472)) (node (lf 9076843046387410583718) (lf 1022431475360464928) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3162395) (lf 7674692292762348781588) (lf 3162395) (lf 3162395)))) (node (node (node (lf 565253) (lf 3342681) (lf 846764694902669338) (lf 565253)) (node (lf 3288670245) (lf 94563100622876) (lf 3288670245) (lf 3288670245)) (node (lf 8486430125394151096454) (lf 8855364999165921312826) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175194287) (lf 666609712409772044) (lf 16175194287) (lf 16175194287))) (node (node (lf 43433863667727) (lf 8925921308) (lf 1153022670414479392) (lf 43433863667727)) (node (lf 26941189349391) (lf 1144039658134208540) (lf 26941189349391) (lf 26941189349391)) (node (lf 101553310987325458780586000) (lf 1080977167783559246) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023543) (lf 666610811921399822) (lf 2023543) (lf 2023543))) (node (node (lf 7895918115861830975622) (lf 11678048302) (lf 1153024869840420902) (lf 7895918115861830975622)) (node (lf 33538930286629) (lf 98967589650476) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430101663) (lf 140747018821646) (lf 14430101663) (lf 14430101663)) (node (lf 17249067247) (lf 1153049057485979662) (lf 17249067247) (lf 17249067247))) (node (node (lf 12819112095) (lf 15301910628) (lf 8560226106682844512324) (lf 12819112095)) (node (lf 103366643826858) (lf 117659824472116) (lf 103366643826858) (lf 103366643826858)) (node (lf 108807751456828358694338600) (lf 1022418281623388198) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3162407) (lf 846759197344481302) (lf 3162407) (lf 3162407)))) (node (node (node (lf 598023) (lf 3178857) (lf 855780690384781338) (lf 598023)) (node (lf 1400875) (lf 1116991671687872540) (lf 1400875) (lf 1400875)) (node (lf 14027399367) (lf 126457662455886) (lf 14027399367) (lf 14027399367)) (node (lf 141303419363537) (lf 720652908340920332) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 7600842271574514024582) (lf 131950321729564) (lf 8560172043696106668064) (lf 7600842271574514024582)) (node (lf 131404458762415) (lf 95668115193886) (lf 131404458762415) (lf 131404458762415)) (node (lf 16443449493) (lf 126452159529056) (lf 16443449493) (lf 16443449493)) (node (lf 16577781975) (lf 8559964868217642598414) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805780631) (lf 963869285229969460) (lf 1153024870511509552) (lf 10805780631)) (node (lf 101716973625493) (lf 1116987273641558060) (lf 101716973625493) (lf 101716973625493)) (node (lf 1859779) (lf 124804636295190) (lf 1859779) (lf 1859779)) (node (lf 3482023) (lf 855765297221812244) (lf 3482023) (lf 3482023))) (node (node (lf 10625756950164750401552) (lf 17046757502) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 103916332548268) (lf 8486529193584326639668) (lf 103916332548268) (lf 103916332548268)) (node (lf 9150634525732254580904) (lf 140752723509296) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3473717) (lf 7674566193072293806102) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1646725) (lf 3391859) (lf 972881979022753818) (lf 1646725)) (node (lf 24741897609229) (lf 15301640220) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249124497688531386380) (lf 1015904) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 9445818464107209818288) (lf 7674566187574735667212) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10805715085) (lf 1035914784640122910) (lf 1153012775078117412) (lf 10805715085)) (node (lf 62125695688721) (lf 10603823134) (lf 62125695688721) (lf 62125695688721)) (node (lf 14564384967) (lf 124803965206540) (lf 14564384967) (lf 14564384967)) (node (lf 141303956283609) (lf 7231844330904412749838) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10404224881745549475850) (lf 117656670355510) (lf 7969840217733447778360) (lf 10404224881745549475850)) (node (lf 1515577) (lf 113261375242286) (lf 1515577) (lf 1515577)) (node (lf 9003056068993060733092) (lf 124806918242330) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211535) (lf 7231862348601457147924) (lf 3211535) (lf 3211535))) (node (node (lf 55528894341157) (lf 131950321729632) (lf 55528894341157) (lf 55528894341157)) (node (lf 105015911243935) (lf 15435874358) (lf 105015911243935) (lf 105015911243935)) (node (lf 1958059) (lf 140752723607612) (lf 1958059) (lf 1958059)) (node (lf 3522875) (lf 8560036930209727168534) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 90119) (lf 3195205) (lf 1153018271696814102) (lf 90119)) (node (lf 95119098552483) (lf 1035953267547095140) (lf 95119098552483) (lf 95119098552483)) (node (lf 139650796044462) (lf 6443073590) (lf 139650796044462) (lf 139650796044462)) (node (lf 8389533805) (lf 1022431477373730878) (lf 8389533805) (lf 8389533805))) (node (node (lf 1646745) (lf 3424633) (lf 140753058463770) (lf 1646745)) (node (lf 90673421238059478307651596) (lf 17046683676) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 61028331806735) (lf 15301836900) (lf 61028331806735) (lf 61028331806735)) (node (lf 958547) (lf 6936714439023520940044) (lf 958547) (lf 958547))) (node (node (lf 14027202705) (lf 783720902088310828) (lf 7010591500505180471332) (lf 14027202705)) (node (lf 11216124826914660876304) (lf 126454441230366) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14430036119) (lf 1022418279878557708) (lf 14430036119) (lf 14430036119)) (node (lf 141303956185305) (lf 1153009475066789902) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 15944730714125) (lf 126452897726518) (lf 8560226100085774745656) (lf 15944730714125)) (node (lf 11511025036863824265240) (lf 131953073193006) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 108203214782563847118798886) (lf 124809065988122) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195157) (lf 1153012774004375572) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1204363) (lf 3440975) (lf 1153025968278323222) (lf 1204363)) (node (lf 127005338427555) (lf 86866519113756) (lf 127005338427555) (lf 127005338427555)) (node (lf 47834058006599) (lf 12483035194) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584211023) (lf 140752723771472) (lf 7584211023) (lf 7584211023))) (node (node (lf 81000833945388945089052676) (lf 3506559) (lf 6936768493214165762080) (lf 81000833945388945089052676)) (node (lf 130303739076749) (lf 1117010363385823260) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412365) (lf 113258019799116) (lf 53331750412365) (lf 53331750412365)) (node (lf 8121131109) (lf 7305757406889440149516) (lf 8121131109) (lf 8121131109))) (node (node (lf 99516071190675) (lf 1080958477495304236) (lf 7305703377987562766374) (lf 99516071190675)) (node (lf 3959857203) (lf 1026907583170740254) (lf 3959857203) (lf 3959857203)) (node (lf 136903762043081) (lf 1022418280012775438) (lf 136903762043081) (lf 136903762043081)) (node (lf 1711436586065756220) (lf 7010609502809062080526) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 34636696870935) (lf 1089612) (lf 1153049060572987452) (lf 34636696870935)) (node (lf 94905178124558541550665754) (lf 1144009971320225838) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 57731273498697) (lf 1022413883442593828) (lf 57731273498697) (lf 57731273498697)) (node (lf 3359007) (lf 1153029266679037972) (lf 3359007) (lf 3359007)))) (node (node (node (lf 122887) (lf 3473761) (lf 972865486348091418) (lf 122887)) (node (lf 7046897705) (lf 94566321848348) (lf 7046897705) (lf 7046897705)) (node (lf 4899528773) (lf 1144016568389992506) (lf 4899528773) (lf 4899528773)) (node (lf 17114718383) (lf 6936642381429482881036) (lf 17114718383) (lf 17114718383))) (node (node (lf 96216999387275) (lf 1089564) (lf 8560136014899087638560) (lf 96216999387275)) (node (lf 34637770743823) (lf 1117024657037197340) (lf 34637770743823) (lf 34637770743823)) (node (lf 131955422773448) (lf 9150666037728258162766) (lf 131955422773448) (lf 131955422773448)) (node (lf 8523800679) (lf 7010429358823966933006) (lf 8523800679) (lf 8523800679))) (node (node (lf 1677910037) (lf 95666572099630) (lf 1153030367398641702) (lf 1677910037)) (node (lf 93091568025198314593337380) (lf 102266124582956) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 193520556769360) (lf 1022408384810631188) (lf 193520556769360) (lf 193520556769360)) (node (lf 1153061708850118846) (lf 6936651393026784149524) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 855771900802154638) (lf 16107233392) (lf 7969930297422576746566) (lf 855771900802154638)) (node (lf 68723570860085) (lf 136351522422836) (lf 68723570860085) (lf 68723570860085)) (node (lf 128108608659625) (lf 936839988602601510) (lf 128108608659625) (lf 128108608659625)) (node (lf 3375405) (lf 972859988789903382) (lf 3375405) (lf 3375405)))) (node (node (node (lf 598041) (lf 3359083) (lf 140749299908634) (lf 598041)) (node (lf 11611234467) (lf 6442893340) (lf 11611234467) (lf 11611234467)) (node (lf 15638012101) (lf 14362083414) (lf 15638012101) (lf 15638012101)) (node (lf 132507057856689) (lf 936825693675929612) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5435957263) (lf 9060712476) (lf 1153030366995988512) (lf 5435957263)) (node (lf 131403384938639) (lf 6862999530218191224862) (lf 131403384938639) (lf 131403384938639)) (node (lf 134154915709076) (lf 9150621013826612281444) (lf 134154915709076) (lf 134154915709076)) (node (lf 13872496543863466164312) (lf 846754799297970190) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14563877013) (lf 1080962875541815348) (lf 7674728336952530599984) (lf 14563877013)) (node (lf 9002857885867424759956) (lf 1116987273910353964) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64328208785445) (lf 1022420479572934678) (lf 64328208785445) (lf 64328208785445)) (node (lf 3211529) (lf 6493974571253223391252) (lf 3211529) (lf 3211529))) (node (node (lf 88521290481808) (lf 113258758144078) (lf 88521290481808) (lf 88521290481808)) (node (lf 1564735) (lf 9150620987438333214772) (lf 1564735) (lf 1564735)) (node (lf 892971) (lf 1022431476971077688) (lf 892971) (lf 892971)) (node (lf 3522871) (lf 6789140491931134230550) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 286731) (lf 3342661) (lf 7969822184643240591382) (lf 286731)) (node (lf 6641602578041397330052) (lf 1117018060839911524) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1144019321196232862) (lf 125351037239350) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 7315693645) (lf 1022425980218163268) (lf 7315693645) (lf 7315693645))) (node (node (lf 1006739467) (lf 3375485) (lf 6936714450018637217824) (lf 1006739467)) (node (lf 97318390292621) (lf 131948912148508) (lf 97318390292621) (lf 97318390292621)) (node (lf 12322920481182758551566) (lf 15436054630) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 811059) (lf 6494001588452941152268) (lf 811059) (lf 811059))) (node (node (lf 1812111379) (lf 837764097616855084) (lf 7010609514903689986084) (lf 1812111379)) (node (lf 132503030849705) (lf 139648580960286) (lf 132503030849705) (lf 132503030849705)) (node (lf 1777753) (lf 1022425976460066828) (lf 1777753) (lf 1777753)) (node (lf 9445854497302812360920) (lf 7305658328797149446158) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 33537319477269) (lf 139647037456438) (lf 7305766440476973973564) (lf 33537319477269)) (node (lf 11511308765289616048152) (lf 927837185985052718) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 135805324288199) (lf 1022408385615937568) (lf 135805324288199) (lf 135805324288199)) (node (lf 3326229) (lf 1153018271562596372) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597587) (lf 3342673) (lf 7969930271034297679894) (lf 1597587)) (node (lf 1035923583082487942) (lf 1035914782559158300) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 98531217785703672605851654) (lf 136351925076026) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927727) (lf 5903597691702104670220) (lf 7449927727) (lf 7449927727))) (node (node (lf 774698310208405636) (lf 136348368306183) (lf 8560081971703559094304) (lf 774698310208405636)) (node (lf 8707655931444491223180) (lf 126450683084828) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750395977) (lf 131948912312396) (lf 53331750395977) (lf 53331750395977)) (node (lf 7852564533) (lf 7674701295563557027852) (lf 7852564533) (lf 7852564533))) (node (node (lf 1237015) (lf 810743599364210734) (lf 6936804525309719674918) (lf 1237015)) (node (lf 12148170915) (lf 8486529181489698734110) (lf 12148170915) (lf 12148170915)) (node (lf 1761487) (lf 1022425976594284558) (lf 1761487) (lf 1761487)) (node (lf 1720444884832141422) (lf 7969849201842958352398) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10551816850933027127310) (lf 14362001413) (lf 8560226103384309628990) (lf 10551816850933027127310)) (node (lf 105016045559987) (lf 98962489393204) (lf 105016045559987) (lf 105016045559987)) (node (lf 66527500755017) (lf 1022424878559035428) (lf 66527500755017) (lf 66527500755017)) (node (lf 3244321) (lf 1153040261795479572) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1171591) (lf 3424613) (lf 855774093314916378) (lf 1171591)) (node (lf 15637749927) (lf 98959670804508) (lf 15637749927) (lf 15637749927)) (node (lf 5436416069) (lf 15301640268) (lf 5436416069) (lf 5436416069)) (node (lf 62129454063665) (lf 8559955859918876213260) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 96217938911371) (lf 117656804573212) (lf 7674701306558673305632) (lf 96217938911371)) (node (lf 97318524510375) (lf 139646433460252) (lf 97318524510375) (lf 97318524510375)) (node (lf 1080978823360086160) (lf 8486529212276024311894) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 7986798647) (lf 6051207674188580175886) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214797333) (lf 1116988374025961518) (lf 6936804530807277813808) (lf 2214797333)) (node (lf 101716973740197) (lf 11543511084) (lf 101716973740197) (lf 101716973740197)) (node (lf 1585320401054597152) (lf 1022421578950361108) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 17249059064) (lf 7969669061156398088212) (lf 17249059064) (lf 17249059064))) (node (node (lf 53328528793629) (lf 1015813) (lf 1153040265150922822) (lf 53328528793629)) (node (lf 33538661785629) (lf 98962489573428) (lf 33538661785629) (lf 33538661785629)) (node (lf 136905372803301) (lf 140752723427366) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522863) (lf 6125039690877872898070) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1187975) (lf 3375473) (lf 855787287454646298) (lf 1187975)) (node (lf 12550791339) (lf 12482723868) (lf 12550791339) (lf 12550791339)) (node (lf 8560262142083443769540) (lf 136353804124246) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 141303419314385) (lf 6051252709085342334988) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3288604689) (lf 10603446277) (lf 8560262115688654241824) (lf 3288604689)) (node (lf 8781442908838841073806) (lf 963857187447685150) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 65426915254343) (lf 9372026979807314968678) (lf 65426915254343) (lf 65426915254343)) (node (lf 141303956300009) (lf 936826793187557390) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 17044376608787) (lf 1144013269854748677) (lf 1153035865627951152) (lf 17044376608787)) (node (lf 34638441930791) (lf 8486313017503677579310) (lf 34638441930791) (lf 34638441930791)) (node (lf 130307766132901) (lf 1022431474689376278) (lf 130307766132901) (lf 130307766132901)) (node (lf 3326217) (lf 7231844334202947633172) (lf 3326217) (lf 3326217))) (node (node (lf 11476967587) (lf 1117005966212005966) (lf 11476967587) (lf 11476967587)) (node (lf 34638576082975) (lf 927843783054671926) (lf 34638576082975) (lf 34638576082975)) (node (lf 811051) (lf 1022421581634715708) (lf 811051) (lf 811051)) (node (lf 3277113) (lf 7969732112650693017622) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260743) (lf 7305757412386998288406) (lf 77978150488493595035746308)) (node (lf 8412526040113757855876) (lf 1080990363332509798) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 124258103099587) (lf 139646433230902) (lf 124258103099587) (lf 124258103099587)) (node (lf 7315497005) (lf 140752723673156) (lf 7315497005) (lf 7315497005))) (node (node (lf 11476770955) (lf 3473789) (lf 1153011675298037792) (lf 11476770955)) (node (lf 103915728511141) (lf 1026933971449659420) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912858267791) (lf 139654083887216) (lf 114912858267791) (lf 114912858267791)) (node (lf 2007267) (lf 7010555458514021908492) (lf 2007267) (lf 2007267))) (node (node (lf 12013723795) (lf 94566926090284) (lf 1153025969217847332) (lf 12013723795)) (node (lf 797232803100295312) (lf 1080950779504328734) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 66526963769417) (lf 140752723214348) (lf 66526963769417) (lf 66526963769417)) (node (lf 9445854497302006923448) (lf 7010555459613533536270) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1302559) (lf 927843786745823290) (lf 1153025970828460092) (lf 1302559)) (node (lf 136351858458792) (lf 8486430111093989425198) (lf 136351858458792) (lf 136351858458792)) (node (lf 135805189808295) (lf 1022421579755667488) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277079) (lf 7969822183543728963604) (lf 3277079) (lf 3277079)))) (node (node (node (lf 106501) (lf 3227993) (lf 747685501624123418) (lf 106501)) (node (lf 3288670247) (lf 810742494416699420) (lf 3288670247) (lf 3288670247)) (node (lf 127007486173379) (lf 102261024456762) (lf 127007486173379) (lf 127007486173379)) (node (lf 16175194343) (lf 7010402336126691033100) (lf 16175194343) (lf 16175194343))) (node (node (lf 1171471) (lf 98964972404764) (lf 7674674284960909033504) (lf 1171471)) (node (lf 1433647) (lf 1035953265466703900) (lf 1433647) (lf 1433647)) (node (lf 62127843418129) (lf 139646433460300) (lf 62127843418129) (lf 62127843418129)) (node (lf 2007269) (lf 1153040261258608652) (lf 2007269) (lf 2007269))) (node (node (lf 84023517546404981246148614) (lf 837765197128482862) (lf 8560118003799113007142) (lf 84023517546404981246148614)) (node (lf 837768498751226002) (lf 9372062969021915398174) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1695903) (lf 1044959917650018318) (lf 1695903) (lf 1695903)) (node (lf 14093884496544902529086) (lf 7969930266636251168782) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805829783) (lf 1089632) (lf 8560181070686570725444) (lf 10805829783)) (node (lf 855787295844221098) (lf 837768493180338228) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 66527500738633) (lf 1044959919126413348) (lf 66527500738633) (lf 66527500738633)) (node (lf 3227941) (lf 747680004065935382) (lf 3227941) (lf 3227941)))) (node (node (node (lf 139271) (lf 3424615) (lf 1044926379994693658) (lf 139271)) (node (lf 12416589993) (lf 1026919677798285340) (lf 12416589993) (lf 12416589993)) (node (lf 7047094345) (lf 17046683724) (lf 7047094345) (lf 7047094345)) (node (lf 141303419363561) (lf 6936651388628737638412) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7600770206283894702214) (lf 125351036682247) (lf 7305793446681575456800) (lf 7600770206283894702214)) (node (lf 97318524477583) (lf 9150359766565317345310) (lf 97318524477583) (lf 97318524477583)) (node (lf 1777813) (lf 125352647884896) (lf 1777813) (lf 1777813)) (node (lf 16712130775) (lf 7231799294908138962958) (lf 16712130775) (lf 16712130775))) (node (node (lf 5972959257) (lf 12080685108) (lf 1153022671488221232) (lf 5972959257)) (node (lf 99517816152213) (lf 11543740460) (lf 99517816152213) (lf 99517816152213)) (node (lf 843875) (lf 1022435872601735188) (lf 843875) (lf 843875)) (node (lf 3195139) (lf 792714901499101204) (lf 3195139) (lf 3195139))) (node (node (lf 10625473221738958618640) (lf 17046683653) (lf 1153049062452035672) (lf 10625473221738958618640)) (node (lf 11658617006051033448476) (lf 1080962874132398132) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 9150666052579048063176) (lf 1022424879364341808) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3260721) (lf 7010483406417541988374) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1187973) (lf 3482023) (lf 882809985133166618) (lf 1187973)) (node (lf 6862972516324592599178) (lf 13825064988) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388872717) (lf 15435874400) (lf 44535388872717) (lf 44535388872717)) (node (lf 9445818464107210014928) (lf 6936696424625011425292) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10805715087) (lf 963857190736281630) (lf 6789149506826970382372) (lf 10805715087)) (node (lf 1450033) (lf 102265185058846) (lf 1450033) (lf 1450033)) (node (lf 65426780905495) (lf 1022395190134030348) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775456441) (lf 6493974567954688507918) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10404098780955983101962) (lf 8926101558) (lf 7010609525898806263864) (lf 10404098780955983101962)) (node (lf 93696104730989123407855654) (lf 102266258800686) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003074085041039229124) (lf 124805307432986) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3293453) (lf 1153009475469443092) (lf 3293453) (lf 3293453))) (node (node (lf 12013887651) (lf 125353251864672) (lf 12013887651) (lf 12013887651)) (node (lf 69823216672815) (lf 14362001462) (lf 69823216672815) (lf 69823216672815)) (node (lf 1941731) (lf 1022435875286089788) (lf 1941731) (lf 1941731)) (node (lf 3440955) (lf 7010510428015306260502) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1597573) (lf 3457357) (lf 1153024868766679062) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 131950321827952) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11953940561512800755716) (lf 131949717749814) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 131957302001836) (lf 140752723689542) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 24740957921293) (lf 3383707) (lf 7969741125347505913888) (lf 24740957921293)) (node (lf 130304812916909) (lf 113258019799068) (lf 130304812916909) (lf 130304812916909)) (node (lf 13893165199) (lf 963883575726948428) (lf 13893165199) (lf 13893165199)) (node (lf 1859763) (lf 6936804511016068513804) (lf 1859763) (lf 1859763))) (node (node (lf 10182728842672787832836) (lf 94567060471852) (lf 1153035864822644772) (lf 10182728842672787832836)) (node (lf 1080961229026295952) (lf 8855364983772758523934) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 12691900407449987383320) (lf 1022405085873045518) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1007675) (lf 6936804512115580141582) (lf 1007675) (lf 1007675))) (node (node (lf 18144022421519) (lf 1080966174076698682) (lf 1153030368875036732) (lf 18144022421519)) (node (lf 1116994424494424216) (lf 1026916379263762478) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 9076870067985174806694) (lf 1022435873407041568) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195163) (lf 7969840197942238478356) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1155205) (lf 3318163) (lf 855771894291628058) (lf 1155205)) (node (lf 3825541157) (lf 94564442800156) (lf 3825541157) (lf 3825541157)) (node (lf 8486466154191170060422) (lf 963872581281824826) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 17114718439) (lf 5903624713299868942348) (lf 17114718439) (lf 17114718439))) (node (node (lf 81604190059559036492267526) (lf 9060139036) (lf 7010609512704666730528) (lf 81604190059559036492267526)) (node (lf 34637904994343) (lf 1080990361923141660) (lf 34637904994343) (lf 34637904994343)) (node (lf 101553901283135817486237712) (lf 113258019946574) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523817079) (lf 5903624714399380570126) (lf 8523817079) (lf 8523817079))) (node (node (lf 963853893275631750) (lf 95666437718062) (lf 7231979452087373643814) (lf 963853893275631750)) (node (lf 33538930286613) (lf 810742496027377708) (lf 33538930286613) (lf 33538930286613)) (node (lf 17114521759) (lf 1022399588717477908) (lf 17114521759) (lf 17114521759)) (node (lf 17249067199) (lf 675621309711040532) (lf 17249067199) (lf 17249067199))) (node (node (lf 105014031999119) (lf 15435874309) (lf 1153035866970128452) (lf 105014031999119)) (node (lf 104466155454634) (lf 12080382004) (lf 104466155454634) (lf 104466155454634)) (node (lf 108807751488355205487591464) (lf 1022420480646676518) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3211559) (lf 855766396733440022) (lf 3211559) (lf 3211559)))) (node (node (node (lf 204817) (lf 3211625) (lf 882802288551657498) (lf 204817)) (node (lf 3154485291) (lf 98964368424988) (lf 3154485291) (lf 3154485291)) (node (lf 14564270279) (lf 131955220676686) (lf 14564270279) (lf 14564270279)) (node (lf 141303419363505) (lf 792710503452590092) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1187857) (lf 136347495137285) (lf 1153029267484344352) (lf 1187857)) (node (lf 131403519221903) (lf 8412499010814847860766) (lf 131403519221903) (lf 131403519221903)) (node (lf 2007237) (lf 1144040757645852768) (lf 2007237) (lf 2007237)) (node (lf 1144050661371723990) (lf 1153003977508569102) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 12416393367) (lf 98964972765236) (lf 7305766433879904206896) (lf 12416393367)) (node (lf 134702591025317) (lf 7896134299634698403884) (lf 134702591025317) (lf 134702591025317)) (node (lf 1859747) (lf 1022405086409916438) (lf 1859747) (lf 1859747)) (node (lf 3514795) (lf 936830091722440724) (lf 3514795) (lf 3514795))) (node (node (lf 88521290481808) (lf 125353251864652) (lf 88521290481808) (lf 88521290481808)) (node (lf 103916332548268) (lf 8855464075059188760628) (lf 103916332548268) (lf 103916332548268)) (node (lf 9150666052579047833768) (lf 1022420481854636088) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3522869) (lf 7969714098252183502870) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1253521) (lf 3424627) (lf 1044939574134423578) (lf 1253521)) (node (lf 33538393350181) (lf 15435874332) (lf 33538393350181) (lf 33538393350181)) (node (lf 12249124496039062568972) (lf 17046683744) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 9445818464106941382832) (lf 7969714092754625363980) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 11879456909) (lf 1035914784774340638) (lf 6789194542823244169252) (lf 11879456909)) (node (lf 62125695672361) (lf 113260301500446) (lf 62125695672361) (lf 62125695672361)) (node (lf 16577667287) (lf 1022405085738827788) (lf 16577667287) (lf 16577667287)) (node (lf 141303956283577) (lf 7305631307199385174030) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10404224882845061103626) (lf 8926265398) (lf 1153024871048380472) (lf 10404224882845061103626)) (node (lf 31339772813353) (lf 117659421818926) (lf 31339772813353) (lf 31339772813353)) (node (lf 9003074083391570215076) (lf 124807186710554) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244303) (lf 7674584206371291693076) (lf 3244303) (lf 3244303))) (node (node (lf 88253503491431971867082756) (lf 8926494816) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 140200551866543) (lf 16107044918) (lf 140200551866543) (lf 140200551866543)) (node (lf 1859755) (lf 140750105829436) (lf 1859755) (lf 1859755)) (node (lf 3309885) (lf 1153012774138593302) (lf 3309885) (lf 3309885)))))))
set_option maxRecDepth 524288 in
private def p40824 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfc021830d04ca0aba9a2c5fd0cf94d0e3e687f8a68307f46d5533f846a3732989d31300d54cf616982db077d4cee035931301554ce618683e4a66f18e43a351338bfa0aba87bc043008a43dc89b856522654cd631b859aa667010402284e70a1e151a998c5592661215e42b8889104d4cc635885cf0aed4cbe43b8850a65b2bdc1fc8bec8ed3220c3b4806aa5d71304975806aa5eb01ac97a81fea6571aac306855506d20d9c0fd83c10ad21c94994c84f11122252993c15f01154c9616a822aa6474bfc97e8712a64320cc3c8c88b0f214bf60b492fc90fb224c43e8692a63f4c7c5a383c716794c7e1e583d117694c76035876911061f541825305a60a1e5298dc375057e2dc24a1c2c109e2250a98cd315023e4c5e41a8787911a1e1a98ac4510a3d4c4e9808766906f20dc44193118f5e0772987c10d02691dc60b0813a82f705ec3b84bb3864e0cac5d947e391121f8a986c6af10ff222443f8692a617220c41b53098f561dee445877aa60f20dc982c8830f5d4c0e0e28408a5f74bec6185301911a1dc297fc16b25fb040c04552fb87da300a97cc9f713f2022a97bc06b04024bd63da87668fc347ac3f052f382d24bc608281e8a5df147c3b5c06b0ed620e2976c35b07c14bae3b4888310594ba619c83948f6f220c3db4a139426285404552e781f6022a972c16d01154b8e643861516a14b8618692df8c7a0bc296ec1cf0a994a3e323928ea5b71b6431f8746a5b31c7c1f6884890d3040c0f34831911220c22f9c627095217cc434848aa5af212c41552d582da095c969c10701154b4640187fca59f066c84152cd8fca4b2e43b8858a4d71c7c1f6926aa5931c7c19583eb07494b1e19186a08e6322743f9871d0e621a341d252c5a40e223a961c69f0c014b064498842a57f191c30052bd911e208e44f8822a4df155c93752bb8d8e18ac39752b98856161230bc6170146480295bc257073d1e76445879ca56b1ec4959c76b00d54ac63d787ed91061fb2957c2550bbd21a64348893104920ee41d87f1907e1fc2956c6250e5d4aae31e867c90d721ac2f952a98c364a5a3adc75b11214a9e2548654a54b09bc30047358e3a1cd2951c0832543021c0f0529f8c621cd2266c4cd10454a7631d924090931b2c399475f8ebe2122948c6250d961cba18ec61525221cba18cc31d01020c627fbc13107ea086c7fb529b8c360f9294cc6330e3a1b2c1fb8730a52f18ec30052958e3a1c8c3e592938e3a1b1c31587308b13155c2c452918f961ca2947c3ff0e8d4a3612782490af1219e2ad855f04551d8e3b188670be54a2e39592898be6223c44f8866a50f49cc45152858aba157c01952838d921cba40fc877103d4a06329927f9122224c4385107848e0904883527da3b621ba93dc62524f31c74398527783ea08c293ac0d304de0ff417847cf84de0bc23e5d26511391d762ab87f50ff21d6c3ae87cb10aa21ac1668589091217ca3b0c7610f9d49ce4448856a4e3098c1654399873217ca937c42b0b1149b607f831ea4d70cac1d252698bce17c432a82bd091d0eb6131832b07591cbe38e872ea4cf42a4801819920b9499644f888e8f9b21dc3e6526381ba036c013807f0279498611486430459497e02982290c86485292ec38d00d61fbc3b5c86d0ed5496e20a843ca4b3014c2c682d904550db6021824903da084a1b1c3630d320db292bc10303d102be01f829d015d49563c3817b911a1eb20bcc17b001a05e2929c0e903ad494608a86a0a49f0cb41db50e389fe1a82870d0e121c61124874524da49a429412390aea49b090c12290baa1df43ac877845721d143ae22c845521d54386225845521c1492e0208165011549262c98461246916562ad85950c01491e0f68210a48b1aec1b352438ab2157421150e58496092415650dda486437422790eaa1af435c872844721b9435e226845321ad490e22b845321b149061348600a47f05b42369238a11308ec1209088a47b08dc12290a0a46b014c91a523b848a0904845523980a60934045523784860e1a91ac22d006210fa919c5050d4148c622e8493099d48be33784d0a45b0154230808aa4570e6c2e28212a45343cc32790eca44f0a7419052258ab61b64350522385464862910c39d072a1ad41b5521f81fa077a90ec7090ce20e7404385dea43711ac384866f0bbd486601f80ae8f6b22343da521180a6484290ac2492429485e0b481e6a42b014c0f6822ca4270b549075211845a0074045520f80a6092c117481191162042906c763111e1caa905c71d0d960fe439b520988d6022a903c89f0fe5481638e832b0d960eb48f68730a40747c42a344cd913e2102263c4c701061332900c4a723ff11c423e51fda31a3a9423b9190a3f7129c2a651e78c2e479a8f1c5550d5e18448f151f9865a0daa8fbc5590aed47d63ca88830efd47ce232870ea3e3476c42051ef8d5a18541e88724a3d31c748f751df8e3a47a43b1888f23be1fd43ad88a123df1ccc39a86830bc61c928efc3a70d12477a8f6c8a123d7224c3fa51e98e3a1fcc44e83a70d1a1cca8f3c0a30511479619383a4a3c707f42b551e1894e151a8efc3a90bce1c928eec3830dd50e664498868872f0e64042839687570cac1d551db913e22720f2c75f114d078e0f1807f03c94766238842b0915176603f80850641175e2eb80890bb1) (q (ReplayFast.packedGroup 6 0x1ffa3ecc83f0fb11f1641f87c48f7720fc3dd4757911a1d5a3dec88d100d1e7e446879e8edf222c3de469391021a4a3b6c87b0d2501ae3b7806a8ecf1db403547658ece01aa3acc76500d5005e3ac80168eaf1d5c00b47fd8ffa200c4549278a53f1c7494f43a58e3e0e921d3c71f074d1c8e38d87228e531c6c39445698aaa15a22b5c5550ad54dae30d936a8ee301443b853358ab64cd2970c26525c149de0299276a4b3092c92c525f8492497a930c05324c102be07f80aea51b1564946525b80aa496a93ac64924e94e0e3189282a48f09249235249849e492290dc25b243508a602982288457014c115422d80a608b2118c053046110fe02a843e88870154221443d80aa10f221dc0550875110602a8440845f014c117421180860842059c03f016502c601f80b083f3157c0fc44178aba105a096c0410259036602780d881bb013c06e459f8ab6167a09ec051027904fe028813e828701440a1414180a2050206dc04f01b5035602780d481af013c06b40b5807e02d209dc051027515e62ac85788afb15642be459d8ab616722cdc55b0b3516662ad8598841f010c10742178086085a109c0430425085602182148847011421151ef8e3647ba2bdc5590af515fe2ac857ea083010c82053318c324cc29a3c61b268d219e0298866a4870114921538181aa0264300537f992a2e2c17c8b56a6fb10fc2ae86a0a6f7394c7a081871f654de6350811910554dde86491a30a8a4692415c5ff10554c660a9803d263120ae04d92848e6f18ac2c341e58e3a18c4247873703ca20aa9bac6970d361c3a9b9c04f00a60bba9b8c6b10b9e1c3a9b7c55f0bfe084c157536d88e2129c247536b862a43f28f9cf31058245122bbc6b123e615da9b4d06703063a729b1cf99030241b238cc6d70d66148c38947178e2e1a5438c536182d607a29a8c16102be1c4a9a5c70f0e2205b41ca53498d661a82960cc8f085631c2820c073004a084a77ecefd1fb20694820520d961a31f40e78a84a27f1acc294870ea1fb18ec262867c90a31ff440188508fe71c6c3f94feb8aae18bc3678feaa1f31aac1318fe587e23f92448d2c111213fae10d85869fcb18cc398c71b0e612166355860d0e4b1c6c392475d8ab64d82395c269055d01b64e8871b008a4cc43ae934700da26f44ab89130c1a1aac4ba872b132609841e58859113a27643f9926a913b1b4c99b485986564d1c48983cb04c2011499889bd0d56183438d83e726a11cae4ba8045266226f4355860d0e3609bc196936707821cac447889f113a0efc7f289d907fa23c4905862b1382156c36a885880db1d749a389d1008a4cc40218339137a244c1e881fd26961d7403689d91fcb1b4c947406d8eba09bc9a3833900da43e40368079067201ec3ae8045266226f49a3891303fa0e544ba826f00ee010c03e9117221a0dbc87e934924221a642e4871080db01e419c807b13a21d740229331137a4d1c48981fd072a25d430686ad00ee006c036804300fa0ff409d8fe5227e156c6d48d6124220dcc6d24fe591e2006c03c806d027625d42aa8077003e010c03d807d0daa1b5c4e09211087e26c431581311fca3fac9058583114a4cbc2b4513f8eba0ff447889d1008a4cc44de9347122625d41e8860d0d5a1c6c42c89c10c56482c906889c8f9321dc3e450f98d3a4d2242cc63d0b92166c16a935890ab444c7d0834122fd1d764e8871b008a4cc402080430eba1a5c2ad869f10b221544de893b132627044ab860d0d560dac1b4897507820df41f4832b04361b3c39583770fc6225242cc06d00f61d74433855b00ee00fc021893b138221544ab936707b625d418b8913043636ec68182811b4921563ae855b138224ec036807b10ce01e40208043067225d41ca821b1b7a351c1a08da48feb061c6bb475d93a20114998804100da0074021807b0eba4d8c39690f9137a24ec4c989570aaa18cc13183f1045225d420393610d960cac4e0821b227e43ec2b2858710aa216444988770fea1f94935837707820df41b150f9a6c61c6c0229331137a24ec4ab860d0d5618cc9b3897507821b2c1fb90f8a6cf010402186b523f14d8e9b189d90da64cdc9b2c53908094d8e020804313b2255c3698639266e1ad4196836b07621802898d0391ece061c739475d93a20114998806d003a01ec11493610eba4d8c3968079067201ec1ca806d003a08a40208043080e24ec4c9897513820fc410d9130a6c74d8c4de5131a2623e141a090faa6c725d449d89c104361834036807b003a08a4356804326c6244c0fe90fca6c70fdc36586330e3600fc021826905660f0487cc72b111e227c44e87368ebb01b403d801d04524d844e88045266243e44ec871b0da64cdc1f384050a8226f449d899312ea27044d5860d078e098c8f2862f0d9e086c3ae47278e361c9a8f2c26323c943e6036807b003a08a49b0833913a201149988043137a24ec4ec8975138218e410d924112260f440fe83e521f14d862e486d526694d7e1468600a6bb4d6410c82f705954d6e7bb8e83030e412a9acc5c924cb18dc33c47318e4a49943985357a6ae4652414c87710514d5e2b2918ca6ab4d4c73b818720794d4e0c0818d1cc54d461d287f3a41a1fca9a7c3370d414d3638f826307d20e92428c8a925251f761a3885110ee1f729a5c3df22254d261f283b6a68f) (ReplayFast.packedGroup 6 0x2d1c1e78a6ea92b0b6c07c8316a9271aac94a549187a628eaa47c6cb287d523639a91f10a99522e62984a718bd4fce1968cc7877a4fcc1dc4843998e210c3a8548987aa521e30a8728a90b1f2ca11545f84d20eeaa13c7cb0e51331ea428c9518f2065c0f188432882517c66385430782368c0cb8bff07f2513486a88a1081a0ec43ad8649284e1ca2663c52f0782368c0cb8bff07f2513486a88a1114e10341d783b10eb61d7c39487270a9a180c35186a50c021a8491982e90dae439c7838485198d517e0cb81e32882210ca2f852f18da065c5ff83f9026243547f1840d028609bc19a83bca8bf51040cb945ea90b210c64b5483845a0bbaa40c0fd016951fe0ae8140a8fb03dc06d547b823a51e63c38792a8ef03d405a54758c6649e2a39c1a51df532ae2538caa908714d4a3987391086510463c484398f232540cb84c718be2a040f18c530eaa184c25392dd1b3a210c9a4875b065a4ee45e2547398f251040cb853528bf131c62f81e328be314aa38c823103551be12092b2a8db0ffc137928f0d3a0efaa35c6a50e4d51a63ba878aa8cf01fc18f546584de0efaa30d2b328c1518e990851aa8c320e428d545f894e43b2a2ec6c90e65516e3098728987b0c941bc4c39987a129c61c54598a1e4f52a2bc6bf287d515635d86a0a8a751345ff54518c821b7421c8598a89f07f43578568a89b0fe4424544987f65122a25c3c710f551263198734a88f0994158544584ca0bc2a21c4250a194b8e394885925c551060e78a808fdb1f543f6838ea7231ae49c8543f8e461f2c399543d8d7247da2cec6b10b3950ee3098caea873025401954378c2a1c8a9dcc6ad277150d619286ad2855482e318920aa867056c09d5431865a0ef2a17c20d0af150b69438feaa59b4b341bb542b8aae1b3c43f5429865a0ee2a13c6030c01509613a83baa8470f4c3568726a59309841e592c8a84320fc375541f83320674811541d8286045c1dc476d8eda223aa0dc0f1256b4ad40eb54198ed21dfaa0bc0bd0c6a4db2a0ac6a5270d504e19583a6a82305840a0540f849a08baa06c081010a0782a05c08303cd50260b4839ca80f01fc268540582e20e9aa01c32d06cd50061528600a7ff057409d53f78c624a7c25393f726d94ff63c38764a7f7083430e857ea7f309a41db53f7834615329fac32d0d414fce137840ca7e322843ad8722a7df18349f6c6ab0e454fae04c80dca7d309a492753e7812e48629f2c2090559167636a859ca7c713b443f53e18a26152a420c84310821d6c8ed93df8e46178c39753dd83c643529eac5a10e1d4a362d084250b3116762e285990b3a17d4321928d27aa08a29edc7cb0e494f663218598a7af07c410753d583da15e29e9c41508754cee9c384a7267622629e8c725258a0e9a9e7c0bd1e494f3631f86d908be11b42cc53cb8c7e1b642cf8599049e17829e4c199204d4f1e13880c705e14f1609d850ca78743b487384851e0d4f061278228a77f05941ca53bda4a24eee1a8812ca7730f4c39253b78836200403553b588be118438753b39126128a2e8d0f121ce13c47f145778ba215da43ec87d11414ec63ad8884a75f094c1ce528b88e24a2a9d6c15f02754eae12d85daa7531a9c2d286e8a74f17649d2c25707294e8e3b387c504394e8617882f304da08b29cfc7d90ecd4e7611d8768a7370594096539984de0eda9cbd04309e2411a9cad25102594e4e87990f10dca42f29c8c20d06c94e3e81384f123654e3609b938b8f221d629c4c6b723ed4e1e30987229107129c441538581f6036a9c0c10503c14dbe0cd854ca6a713f4296533b8ebe151a945c71b04c60f34945532b9e0e068476f532584864972987c2590bb54bf63b387d9060d4afe309929489f7143c27d52b98a261b9a934c2590bbd498e07c80daa457105421f5227806e4cea90ec71b2655481613792be8be711c42f951e58c6a49a244fc2532455224e0279380911b15649b7431d8e360c722bbc5590aed222e36692b89113095c90e488787da4812441c62d23b11cde2ab87369103063c9a9487b8e3e479243bc049261d21d6029932490db095c97e486b82be0e52431c05124c50eb61f483ac90931c74424486181fe489a1d4c71f0751047601c811c8b0b155c2c2420180760802101c03b040507fe01d81fe883700f420d441d807a1072054c0370151029601b80a4814f00dc05340ab806e02aa09bc049026d04d602481348273012409c4133809204ca090c039024102fe02380be8187011c06140c1808e0302062c0470189087e025821e8443012c110421d80960872092c0390249107e01e841e840b00ec10242238096088a091c0390245047e01c811e87571c7c1d5442f809a10ba218c04d086110b6026842c8867013421947338e3a1cca2c3c5570b0d1e9644987a4903b224c40e484d912621323b6c89f0ed9214e44f88528f4f227c3d3480b90da202a3e1c86d0f851ee643687b88eeb21b43ba484b90da218a3ebc86d0fad1e064368780902f21b440b481591062182404c88310111f0644187c08f2b220c3ca478991061e22401c88310291f9e40187e68fbf200c3ef4821909620823d4c84b0f51219643b886a909f21dc43a483f9112221a3edc8890fb5203e444884e90032004407483d900220f2417c801105d20664008818900f20fc43247ff907e))) (q (ReplayFast.packedGroup 6 0x258c764523586da56ac508c61d23ed142e0258f13009a3cd469d95b7045a00b40fa8a110a1648d409f4a11809a3cd40258f132b6e08b401690cb1e76485478580590d661adca978f2509ca3cf423085dc89cb1adc3598a110dca3ccc4b584e506823b22865c161219556de0258f13242a3c2c0268f3501120214adb8f3b0a0610fc017813eab6f012c789824d1e4a093c79e808500b2143c372871712d60d047648435822604b202cc04d1e6a141c0258f13009a3cd402c843502be058491a8f251e76164c3728f3c80b30ce40048059086a04aca698ec9106a1e1c0904435886a1aec0258f13009a3cd469d95b6a9a7016402e815d02c23c1c79d94d30a3d22be0268f3500b2017427485030a363cea21ac435009a3cd422f845b297110d604386bb009a3cd469d8113086a3c941a888ae886b013479a845f0112021c04186bb0869284637285651421202e405883892c70d042b28962ab6f04fc01795430b2e10fa21ac04b1e26013479a8d3b086a08b401681f5115f142c09f44359e76012c789804d1e6a014469d85930b2e56bc79e95430dca04fc45784350115142e28586a0ab6b1b944e65235810e021491a55b3849a08b2ad8c11302b604faad7c5930b2e1c3aa69c04d1e6a151479c845d09265384283802f29a604faad6c15b02be3b241a08f24ab5707b410755a981fe4862891c2c92245569e109836d04aa166aad2c33304e60edaad1c163025956862cf93c10b31567e09d8533027d2e3e25984ab171d567637986ff0d41566e33686610c0156660819360a843508445155978d9649e2acac253042d564e31b85c90ced56462ad86dd28a9563e3c087a28d034f6c397467f8d0217d433f488b8aae222aac6c7232b174ec437345ad848216b2ac4c15f0281214e429888eab0f225c4278650ab0b01fc09d53118ed24c42ac1c471091556062d08650aaff16cc373557d867a15a2abdd1db257555e61288316aaef49e42f683a4aaeb170c31b8676aae74e6c389557188564e0c4528829091555be20c8478aadb14d4263556b84c20e92a98c5a105ee194a9f6c60727da54c4ab383cd16ed55a634e8364aacf181c39455318c0e54c4ab2c3c10e5106b63d481acaa63181c394872328460f54351868316d22ce4303862504d2493c1f39279114a213ca9885a10ca60bdc5c19563841a18741565531aa6208345c15531aa622e0aa5dd4bb114522162d985690dd221364268884aac305ac9c0555f89c20d8aaaec2b5056208241358032aab70f343945559879a292aaabc6070e45555635683c70e49554e93e872eaaa3181c3568722a85f1874a17554f8baa01b4045554d899e172422047018e021bd4350554b85920872aa4c0e30336075aaa3c34103fd1c160af87050df2551609f9543822e1a82aa0c09501ea02c2a9fc8190f0554f613682270c860bb2a96d52d0eb154ee0868120aa730ccc13983bcaa6f04741c395358fe21e32a99c583043d54c630e8578aa5f057c126839aaa5b1e443b78133043a065c15b80d4aa5700dc0768758aa5303a401b8049021a1d94a93c7872a49196633286590c0154960c6811eaa47043c0c0811eaa4301a40328061106f20dc28c551f88ce53baa8ec6190bb9546e35c857e8fb320643cd47b38ece1f6418145ad809600ec0f585ad043e1dbc3d987590b6a0802a8cc41b10021de2a8bc5df2a2b021429646b588d611a40448087073a0e5435a870eaa27041c268551180fe14b2a33c08528cd543e09980130439538e04994e3296554360b481e8aa171934a7f550988c21102a83c16b25ee541604181e8aa0720043c752f782d614b22d6c03b0b5a168c97b55018112020426754ff82060c7c04281e8a9fb03f49b052818c0e4a02a7dc44d0ed153e608384cf29ef022418f54f5847e00ec024814b256553ce29686b30daa1a8226cc4d90d4153c624b80d8a9df15b421154ed8f121dfaa75c10d023d53a60f88212a9cf092411454dd823a534600680a4a197140c09f4efb9df6534486554db8e1a0e6a77dcefb09a6434277dc4550896433c86694dd01f63bec24994daa9bf07bc10854dd88a2432c22590cd08aa433c22c94df21a5536e22c90d308a2432c22590cd082a111421185732122158422a90cf00d210f4a6e85810b260404083909b1cf242a40f582c129b553960878187023d538ea6b80a8a9b70a0410f94db0401538624985070875537e2228493082a108ca6ec43d0b86132aa6dc76f0f6553663dd878ca9af4c043be54d5811e030aa68c44f219e111c8668493098e111c8668445089e433c24994d129a701fc26454d1888a114c228844721a6434486684fd0882172429654cf822205dc09a87950f41533627e843aa997025407a80d68d1f1a2c34794c9a4f247b68f683a4a98f040405854c584a2084a940d2810e45530e1298210a98306f4a5fc103242d52f60cf8149296604443bf8795026952ee41f86e8a9731aec273468d8d1a0e92607c32b181d52de07280e3215552d60b2835b073d52ce04980c0a96303c40738ef69efb00e401e803b1ef952be22a8e22a95b05941b554ab9c36372c2c18e28a9531d9c40385c0a9470204a5154a782be0e72a52c1190065528e03f839ca943021c1ce522b88b648aaa4fc1eb03fd527614c8210a93735641a28db6a9330f245285497a92e0f0c1e28a3aa92f) (q (ReplayFast.packedGroup 6 0x6c011808aaddf07c419b56ed80320084045435f86be0d3c35054dda6025372a9ad53502495bae024819925695ba6aa18770adcf11a4b72c10509915336234849329995b8e09686b324a15b8636b86d5087d5b7e0268413276d48be235922e8bb317641329466adbb0d3c10956db84b61772b6cc35b2735548e0a79522adaf025c3004009807207743d687af0f0e1da4004811e9077147c41d838eadab15cc21156d3859202faad5c2492b555b4624280c0ad9f069416080bead9b0694a595673807259cab65c03902a61154b3956c98826160c21756c7811e11dc05455df8c36577ab62c03f01fa022ab61c7bd10255b0616982df0c015afe2788134ad7b043c1a0811cad7701fc04384c8ad73021404385930bbd594e11c9652a60f076498385188ae315c41b656b78ece5ad63f88386ad6700ec0a6804908b251bab58c153023e4c5c28c56af8882110c041802b01b15ab624f843aa81705aca0592f6840708d40f58202ad57148cb54c6b309cd5a9ea3c811ead4b026416980d8ad47076492a811ead43116c24f93d2a413041c904569f85ae08ac01480d8ad3b00f422892b29c7b024c05f4881910238f40c28e46acdf59bc0c8818519f95a6e2ff85590abe5a14058808101fe084c156569989e235cab4bcd110a8a344ab4acc750b4631da704ce090a8a381ab49d691030a595aa5ec0e329795a466c385451b095a3e6fc81851b115a36b448a50ad0b17fcb42532da65a30cc60283eb161d4cb699683ed07e62bb2b45cc2707da2fe2b44cd4d1b52377c1a28d4aad0f038c69956858566531415856838c9e3672b40c6970832139a055c47701da02aab3fc33f02a20472b3ec1472cf70434099565386de0e1a5f0c5590ab632146418bdf8b5632025eec5590ab62f745f085ab17bd593eb278e15089e388a99fd653267e36dab3cc345293d59de33885d6aceb055c0a78d56ace74acc3c5811eace303d404a80d4acdf35fc0c18d08acdb010c01f82b2acd74acc37287ef071d59a66ef81851af9599e074966581220292a62c5590abe5312a82c0872a09598e07980e51a655986081965f82c607a25f5c1bb05e92f9e5f58be69a9b597c6a6833d1a89597e19f83411b5559760b1965b81fa07a2b2ccd931b2a0cfc6a156579bea15146fb56558ab61564a50c25b29421772a56c397295a0e72b29c24104763692b28c03d007636bab27c45708a6384297ac1eb25e95936b26818f030a3502b26cd4d030235fab24d6490ec9592e07480f11a2153763c394dcac931e1c09256478d2e139ab22d5c72b8211a42735643807200f46a85633ac6634240c68d4cac67063cb195641804201bc058563fa56658f63c58120ac770d74b05563984ae0e72b1bce230a8a38a2b1ac09501b14396872822cac67064467c4dbb9b76376c11b8dcc9b77091411d8dbaabbb117caee56319aae15146aa562f9b3206046c0562d9b3a06046c2562b8ce64eaa69fcd5309e234fa0bdc0e9012205ea98cc181021e4c62b14d5cd1c59589e040807f073d58960438089073d588e0ae9621836a077ab0fc5a31925587609a93210a3132362d18c8cac3716ac2d98ab697d7168c5f556198b4a2f92af4c8390a3d5736af495ccac2b060cb0a443582b610d2b0bc77b017d58560748091033205ee052817b03b1584e3d58791026558461c18a64ac1f11243b2560d8ab2156c12d85dd010e0e7ab05c5590abe56eab04c5590ab62abc2d28aac99b7582466985b319b558262d285ab19a9581e6f38de308ee341ab02c38317f1580e01380b0ac03125c21e55ff8aca3662af4c55b2bd216ac53f55fd829204d2afdc0d92bf3101c0e355f782da0e7aafac04d009235b2af9c0ef25f957c60588027025957be34d855b0aba1434af6c493087957ae7168e2b0dca37b2af4c5590ab62afc2d28ab8a883510458455e78ab6157c11655e58e7e1d4aaf1c5590abe095410955e18936532aaefc3150cf957762ad855d09fa10fa45dd301014922de45b88bb011522d645988b50115576e7158e270a8a368aaecc4630845575e21184e6abab0c4c12d8678aba70dcc6af55d19b6e35641a08deaab9f01dc03c81e8ab9b15642ad8ac795762b1c2d18ac0ab9701ac400841eab9315642ad8a5b14b2168c52b55c788c65702ae2c5590ab601d403985da90a30fc4428887aab8736a42b28de2ab83040426855bfa73e0c02adec10109914ed634d8697276956ee1298212ab5b1abc2b28346aa5f364c6c683411a85534e1868406a85f0c3433c496b84b60e52457c5590ab6021c04285da909702040f4470588d619cc08384ce8a17189435f927889cb1ae4a1740598092016476f44d98ed6146202ec7670fe248da02dc5f50bf20bc202ccd3b009a012c79a8f130a16164c2cb84d900b21c3c38885030e09016669d804b1e26013479a850b0b2e1364aa1805921963cea02cc4e50ac201640258f132a5e3c9469d804d1e6a142c2cb84d92a86164c79e858100ba016c37285bd109620e445794d3027d139602c804b1e2654bc7928d3b009a3cd4285859709b2550c2c98f3d06da3c2c2728f3b0dca25acad695b9868256de0968ec892c707d419b44e580963c4c69d804d1e6a142c2cb84d92a86432a26cc04d1e6a012c789850b0b263cf42cb80591a761a6435986b72a5e0db47928f0b09ca3cec26c84dd1e66) (ReplayFast.packedGroup 6 0x22163028884afe703fc05a57d787fa5f5abf8c5a103f615e2bf7c24d04554ece2fe85ff27655fb60b0813cafd709641904ce98b5633a2bf4c2b12a820baabf3c2b12a825112bf2c10706415f8e01580d6afc30e741b457df84de0ff41df57dd8ec621babedc61b0cf955a634a9568a7cb099c9f257d98b42194abebc26f249d5f56089813cafa756240a0815b06cd5f4630686ab0ad15f3ea568364af9b08240fc57cb8c3609a415647c78c1e15540fe825f079e1d8c3e391e6af9316947f557b7911e17b4bdb535da6ba1d72be3c2650c361802be1c7250f96513294ec61b25393a1e05183cf1d0d4f6e9ed9278a59b1b3c10d92cd2f855f16aaa92c528955f0e2d18feaaad70c9c1e2940487870c9c1e1956aaf830e0c36286e88013053c004483b82b220eaaa7c5d32a9d53ce2ad94f2a7e3181c9f856b5847e5ad2b51c14f2d454c5e0a99316adbf111cb6f574b82965d2aa9bc1512a6d4df602a937c8be718242f9489f8086227a3fec6cb0ff9202e225880aaeff1164bbf51f5834a47d2b9dc0e72e755d6e35f975aad9f024cb67569b837a078a0bdc18302f555c62fb969aa9c70384a715529829254a2aa4c1552a9150ce0899432aa2f18c4ab8468f88da545a2f4c5e90d1d22362fb888caf770cacbdd57b98c7e5ee2acbc6252b2d5e960a697a4a9a31164a68501782a2405ab5ec1512d795d060739740ada3039cb6856c988a65b22b5fc14d2d7d5b1e07396c6acf308d4b3c561582925852b4fc0f92d3d575630d95d4aa4b053ca9257bf829a54eaa99c23b2a65551e11f9546a9330f0ca4c549187a252429d4c6c127515ec607f97b0ae3f0954b8f57a389365e8abc8c2552f2153be23594ee892b118424a54b9825252e2b6ec2532db9536e12d94daae37093cb8d549f846a527ab42c5f72d09599e0c19666911718b444555758c3255d2a6ac0e129a95276128949ca96f039ca5b54b181e652c239bc6c70e6d21de0a3887690eb092c43a43ad8e3e0eb2430c25710c1585e07283052c2e1f42b52c0f92d4901660238058ac6b03d4b1a53fb8d724fea9e9c45b27a5497e0f6925ea4b7116c92d52478086491abdec64901a60bd23fec3ed0ffa49aabddc26107da0e92bdcc6d92b414fc69f89596aefb0cc4bbe5447861a511abdbd20707495ed62f185e729914b9612b92e4af67108c0159218af63094414c8320af5f0944107480b829a104c278841d1016146abd6c45501e61d62bd5c10101695ea635b857caf4f11742498440ae3f119cb8f57a589e2044409b57a383824e12bd0c089010e08a4016813eaf3f01240a68768a87b083ca1e8210af3b08ec2b2979b83d60802bccc6b10af15e5e31d831eaf2b03e4b52860085cf09c41738600af27192425157918ae6084abbfc2472ef305643b4554d8c3619eaa68c1590dca147a005c03d10121da4005841aa99b047c13c94d0a03b124c264501786820492033cfbd088a533480a844f2032114c80e8447202e114480d80671e8e059cbbc849309fa55342965779a99a4054228901b088e405c229901d09fa5dfc17955278c9a132a033d779021e533480a844f2032019c0318105020203ec7ea8e5726aa3b4c0cd95272f071eb40eb5779a99a4054223901708a640742279019088a124cbc184cea99b533480b844b2ef14f2e9e585d6af1f066c71e578d8bea17f415657838cde407abbdc10526c15336bbd84152f065332bc5c0fb01b15e260809218af0f0404bc2d6d701615e0ebbd84932f05482612c9208af07105422284232ef6496c2e184c6af031adcba844958b16125421e577f8e0e407abbec32f00655dee80c84552ef3134c80d54cda03a1164a66901aaeef15d42115775882a5332bb9c0310421539e0f694e6aee3126cbb7c0fb09915db632384030e8d5daeb60976981f2224abb3c47108f15d9622e843caa23058c0ef51f5ad9a04448fa42f381065442175c2f30bfa0baabb1c8a90e695d863568680aebf0f2c538456b912e4cbc2b5575d8c0e5552badc6a50d01221e1318886aeb3476c9c1575782ee1e743c2567b821a59eaa75c14729d55d56283813caea74acc41c851caea318642bc4bd38dca0d045e9574f84f20852ba6c5010a595d2e1c596a702655d26047974890970214425574981c2029aba3c2930c015d160f5821cae87117c045574181265b42b9fc183006e03c4b75c1492dd55cf624184e908755cee0d496d0a9c31174a705739836e0782af0c1c12bc15cde24f81bb29954c5e08f93170a355cd68ac8371229d5cce0b48394ae63065c0f147b1a5661ec40ec572f8c9a131ab96c46909915cae24d80fb01ad546637e86f12a850ad623b95192e150aae15585f905695ca60269672ae4f060482d56d588ce5b52b92c7d908615c8e19c8120a3eb47d4099572182d65b12b8fc5730bb95c762c0822ca9b705b4a6d571b8b2608b2b8cc16d07395c5e0c39708ae2b118421f571388da14b2b88c20f1422084ab09d61303ad15c635d8570ae1f49540eb570d81fa4862b85c0ed08ee029ab84c091014d5c1e12d808aae0b03dc0f34b278aca2c9ab81c38d2d4f1fc43cc567b828e5a9cb3d5701849a0e52b7fc08f01c20302b7ec5cf2df7186433c56f9aa8604f244ec74911395bde22f843aadeb1eb40ee56f38226432a482d1f52d99240e4828903011553ee02694faade3)))) (q (q (ReplayFast.packedGroup 6 0x1d3c1d086c50dd2168433b867905ee0c340838b5907c61854130917f07560a1ca868183219161261cb9848b10b18f4132830d310963be9899666b16318f4132830d31620ac2c42d88505dd62de0869672b11b532c157587d86266232b9dc55930f95b76049973aad9f0394b675549830a5522a27c6c9316d1ae62ac86b8996b181c65a46118c22513a0f8c1f12db954b6025952cb1db02042f047dd8c22513c0fe87dc909b18442d2944f109a4ea2c75c14f2ce533ae2d28ceab1d30fa456e58e787062f2a2ccc6d90b314b2630a92c8b1cb07cc11858e3817a3ceac70c3c714a1637e3268754b02f03bcc0b58dd80f6010c0208079073a0d8ac6dc4a72ecd63660e790d4a80b0cac1f59404b1af189c2558650b1934fbc42997c8b17b0e0c5b4534d86564d32c5dcc890b66325ac55c26307494a9e30492a6b013189c2559808af831f8c2f7420184024b62abfc30d2a99557e17784068ddb1684252954c84030804c5e83cd07da1b1437653dda7de29f2376c6a5319229d21bcc267045108061bc8c71040222848f58a85311e2d5c451883f31761b149ee86a7190e1394aaf85a106fa1bb42898c7ca7bb0de463888a123d62a14c478b570402229c3af88a3107e62ec1f6872d0d8a1b841d08c7d0e9e144c37586e706fa1684aaf8c872afe169464a8c8f0c3618dc33c8677061a12942038b8b0a9e465c0c2888686f31b84396874f07da0e841bc853327b90de62998408840322848f598ab114620fc3f183ed0d8a0cac5e48a8507061aa4be0837906ee08ec10058d5882a108ac69c6b714216346186867ab19f139466b4beb837a2faaa17c61b0c7a50bac66c4ab0ca960b63128650ac3b06442a65583894e560aab5c14d2c3954c6328982d08f517a627295312ac50806451883f0dd622848f587db078a55aca6483470bd20d2410084ed0f3221dac65c7b510bd6326309943eb1871aa4be0555f841a557c9fd51dd8a264772abfc6a72afd328e25584b319452f362598bcc8c1f03bc95a45698d4e183c2b458bb8dc21cb43a783c1317a0fb41d098bb08124f7690693dcb17714dc1e083ed06561b14c6198bd2f6a63243189279114a2284453881f23d61d7ca098a8518aa129cc5d58c9878262f463158c78c925112100c1eb040163162898546b17762ec90058c3878262f463e58c188b21da2c5fc2650c7a0c3417658bd8d8a1a9493558bb83061532100c7c50f76087c9d48200b1735eec96888a925b162de3189278a4d70cac1f697b50e4a49acc5258b59d3e42cc0c19068b167099417758b1aa820bbac57c28b05361802c56c18b1d0562ae1f6988f0786297a443c633110d30f61c18c3cb15309a418b58a78e7e1d3ac52d7b527b549ae44785ed240e49aac51c17127a1628608b8142b13f186c33c589d88d656f23f9c7f307494b261e587f3259161de31b9876b1371f6c1a35899969247bc5db589784ae492a3b6c5550eda4fbac4ac335077132f631286311979624e028804f038d62463fb872eb11f0f24bdd47fd84c21ff2c46c2532f1a5752946c4710ca24a34245588baa86050ac44d387310f1f2c9c15885aa820abac41d215055961de30c9876b10311ac26453f18c4a4fc2c3fc6bf25594a0e3129282b0fb156c2eb8e2c9f5f06047d754c987e218cc13194c8b0f70be4329587983364ad2c3bc5c30cf11d8e31a84710ec561d62fe82b0b0e718648fb58718c360abac37d1db240e55da39bc5a50e6d3f961e582610c2a3f92c36c615287d334e2d98cd280bb090c02e586b87de02f47975869864e1db4aaa58678c0a2192b4fc24b2d3d619607b80d6b0c732c465f84a919c12f465e88bceb0c307c4350585fa34a469c372917e97a32f5c2548bd0b0bb1b6c350585b83f60d1ac2cc3530d41615e0c08f9eafab056cbea585581fa5432bf3c2650c360c34bf35853843616222f4c71d0bd1613e8789033033242123fbc633309d1a4e55993ef155917be3fb85ee8bd317a4349887f25a217be45195768bd317bc2f458518c4a5d6ac27c63117254a9631e92a4b09b023c07080a8af8f18f4be3584b864e2ebac24c3e122fd53de04194f690f721ec5d25831b0620efac23c6131959611639f81c6a8f704340a3947ab087528c0f44e5d83263972c20d4a32a1960fe0b581e6a7330ffc9cc45998c7e1662c1ec84f108d60ee02280430afd60e60378032b06f39dc8618477218111e640f84788fbf1f7c44d58358c7a1032c19d6d7016560c613483e4ab03560438a582f877e0eec19683e4b05b168420c91f6b0571fc43bb582984de0ff41dd5827865a5f7ac12c6d50b31608e34c869d0e2960861ac83e0a517184c31a928ab03f014c02a859eb03b08743e1c7c30f2d606e3cf81748d731ae49fa581983da08aa2c3c6230b561b042c35817896e03a432a85eb8bd611f2c0ac10f023951eea3d8132b027189c329581180fe580a9a7c02f00624d3ac07c4a92ecd603631b954cb00f189cc03580b8c921802c04c6050b661942c03c4a90ca15f3619797cc8b3718fc36c859aaf9b099cbe6580584da089c0fc5803808600fc1554cb58c12181465a5801810a01fc18b447f88e211fabffcf6d030e39e2bfecf8b20ba061c74b57fb84ae0c5abfcc18920755fde134832d07b60ef29f4c3db27d1402e0cc900aa54f189c95357f584de0eeaa32c3ff28c9) (q (ReplayFast.packedGroup 6 0x66cc64e59c39b1a364c19e8d948feb1fd46a159c18496219acdfc4492ce566f603d8077062d66ee0418081324166e611f82431b4d66de34d86970e2a19bc38959b5808617fc2fb82b104160404045454998fe2a1c2a48b0eb36717fc2fb82ad17964d045ac59b19b4e15946eb59af8ab61574281843eb35b36942b28dc2b35705740ef534187a24d02cd4c50f09cd669e0e78a86abff57fc6c659a5acae3652cd1c5ff0bee0abc186831310cd2fa62ac855b17c6168c5f459a1b1fa21c2ccfc1fd16b166766dc8ddd0502345accdcdb91bda0d046ad5999849e219accbc69b0d3e1a5c0da9378b32b15642ad9993810602042ed59318ab61574c9859918c461aac9404ce98ab633a2678c5590ab632242d18c9099db2e3417c8b5899d333a42d985a319e133a62ac855b19d233b2cc7c64f1bb9663634d86970ea21c42cc5c5590abe0a5ccc4c25104215a0e6d096831b2163be6cc8d0d1b0203a40a798eeb30f1c4c236930eb30b120c06d59839b6238742b28e0eb30311b42ed597f88d2133acbec46b324165ee2fc85fd0cf165e6074814f031a075acbbc1032ff54b9e23492e6b2eb425c7418281216165ce8b7911f05023ad2c18d831077165c647283cf12d965be1e883d5116d65b630e85c52f3165ae291870eb2d30d6c1ca59679106215c44559658ba6175404548538d4a214acb1c4712a2d658675a9083030e3eb2c7dc63131f5657e31f86d9303d65762e498248fbf0f4cca2434b87a6508c3ef834ab2b75b044495959816202d430d96d6ae870154ba142cb8c5e0b2acabc3cb04c20fc4caac6330e61654e1cb9184a3bf0fcc0b891deaaf755ec44751df879a477aca8d42501a9653e22e843eb29b1a2439247f38d9a1fcac33c55530cd4a262aa860d25122162ca5c88f0e510ea613183a8b293040491759218ab615642ee52b1a56207728f6d921111d1cc639899490d1247b2ca4d2790d061cc2bddc3cb2f75651e1f69596b28b181c3925577914e1fec19593438d9655da165c3e9269a086c9a182cab2871aeca738229049a0d92ca0c25504210cce1998273077d64fe7508183216964f60518e78b14b1aec1b5836704a65022a49d01f033e3caa937cf1f033e40223f9c62d24dd1a4630993b88bdb1834a4945e38d221a1c2f685e30fe55edebda98a52f6e1c92c9dc6bb008601041b457e18d7601ec021804100f25f82c9cc5b30b4a322ac9bcf252022067c85e593580964bd2c99d2c510b1628e1e698a2a5731b0c95c593188c210f22a4c1cf0a91511e30d9446b25f0a3cad4592d879a2a1ac95c6770cf2041c2645929a2d215948815925b24a4b721d5c3ab1809649e2d084250b31649644893eea7c3073c9f0592387e2648a39bc897112a4b2c41f873706de4ea2be8d7d1070d648e1fb8becb243476c94c57d18b7208fcbe8591f8a6e2df2511c3fb07ee288ac8ec6c9154d646e3e5873487530fbc1d4526b879649aa346c7350e6617b434659198bba19faa24c8a52891645e30d978d0cf94d5e9ab910eb22b168c59959138d963002c88c6250e69643e2d1888aab1b1b2c93546678cce1802429c6c10c0e16acac645878c0e161c4298722a9771afca5d987eb21b49f493c590b8d661c4ac84c6b10c721b4c2bb5907898e43b29b8c45f087d4b5636b87148aef18642e796fd26e215dc33b92d50e2164160818320b2071214818570788d65c1ac80c4ab0c0e151cc7fc8910e4563f63ad93eeb1f71afc39747dd864a1f72c7cc74f0cfd63de12581f3059e08a297ac23525e9543e3ca87c12a1d63d604780beb1cf0a5cad5579781f25da4bcb80dab177050409d86d72a85626e2328045009e03e4972585b82a6043cb1f539181fe0c821d5c3ab19394b8605982750779479e01385f180fe04b22f5c21b192115e632f96d687570eac5434569a3de0f440fe8481b13622521d5d2e1192e181c3528c57270e225c40f87c9109e31fc25983ab16b20f54051847d090215a42f884190b4262ec8f381fb2f510eae1d58c568ad317ac32843ab8d4a4e1c44a883f0fb6225c997828718661b141d598c30dd22f2c1be832d0d760f6c1b2939103f615a464443aba5c21a942d098bb0756187435b98e7179615e419283d330b56126be8932927dd4b8697082871866315c63f9415112e226440f875f2fee2d6430b8c65309214dc5875849839e14bc9f08c72a5c31a941438c330d8a1b841cb98e717960c941e992e107ca31fc3a78ded0e4e225c44a881f0fb620fc1a386e903f6168462b8613253a3194c6d84192b5a5ea464452e197960f4cc7386e1072e1b843a7917e850f080463f8201150e32741e686a50e4e225c447881f240e5014587984925c20a1c30d8c5716b2185cc78c53718c96126370874f0402327454383cd0742639cc2452e18402327464b8607150e0f343528727111e481ca028b0f112e213c370874f074214dc62b84c718ca12cc8d198d707c60eae2d084e531750a1e1008a87193a0f343528727111e481c9a68b8d280a2c3c44c875f112e207c370874f065618f414398e731e20eac1d3826107ce2d64970830d01a6032cc79c679310219f2c78c6bb0a6e315c63286130c2e129c90098db16b202740c1841904ca0c342a882b1055e143c1b084e6850f08045438c9d079a1a94393888f240e4d345c6863d112a20fc44b87c90dc2) (ReplayFast.packedGroup 6 0xe046f7496f9796667c64443818ad61a7c34b896f1ace0e041b38be9838650ca5f1c7ab03ad0e061c08bca92df0e042b58ddf0d3e15642ad855f0d2e01241b9814b1b7e08b411882e324264854119824f1a52374c1b28df901ca25bc5f18be91a9b169c98e43818ad6377c2ad855f06720dfc1c08d4d1b7e08b411882e324264854042824f1a52374cb448df92856359c6bf8093034a33c4b0b542b822650aa6a6c56b1bbe0e0419c85590abe0dcc6b394c1285602140ad82131a99530619c856b1bbe15642ad855f0aba044c6a695e3042637e4044858333ee37caa15c13b032e06d40df8d7f1b2a34a40718e3d0ef61eac0eb812d2c9935e65e58c9d07a62a1a6b6c6230ca533ce6b18d730b0635b22f5cd791aba0dcc6be4589aba6363a244c55b0abe0adc1188489080e17ac6e04489856e156c2f5855b19221b3c31783ab0ab232242af82b7046253041e08cf30ad61a6c34b84892fee591c64e8bcb112e2254355832525961f8c1bd942b1fd6162427a85a118e6148c38a44898ab63244367862f0ab2322415b855f046237042068cf316b2097c64e88592512225c3e692cb059a162424498f0ac8f156464497f7193a2a1c5e5860d277153062ff869f077933a66748e2ca95f021c044839499db33b464b4cef82d20e54040950c99d7680c70c4c9bb3f6366a2b5cc9b09a6326ca60856b26ea6744cf2839c99d333a42ac855b192633ac677456b993615642ae856b2957116c2115243a486116422b8e20a48752bc714456b8ad61daa501c44d089638a23b5c55b192115aecff94c12956591c225804d0e9e1b843a899ff298215ac99f8c9b0bf617dcd02867b3406490c043925733f6055c2a280f10a3e280c3b55a058ab21574aec5a039c46160c6e45a0182d2495acfdcd8f0b063682b23c56b1b6200eca608e1d08b21d3c37099ff267e326ccff8dc50096490c04184631c3254346cd81570a8a03c49774e1f9c3e38b22b5c1fb19361064cfd8c9d0c1a1aac2b593ee9937326cb2383592c15591e2ac9647191167e622984591c25678e6d782031b85591e64d99e32c8e65a60b29968b3d705b4385839cb3c7678ccff99ad0ab667ac98f8583192167ae2fd85f7298267ac12b867b0cf2022464d855b0aba67e4b23843f06b610d4af759ff8ab6157cad95647ac8e1a5ccfc84e6b3fb156c2ae99f7887e14bc21e56479936678ccf594c10d3617ec2ac85f70ab6157c33b86790d6a095c083998b045a591c0b68a13335a32442c1931f13b25d0ac65c43d1c1d4c7e70785651b61326ecf185ff0d3e15642fb99f702ca58ecc65839504ae0ab41de8c9b1be24c7c6d558cbb3ee58eccf583ab0dc2678c32694c10ab6157c19c8391045a4cfcce98df11b5636fc22985650406632c2e059f7b3ee591acfdc559191167decf594c10bf617dccfb99fb08d219dacfdc16d33c667aca6085fb0bee156c2af855d33ee19dc33c8257020e58e411696f12dda01b40199743143a387e6e785831c3d67de0b6869f0d2e1c2c1cb839d04a667dacf1d4c11c5a678ccfcc70b0e9d67de26b836ab3c7678ca6085ff0bee094c12b8db71bb667dc6fc82ad04fe2d62cfbd9f70d2e139c1ad83e4b3ef17ec2fb94c133d6095c33d82530bfe1a5c15784e72db267d601394c6b36b17dc2ff966d0bf6022c18a954d336a0ab2cf1d4c10bfe1a7cb23816532d2678c6fc4951931e287410d8950b3e71a6c34b934b072d67aecf5960b06b217fc34f875133c637f2cf8c2572fc967ae3a899eab3df38b470b85651b7167b6aff8da0b3d753042ac8e2d1c2e36e498fc5651911326e98f8c9c87570eac64d45eb8bd62e32cf1c3bd325b30ccc968c9cb3a7674c64e59778bfe1a7c1de84068bd717ac60256558bf617fc2fb831105de03ec33e54c1a98231fab15c5590ab658aaa60d9772caa1c24386855b0abe096c11685fb0bfe1564a6082ed05ea03e4cf192172bb658ae235962ab3c717ec2ff82ed2f7a1c145f595daa98365dc2ad855f04b608b42fd85ff33c6530433982ef038a65dc2ff85fb0ab6157c12d822d33c6530433982ef01f659542e9870d33d257bc24d8542b3d3057cb7893acb39f06e490b54c1b3c65954384870d2bb65304ce759e3b2ee5954384870d0ab6157c12d822d0d3617ec2ff85592756665435a95db17d6485acbbcc7f2caa1c24386855b0abe096c116855933ca0e54cbb8b8d33c6576c6e7846b057e4eac3398ddcb3cf30cc1f48c04b2ef59543848e0d2caa1c24386825b080e31fccf2839533ce5434bfb99773329679e2ff825b2caa1c34cf2869f0d2e679c27399690779679eb2a87090ab21c34aed846b0aba108acf2c5590aba1a5c04381652bad678eb2a87090bf615642fb855b33c64eaccf292f30cf967962ac855b275659541c987090bee040c4ee954eb3c7020ca8653238e12096c34d85590ab61a5c9d59323339d678623699da8feb1fd4cefc18d03063502ceec25b32f9676e12c9920b3b315642af9988b3af364413f8d94b3ab070406d59d38bfe1a7c1de992d186567462ac855d0112108ace7c5fb0bee19ec384867cb39b34246f884771be94ea69d893a8b2ef17ec2fb9977020a19f2ce5ccff1b220a046c658398abe157403b9838b3930b046c759c79aba34740cf8d76b38b093c115480f901e22548f759b38d3e156434b83651912))) (q (ReplayFast.packedGroup 6 0x4c3c3898673335e38442248e0e8edf1dbc70b4b6981c603a46968d0d037e0b6c04a80df01a91dbe3b78d9906fa0d9c10e836f1c0235446d783410d3e1a5c1b481512c8608e402585590ab62da45e08bc305b634b407192b325ea1fbc13c838f0bc6169470a57eb8ab2156c22293d1267238529e8c44533f211343f4d9af1c1d1dbe1be8367043a0dbc70083731ad6040cb1143678d3e1a5ccc58367298908766a88151047236bc0f58341043a1dbc3f483869bdf08e4a628daf03d608743b787e927a236646f797eb1aa205441c357eb886a53146d793d11b3237bc11c81eb043a1dbc3f48d6b02960e1a6f7c3411bde058c6a853d19c2203c40aa8daf03d6594411c804b0ab2156c10e876f0eb211149e8964e9bdf0ce4a628daf068235440f5810303be10d409681971ad6042c1b9814b1bde1f0c09956558dc215642ad96771c2d0016708823900960e2c3f487ef0ede087400281eb256636bcb278449008609449168e0eac8f0dcc1b78d6b1c0205740da813aac3f0a8ca3b552f837221a2a52c0952b5116bea9783730472012c1c3838d294a36bcb2881eb067a08746f8876f0f8a1f442d780e301d203bc6968d0d1bae574e04a80ae8b5f1b842ac855b0ece1114ae18e150b5e16dc60c55c38ab2156c2eb99db0c9a0c146eb552f86e61fa43c8876f1bde004c09994c183323602a52c3730472012c2ac855f070e0e3419c94c5042a578c6eb82791c2a03bc18087d50f8237bc11180050b5e1da29e8ce172673096433885daa607053c08e4e0bb31667646f8827903220292704d37d1c1d37be11c83730439377e17a89db05e135e61f68b7699e7156c2af82b7059233ca6b6c55b0abe02fcb6982b719e708c46e14cf19bd636dc19e8df899d3038c0778d2492e326f4308891292df093ccbe456b8b4a587a2a4d52f0332066c68d41b18ad633a44ed81b107ce33c46b6896f171a35e469483ab12e266cc1e085fb0bee19ec252869b0d2e1c542878559193a322442c88990ebe1522674c1b107ce35b44b78b8d19e230142fd85ff0d3e0bb41d58b0f07d630cc1db8cf3267233a26cbc5fb0bfe365a4b7cd6d19e206c41f38b8d1af225ba6cbc04f00a60bd26bcc5fb0bfe156c90a94c505d925be6788d79180a06c42ff85590bee156c2af8ddf06de365c6d58dbf21ca25ba6cbccf11b2e0f826efccf11af2365c2b583e11bbd365e6b686af171935b660281b107ce17fc34f8d6c99e330140d883e70bfe1a7c6788d6d87d20efc6194cf1971a06c41f385fb0bfe156c678921505da6764186875119d133c66b686970ad61a7c1b283c10ab23274644860d0d56365c17b830d192e33c493f99449b2f30140d883e71ada4fa461983eb161e1a5c2b5869f13ba0da4c9d85fb0bfe157c2ae82f1019e04a40194d6d8ad61a7c34b836503620f9c2ff83bf07c535361ba8d64836306c460245e38ce237ba244ce091b2d0e062fd85f70cfa0414aa741b1875612245c681b1070227742f18e0b19e72764357855b192215646448c9d0c1a276ccc582f7078215ac34d869f0d2e216444b884f19e2325c338830d061e0c4438a8d6d1a9a059c26d94332e8666b4ae1837319e535b62b5869f0ab21a5c6f58db71b9a25bc1b98369286635ca678c55b192233c46b645e38ab63244367855919123274355860d0e3606c417b83810782154c619832b10b2225c44a888f109e21fc90385e3074a09845ac830d192e33c43294e0b99d217dc18689db2caa1a6c34b856b0e221c4ccc5869f2a9e059c6a6c36907c933a62b585590ab635342eb8ce89a9b1a6c2ac855b0d2e661c38849db8ab6157c2c4c24b045915462c48d92836353042a88e0b036210240cb8c9d07020f0424485fb0bfe15642ad855f191230cc30686ab0656276c177822d1a5208cc6ed8d3712e24f4432680932c2d25c64b883aa93b753040d885512606382a4b8c56b331906c65438c9d0ab2322435594c10bfe17ec3578b0f0aa231fc0f181cf1b4234a417780b703611e9ea0c8e3c8d5f1a7cbef45518d5e16843d38c9d29820e041e084890ad61a6c2fd85590bee1a5c64483ab10b21c543a88c7f1132143c33d875f094a15442a483fd1a991abe2d087a70d3e15ac357897129820e04244869b0bf615642fb869707c25294ae98c8907565fac38a875113b6591abf5c5a10ad61a6c2ac869719120eaccd884db0e29591e26d867b2ef657fa4b8d93b12e1574e2b5869f0d2e52941b453fd824a013422693fc93b703bc12285a10ad61a6c34f85590ab61a5c5e58c9119120eac4eb89db13b233c4a5285a70e2a0da498e84db02aa570a6a6c56b0ab2156c6f08dd5048e05540778c911912275c4ed8cf11a9954be6af81a51a3d52962ff85fb26e61a7c2ad855f0aba48541b082ef05da102406781bf29491e9e2b5869b0bf617dc34b87110cf233a2357c55b0abe17fc2fd94c10d5e0bbc1168085010234a490a83810672591cae981df0ad615645878c89150e31fc0e799ed09c254ba357c55919120ce41c094c12c8e0b8c05b95d30d5e06c60f18381078215ac5878c9d150e31fc30681cf0e4a364c6c7888f06e61e9c0d8564786720e042ff869f077e0f82ae9c3fd07c1382e2fd85ff05da34a470554c189122e32a15c4d70e25484e0df81189bdf6654bf54d298ab6157c3b5c24f04590e06244876b33a6) (q (ReplayFast.packedGroup 6 0x2e615b80df0f26204c234845d08d6384c7078e152d7e13c42c18197017210cccc28d2c802b370c2938d6b028e087401c804b16d21d9406f811b0ede343449880151c2124c634f85590abe03cc07380f11bae34b46cc8257293a574c0b49220802b1dbc686852716d235ac6e187bf102616fc234845d08d6384c7078e1509e254cc2c18015086116fe6e185271ad6051c10e803900961e4c5b48765021a1a6c34f855b0d2e16fc70995ef26fa383cb5f81971782375c07789308b7f370c2938d6b028e087401c804b0f262da43b2885f0d361a7c2ad869702da2c7470a8cf309d24df470785830a5a1b842df8d6d8c9a5702679c16d10ee065c5e08dd701de07846cc4b698ab6157422287d311122c7470a844d2bda383a58ec25b0e1a65f2444c4450d361a7c2ad8697163a384a3b7cdc30a4e35ac0a3821d009600e434d869f0ab61a5c444876f010e05b40b48e131b3203a43b287d3163b112caf78e0891131df404180df0eca1f4c07d81051a5a36640cf98f48fa715642ad921b1c211dbe6e185271ad6051c10e810d00961e4c01c876f1bae1f4c4448e008fa71f4c69680eb0eca11143c9869b0d3e156c34b8d6d026a13a49be8e0f038a112421484271c22126c58e47d381d61df46b698f48edf149c6b5877d0fa634b4070876f31e91f4e5b48e01038a1f4a5b4cdc30a4e35ac3c9888986ea59f40d38d808fa7095c16d8395292a5fdc20245278efa057c4448e0119e61f4c6eb93ab16d234342938d2d037e0b6c06a802702752da63be88891c0233cc3e98dd716d2111403e93ab04ae057cb1c80511b86012c3df811b00721a7c2ac855f293a36bc91081eb046a218410f99651c2a160c707845f08ba384c70881531bde1d92293c77d1112380467987d31bae2da4222815f2c72370c025803901c263d40cb81410a4e384c0a9964296d34eac12b815f00a267a40458197036a06fc01f8d991a5a34345b498f4a757156c2ae808301f2041c07f8d2d1c223434a6a8483090a632a3e9c8891c02057c6e1804b007217ec2ff855b0aba0bdc11b964705de06fc09d80272fd61f4c04180cd01ee03ec21e8d991c22383c0a7960e8fa7057c4448e010bfe17ec17b964705de06fc09d80272fd6370c11b8cf300961f4c01c85590ab65fec6cc814f0eca11149e893ab31e15fee0af88891c0217fc2fd82f72c8e0bbc0df81e6afd7037c07980d709363842b23c8891c02591c06f80eb01de03946868d991a5a02540da80d4ac8f370c11b8cf3111238040af804b0fa600e4b2397fb27565fac3b253ab85ee057c02885590ab611149e88e1504b64eac384808b0c9a010c01f999d06055fee4448e011b86012c01c85590ab65fec3b2844527a263c6b6d8e14aff7057cbf5c14f2c423662b23c15f01020e746e188891c02057c01c96471c2a4f442d7814f02a6366470981b52de314040a056478e12385a90dc4552c9e384c38696da99e722247008cf30e7e385a679c2b703861032444c15f1b860f9c44482b719e60afc6968dd701f2486c0d88257056e0f9cbfd839527d2648a90dc2572c72227418f48899b861f4c4448dd7046e486c70880f31c2e0c149d1c5590ab619343278e150e12175a90dce171b8622246eb823702be012c01c855b243638549e893a30eca037c07780e51b3234b40d981e6a747053c9798d9891130f9c0af8dc3009600e434d85fb0bfe156c12b93a303621d1c44497eb1c2a0e74cf5823b0e92384c0a9876501be37bc190831f1c2209e417a81c12bc221a4c7753a3a746385ab21c21d0ec94e8e12b83e702be370c02587bf0072156c44497eb1c2a0e54cf5823b1c26054c3b280df1bde384433a99f1063e4e8c9f48e0f0b06088c1f68c2aa74717fc2ad855d08ba5bc421e97bd027537be07880ed01ce36646868d2d0366487a10ec2370476375c10e8e149adb065c0f394c11b312f060cb876f1a5a03e46c081991263485c6cc476f832e067ca5f8d988b5f012c11d8764843b15642ad8e170e1259da002c005020608741b98d6b02ba1dbc0ef421d8b5e595470a86e504391dbe0da81b31c0233cc69645af8b5e0df434d86971802566438a45af8206001415b82591c2e19c418f40059c2e00140aa81591b320876acc8e12800b2f0470a8def043a15642ad89311ad61dbc06f85af1b32058c5fd8bfd0b4a168c002867517fd1dbe6f7876f0472012c2ac855f17865274a628d0d067200dcb5b4bc3809636bcb2881eb274524c6028821d0082044c9428def0ede08e410c804b0bf617fca198bc3126235b417a8b709adb02540d98d0d01d23662498d433032e01440208113250a023411c804b1ada025406781b31b0234344988d9903064ad26b6ce010432012c2fd85ff1a5a0bd46b6893128312f0e0cb80510ab2157c0df81b51a5a20ac6cc8d8101c652745e14def8ede08740208239009617fc2ac855f06e60dbc6b58e0100a2044ca1992852c8e065c0df809b1b3234b46c0949d02aa2da45e1ce3d2ca250625e0c21d0ab2156cb3b82592caa19c438385db115e6654709846b02b200141b9836f1ad62fa470040059c220df434f85590abe1a5c6f78339000a03b40738d0d1a5a5274ae983648edf15642ad84451c2e4ce470a964f089a041c33a92311c1d08761be869b0ab2156c34b8367043a0dcc6b5876f088a4f44bf58e1533b6) (ReplayFast.packedGroup 6 0x11ce00a8de30ab2157c19c8341067e36bc6f882a304290b0e0918d6b021a012405c8e11002a378c0a8811b007233d42fd85590bee157c0768305023a0ce41a0833f1b5e0d9c1b695e3042a375c6e18e152c9e19ec13c83730c9e489c60d87b3183e11cc16182b925110c1608680491c2200546f181510072156c2ae87850f161e4495984452c9e1124707843f09d204dc1b98d291b85048e05c8e1111120c143c58123002a378c0a880390ab2157c5018dd7126236bc6c0810f023a0ce419f836d2bc608546f88dc31c2a09e415185af1a1a4c042df4931860a1e2c00a89311bc5280e00a8de302360d9c6d78931ad7a3602444c0151bc6037c07980e701da03c46eb8d2d1a1a366400280950366370c16b80d4860b02e470887b9060a087607980e7043a375c6968dc30fd3092c3ebc2d710cd0c1601c80b91c22048c00a8de302a24acc0258dc3002a378c2ac830506da36bc1a088b8860b046c34f855b0d2e48541b44123888a115422487e91c2502e600a8de302a2046c01c869f0ab61a5c05c8d81021e048c19c8369023a0d9c3c2878b0f1a375c3bd87d70fe20c14696804701ca4acc222838f0dc248546e196cf058235acae193d11c290c1607d8d81021e00546f1815102460ce408e878d0fe2046c34f869706d202e42ad9537242a370cb2983731c0235ac0df830533563662182cd81021e00546f18123067202e4a9b811b0d3e1a5c1b4855b242a370c1b98d6b0096054408e878d0fe20e3c37087870f5a0d9c6eb878b007203bc0ee92b3088a145c70981612e99048e6c0810f002a378c05c815100721574091811d0f161e1c3eb87ad111236644988dd701de075c0cb8199033635ac696849b29c25e8c07d80d71c1e0adc013804d060a04ec3b892b30c9a22bc5014931802a046c1b38d81021e378c0a88123023a1e343f8878b0f7202e42ad838f2caa276c70b8e1533c619d42d99618911300546f18889000a276c6e14889911236bc6c0810f002a378c0a88123023a1e2c3ba8dd71262343414085be92635eac4448daf1b02043c00a8de302a2048c08e878d0fe21e2c3dc80b90ab609e4102949f1b8629644988d291c2924c600a8de302a216941c74889820a360408780151bc60544091811d0f1a1fc408d85590abe0d9c109836d1bae02146e1923706e60dbc6b596211c0116fe04880eb0149048e6c080151bc602e40a8811b00721a6c34f85590ab6157c2ae869706820cfc6d78df100860d9c10995e3208208541b682a31bae022470a82791b863434075804b2cca1dcc3b494fb27a2383cb009378819f0414cd540b98ab2156c1198247048638546eb867308d6176a00ac0b9002a36040678d0d030e043c3c38122817300549808d81019e34340c385bf0172375a2dfc0eb0b7e599205cc0b91b320ce40b493a4817336040678d0d01720054980966704f216fc6eb8257020e0c8433a8e16819f36040878931017200543c38bc11b3258bc0a7811d0672582c6d78889019e08f41208dd72c563852444c0b911122c7470a93d116d12226080803f1c2667e4444844b1c2a057c707825b245924c60258930978302e4080950c819f02e46c0810f002a1e1c6cc962f029e047419c960b1b5e0d146f880cf1bae095cb1588610cea67ca067cd99029e360401c80ef0ed21dfc0678d2d2f1e0b04498d9ff1b85033e01f80b902361a7c2af855d009e025401995e1023102e600a87b5023600e434f855f0aba384405c99ff1b86012c10e80cf1bae08dc4988d99029e2f0c7008bc1056e0b04696804f19e600fc07a80950066484c06a4cf3926267fc6e180cf1bae08dc02580b9007234342df98ee978338445e080b926392f0e11b804b057e4c745e0d3a31c2d24c6a8680cf1bae67fc6e180150f6a087498080fd01ee343469685bf011e02943e9c1871b011dbe07b92168b7f15642af82790502530c6d74527af3e1dfa067c0cf34023662067c0cf1a5a149c686808f002a1ed4cff8dc3043a012c05c8e11260200e40a78e0b031a36bcba482350ed21ebc3bf85bf0182129c0ec45bf83363602293c0cf1a5a095c00a87b533fe370c10e804b017200e42ac855f293a03fc6d782350a4e0a7418b8d81056e024ca868d99029e066c3b4877f017d149e2af8559293a36bc12b80150f0e046c34f86971be20dac1a28d81021e062408e814710d635aa219c10f2605033e00a87b533fe370c10e8787009e10cc6d780cf1b32053c293803f012a4a1408595d31be20d140c7811c8a4f00e4cff8dc3002a1ed410e84331b5e08d405c804b019e36640a787690f5e1e1c9808d0d031a53346d7823501f2095c18b949506420adc7008bc306ea35ac0af9639113a06c41fc92528867095c00a93010ab2157cb058211293a0d6413c8d0d1be2064cb328d80819f03e412b80150f6a67fc6e1821d017236bc0f5823508660c5ca4a8e01297e00e40d980cf1b0235ac087814706ea54b2219cdc31b5e08d40f5816904ae09e497481fe843b38442ac855f01e6039c0768dd71a5a3434ae9949d294a37c46d782792cf102e622287d2802b67fc08d80391b86012c2938d6b028e08745b48765002a384407689311a19005600a82b71b86149c6b58147043a00e40258b690eca037c08685f7017216fc68680eb01d203846eb8d991a5a095c0b4804f2c720c7c045867500d9))))) (q (q (q (ReplayFast.packedGroup 6 0x5a1a5f2c039007635125eec1c501a92f0671496991c392e666de8d4d1bc12a7633a8754952f156c5ee8a9d0ad616cc5f245af800a2a5c2d74a43836e5f5245ac1112ad51f5e2ac855b267116be00288b51a3e15642ae8a03340a13846d08d9d08ae350caa08cff01da1f5c2d7815102a6364cc4d8d9e8b5f16bc6c687e91b1e012c6d0824100761d943c394e51aed1f5eaa085af0bf617fc2fb96830cf6672c1578cff0fea290a2d7cda10b5e364cd02869b0d2e134c6cf87150dca1f5c27083668faf17ec2fb96830cf6324a2d7cda1340a36742ac855f04a6582cb1d821106720d646a184d31b3e054caa080391b2a09e422b85ff0bee33fc15880ed032653742d787d71b1d2c9612d924a96430d84af14a9d8ab62f9c5ee47b98f7231ea466c1bb03cd230e2fd85590bee156c2eb99db0cf922fe33b9628916b001459288cd153a001427081e3016e011434d869f0d2e06dc45f8b21116a01c49bc48bf8d361a7c34b806f01fa4de245ac5ff0d3e156c241925b037a0efc269869b036e143405b80450d2e2c849bc807500e6236c4618d97119e22d445f842b07d2380a54ec55b0906496c6cd848519e5233600288cd153a298c6cd4a9d800a2a5e2ac855d2a0a108a531c5590aba52aa466cb25016e0014022869b0bf615642fb855b0d2e10945e08cf314c668142518e231732136c54c8a97119a168c2d28a9b153a1c5433d950510d92e665319a051c46113421285fb016e128c2ff855b1986381c5cc89db19d6372417a82c9172d2e667038e23016e17ec2ff85590bee156c33d8dd905e20b145ca8b970b462e62661cd550bf602dc251855b0abe330c43a8ceb1531330e7118047016e17ec2fb867b1bb2598c1228cc309a638840a98d2d2ce635bc08581b52759330e2698de71c461a6c2ac855b0d2e388438a86e5198a15ac6614d2d828e62da686c10503520694685962319f5336e2ac855b19b533d6225977899e768146ce4cdb8ce64c3a5e0cb251781307e32685da978310942fd80b7094a128c53b4b25800a2c946bb8bc1340a367407380470ab2157426984e11b3e298c6a1842321d6054c6d080390312020c6ca80b504f20a8c14e8d9124765a0c97e4bc199fe13843fa4b25800a2c942708bc0983738b4cc78e269783001405b85ff0136011434d869f0d2e2f0408c937930722f0e03881e8978302dc5e081b728fd2f0659984d30d3614345b4c1b703c52cce022869f0ab60154915882b09c2141c08c4b25800a2c862ac855d0846021cb2d4a638ab21574501c467084524d6270800488e7535c052421d8d36014402a850c82470dd449a4015809e50e2002c0051aa2156c2ae81231b0208746cc801508e6065c29b81bb036e110c6968d6b1c1e024c08881770f421e54b5f8a0288e700540028d51043a36640b18d81024617ec0f092a32faa041407b99fd1ad638442518d2d08e6383a00ac0051aa208746cc81631b02048c299852f03c24a8c07e810501ee67f400a8e111a5a383c6b58473890a0694514421d800a354410e8d6b02b6044c23980051aa20874ad88d6a88e714cc09d421d843a384c0ab8d81024653042398a6333fa383c2788aa1299e151404680911c22531c686447389d211cca6780931a59298e10e8e130246298c22e8e0f09e229e2531c445298208747098d810246156c2ae8e110a8a28ac5908537088611ba239c4e90a6614bca6794cb01223432161c6752a25048e1618473000a354434d86971b02048c26b811d1b3206140c18df11a1a0404b6c8713245e1c52091cd81058600146a88027298e34340c18122858700146a882c31b32058cb2d8d81000a35441618d9902c638442398d0d002a00dc076818b1ad637c492b8a6309ae058c92b85ff0bee04a4592963b16392c9634d85ff0bee1a5c38a95e3163b0abc1f24a6380921b840028d510d361a5c26b95a31c260d6c1b0814d08aa378c38a99b900d62c7441e851a8587385c2398d81030a37c453181831a1a384407886e1000a3544020855f0aba0874709815708aa0b0c3848de3164235ac0288113086a00cc1b080950a3e36bcb288d2d107208fc02392b29643055ca608111163a146499095fc963b156c2ae84e909e25c5470742c39c261b840028d510d361a5c70a8715058658ec6b58daf2d6657a2531ca631c2124c6162961688e724c42394b1b88d214b2531c0051aa21514501c4d71c2524c670b85310ab600146a885392faa35ac39f8e01111236640d08b070a6214e429a873f1c0200146a897d51ad622246cc81a11602156c2ae84431c1e24c40028d512faa35ac2ac84f10856384c58d81670a5a16942368e1492632ccc592842b1641222629c81e28fa7058ccdd81e88f7315642ad8cda8b13044c94244738e9e385a182c3a306ea298a161c0051aa21a6c34b815b022610d410e871506b604ec6f881b71b3206146c0421d800a135c6a841b38cde175a091cd99023b058c97840b98ab61574ca7401582c601040288113105606ccb824005823a02e4b1780051bae5a6c70080151a1a03f42fd85ff0ab6157c0f4808502ba08b46b58dc305da4c6a00ac11d0fa602e2002c0151bc6156c2af8123000a16246e14123823a58bc05c411d802a378c08d8243047e375c1b38dae817302e470880151bc605440918d6b021a0b0c6868473023a1e2c18287b90439) (q (ReplayFast.packedGroup 6 0x4440cc81dd044210c43ec95fc844333a4687820389e2135c68941dd80ca03a40df8cfb00c6592c0718cf7141a1fa46818bdd1a2a33a4687858319fa06640ee80050826013c06f869f0ab61a5c67c820309e2344c23492e506ce341c1b48d0106820dcc5d84203ae4a21da0eec0050ab2156c0218203140d06fe03280e9141a038c67b87e91a06592c5ee8d1519d2343c2c185ff0d3e156c67e81dd1a120ef461583a3037d080e2b28d0083bb01940748a0d01c633dc3f48d032c962f7468a8ce91a1e160c00285590ab6662c6808565190106fe68582db2f45019650680f101be17fc34f85590abe1a5c01f949d03ba2f9cae98db3012a37d46c283bd00ca16240df836b1aaa381c1a283a3033a0704573406581e207746b78a0d17ce1fa46e495d31bea037c2ff869f1b0a0ef40c28065060a381a032c09500c9077650689db01c607741018cc51a5e00145068bdd1a6e157c2ac949d1a42159403180610d36156c34b8d230b0608843dd8ce70b7a1c3c42f86750f6a67c413c979c8f77095c2af8559293a1a7c34b86e11a7619d443094ac844334d469b869b0ab2156c34b87151a4e1b94673420381c607746628d2f000a28345ee8d370abe1564a4e8d210aca00fc06f855b08d2080c68d89db1a46160c50492e51a4e0dcc60c420388d2001407181dd198a34bc2098a0d17ba34dc2af8559293a34842b2803f00c6037c028816125ca022c693824b1a46160c101880d0839080e0f5806300c21f143dd88070442080c1c185bc998b124c6624ce9892e331266dc00508324c7c2c199ac998b156c2ae9764837f06fc16d80d497bb11ac66d4b33882610b2531d81d0265283607780f119d235446ec81dd812a531a0d9c5590ab606ca004c0ef03b9001600284d30011280e074952328d2378a4f4c9db1a0524d60b085011b311b8e0b081972de1130622692b280cb0b6c5ee4009800a15642ae8a03001213040328e29047667fc6e54065898200244f480648b5f15642af8dbb293a4cfa032c4c10dc608ec49a8009000a68142d78a0d1b9215140324a0db3fe0022032c06500c208cc2ac855f33fe351c681933f2c16084419c8279031a298a371c93509820194030823300120014d0285af0ab2157cb1b8d590dc6582c108833906b209e46fc818f141a3454531d4dd2de9283600484c113d31b8c2ac855f293a67fc6dd493589820024b1d86e3b3fe4cfa260c00509c213046ab85af2cea00245068d7d000a681471080f124862f946c344c1800a68142d78a630b5e13040048005340a490c5068d7d02ae1b8c5f296908dc716bc2608005340a1384b1844c180120014d029243141a35f449a85af02ae0df42708b33098236bc3b484d90f5e13a43718cf91a7e677c0ec8885832e5622371cd7d02ae0df46d792ef17ca33f4cef960889830014d029243001228342ae855909c22ccc6628423010e020c6be89350b5e055c1be85fb2a8202c42518027011a130401c8be50ed213646c18d1d0efe13a427896d11aba065c09e44c182ae15646a98d411a3212146c0877f0f064c2c3b4882f0a32147c01d89e9098213bc37188849bc7060cb844daf807200ec01b8daf19f135f6cff8cf2998b16bc0ab8005340a38640268d8517ca13846aa4be583022f92599c005340a16bc531c0df17ce592c50cc095016128365318004926b00142ac855d2956387402685af000a681471180f102ae490c2708d5900722832004c005340a490c2d785590aba331449a80091c4603c42708d59084600e422d8e1d009a28363b287872a463622004c005126a16bc6629a05248615642ae84e10012379c6a580f10072108c22d8de5009a1d943c395231af900260029a0509c2283449a80090d361a5c38a85af198a490c599800509c268142d78de31c42355c0788a190eca5a443c395229bc700142709a050b5e07243728c7b0a8a58c468895412c5a5a445f38be5821e59ca506c69b0d2e1c542fd85590bee156c01c8be51aae0d9c372867b14192cce49a80090d361a5c38a80472b6a344caa08d34943316bc3b2806b0f0e20f4a688d572a46361a49ac5ff0ab217dc2ad855f046624d41228247048208ec6e88da91b7a0844cc590e4926b08cc2ad855f1bd608e41168dcc801324d42d780e9000a68149218a19166613840048d58966716bc002818d09c2356250cc5af000a2864599818d09c2352a599c005340a286449a85af01d200dc662924314c637940269310943324d434d86970e2a001450c8b3309c2355a599c6e518f5286649a85af01d200dc34d86970e2a33140029a05248606345318a190dca23849884a199666386a49ac5af198a0014d0292430ab658dc49a9631143237a41238b331c3648ac28395291ae12cce12385af031a03a401b85590abe0134a7d87650ee61e1ca928125202e003419c8db52e9e029250cc5af000a6814b1b89352c62331492185451bce091c2d7818d000a6814074809d0ab65a4450c8e1924b6127c5994a19821e5ca2506ca190ad628326e1c5590ab6370cc904dd7848a08f41218db72c7637aa6e1d9b70bb536be680963b1a0d36660e081409b2f13c428c458980a216226c0c19b2e8135ae0cc88b49aa303bc0748d049a9b055c0a48d709a8b13c426c4cf3809a012c6e24ceb82ae4bba662c157198705546f448678466219c99f4be781e2) (ReplayFast.packedGroup 6 0x9f44e585a50e6e26dc03c8077007e010c022807b00fa1f74a0a888f23b60d1c9a380a112122594a2888b70a5a257405185131d66159474643478b662ec429b9453120102864e589b704fa10e45d886bf282a22543ed85a50b421a9c0509451124626140fe83d106530e0c1928346814301ec03c839b282a225441f86a7003601f4296813f014224348ee891a814316e42db803f008607f405086e507063a3405188bc814307f4a0a8895107e1a9c020803f006a010c2b48e851ef21bac7f38325065202840a38513109b01249c647dd84fa272c21c85b300f200fc021807b143e25b49a3892b11ca0e6c466885e8e6f09f44e584390b6626dc03b807d09921f7439b934713891f764e589b717621aec3ee9415111e476cc7d897b0dd208044cb47dd808201144f899a913c11cde5d88079008601ec39b87dd125627c40fe84a70736233488447dd8b662ec4a0a8897112a223c99787db23b663ec49383d123c625ec4f483252b591cde4ad896d0dcf63ec3e5941488732ec44e586bf04fa158439b86e7087263ec48c89f1199e612435d81fd12b51cde5d8872d00ee01ec03e93470bc213443a9803f008a3ae48e2847723a91ba619697e0887301e4020804500fa10e435d8be709cd10e639b89b704fa272c3538439125625b4cb8898d119a1f7221ccbb10d7e505466788950d2a135441f843925721ba44be838312b91cde13e89cb17621afc373884d13c61cdc949484d97621aec66789d08e6f278c39b941512562334426896c8e6f225c39b932f121a18444a949e39436248c4b281fd30911b9e4f186e71255278ec7e88a0887301e400d84390a7a4f124f0d1e123e263ea373c8a511464cbc41f86a70082011430886e70a1e139c35d896c924f27b49a3891884fb32045d8872d0e3a01dc01f8043008a01f44938c7b141e278c35b857f183a1d2c301861d1926134413e8928924f2ec40218045124e27dc35b857f183a27fc30e89fd0d4a339c48e49279762320439680770086011403e89bd0d6e15fc60e874b0c061874268892713ca245c4f086a519cf50dc44791db30fd249e38e803f008601144938ccf143e09f631284b31d6a447c8df8e250ca211d413e97dc999f1afc02080450d4a505444a883f33521b9a493c92b124e505431284b32b0d320602180450b425ea44de4a078b56281a60ec043008a1adc60cc6190afd2f9e297852c8aab15549864bb197622762505c6030c1a181cc1d8a0a97632ec45e9c53911e12ec603c8077032e26dc0f08041007e006c463813b12ea073c9bd81310a6226c25ccd08d068a42ca573d03f28e63f5a510ce471ed6060c7ad4a1982aa3e5a506c60d0c2a24824f7c5350a72035a4f4c97b13de0e0c4ad48cd931a25b41c18a2088e7023c070847331e9217e0fe80a31d09203622d98d48f7f551ca6c96bc8f7706a471e4757a4c2511411445bd971a15461f98b7683bb06640a49612837f4c140eb40b989ba1a82031c5b30c4a183435f92ad114a5d6ca5d932f2af9005e00b806301be02e46b780e71432346a05cc065002e357c06f800508321a5c0ee80b880af008c096401780ae005c06f81bf03bb05acb73853703c106fe02b8697002e001420c80b9823a139a02bc057002e037c00284190d2e4d842734057802e018c02b80df2c06058c34f85590abe1a5c00a812d017252741b280bb853a5fca05cd6631a4a039c6ec4057802e037ca86401780c6019406f80171b3a039c50c8d1e802f01946bb8111002e67d4031401780ca35dc03185590abe005468f80e501263644a4e8bdd1b1a276c662800500ca366c2098da100ae018401e8d8f193607ac00b875710321efcb6480bb043d005601f855f0aba0052031c06303ba02e407580e11a4a01946c880df037e201a05cc7bb03ba088405c806300ca037c00284190ab2156c5ee855113b616f46af8d9f1b42326c6cd84f1199e57fcb1d87f5154516f65ee81690b7a4dd4b1c45bda42e095c2fd85ff0cea2fac18f45518f762f740ee82210172018c070806513b61544406869b0d2e1c542de8d92901b047440345bd8ab6367c6d08c9b0dca30722a8c9db0d362f7434b87150aa216f44068a9d1aea0dcc6e7480d93b6349ca978b9884431a6c110850c8b7b1a5c00284190b79201eb4080048f77077403180e101da019406f800508321a5c6ce8d33119a16f60b184e683bb018c0ee80ed00ca367407595991bb1077606f936103b90c1624d950083bb11a403180eb01c2019406f8d1f1b22126c26786751b45018e0318d0f00ca33fc0ee95dd037633dc0738d110172088622e95ee8407037c0f441dd80c6343c2ad855d040602e40ee84428407018c68795dd00ca33fc2ad855d254610f4af781dd893e34440738cf680c7018c0328cff03ba33dc0dd8203000a106434b816b09cd080e0328cff01be07820eec06319f6019467f80df01ce03946888d0503ba07a45ee8d1519f21a6c34f8697010e05a40b595ef06ce341c1b487151a262f4c68041dd81ca34140328cff09e25664689406399f6080c0318d1101ce077467b406380ca33fc002841319f6017c03181dd19ee03946828bdd1a2a33f40888d0d026a1e5c40b84310b0627a20eec06519fe037c0dfc16311990196031800501d2038c50680652c9633dc5ee87e91a2a340c6748d0f0826160c0df8cfb19fa))) (q (ReplayFast.packedGroup 6 0x26dc49d89ab138a231c255848d1d320634855448d9d863e0c1648f8a80db269c28589ab00da15521cfc2f9138901b61cf89d10c12255c38d86ad0e4612a4304863508e201dc03e806d0a16132c45680190142036400e807b112e223c414884f0caa19442d0872b091a34c421287630b320ae41158f108e5712a430480a1003a01ec15e82c10ec608a46e3450b806a14d44ec44af87d25f121cfc06d13890e6e1a0908a80db255c01a89d900f601e4036839f13a223344e5839b0b42158446e8993095e19c4331880f007e010c39544af87361684257897510b24ec4c61439b873626f447280a1003a01ec28588d11381142e050893b003a01ec2c0822b0a152396050893b003a01ec36c822b1382142e4ba83830a15237630680a112765f14050893b07de2f4a1cdc043008a0e6a468c229266901b64e886b3006a276403d804526621d24369806d2696186c2d0880f9226203c4b8450b843643da257c50b095d0b2e050893b12260be416548b7831a060472f48b38a7e10ea165c0a1127627044c9897504c60b2a39bc737140d22c6020803f226122b601a89d88fbb086c3f947378b66169450b4731830e419a2bfc043008a60ec2be86032fb1142e0208043067a0cfc7c044af8082010c88683451f3100d601a89d088eb18dc9ac875d32ba0a342ca42bb87e222c201ac4750576223c8ed803511da4ab223ac2bb111e476c01a9283253225f415d888f23b600d402080452d5661fc4c542bb857600d430386252aae4fbc3568475114a213c0508043008a24fc4ef89592f524fec2d0987b122d11d601a8347aaae1a0c95642bb806a181c326872d00ee00fc021804500fa134425784b3068e1d2c88f8eb50576225ca0a93870af61ca43ee8a0f050a4fec49442bb80ee01f401a864d09a200fc25784b30e5a0d1c3a58eb5008a46fc23a8043223e3894312857f0c0e1c74050884f10ca194432a85a10aca5ea450789490576142a1a3c4af006a18942bf92830142010402296ab068d15fe25986070142010c02288a51142213c3ad86510caa15ec39485a105ee0f04bd4980312920be449044af806a181c02080450afe31ecb5588d1095e22843ad869127de1ca44af89f707aa4fec48e44af895e27ca2bfc0a1128a00d43529557111e476c94c897e895f4a0c01a434792824a644be4035868e00d44b386ad134e4e1c44791db0142253494c8988806b1aec19c80a1068e253445689a70c26010401f8035003a010c022807b0452262494c88a1114e1d6c3af84e713fa2374287854b0e524ccc0c7819103aa074c1ea84af1c824bd47214347983a15fc47289a701420d1c4978907129207f40508907125e00fc02188b307ca3a1a1a3c8e50afe1cc44908909068e216444791db25322432398c57f0e621cdc8f7888f23b64a644c1473180f201dc03d807d32de097c31989a70e3a01e403b807b00fa21649448897265e1cc4051847523c622da398c859111e476c94c88970f92269c12f8613051207f44a9457f91ca028460e88fd0e6215fc483473191ca269c60e88fd0c2618cc48089211336097c1e587309203239460e88fd12261aac7f2890107aa2302480c6ab1fca216444791db253225ca47ec6bb0082010c8fc83c1014226f449d8859111e476c94c897491cb010402188e50d7623f41ed91f891fb239430d88fd132601149fd89a70c2602844de90f9127523f635d8041008601141e0836331ba01b438584e691cb269c30988e50aaa23f4be2895691fb186c47e83c12cda09a44c948fd91fa155431988e5134e184c9ed86bf0d921b2c4be898b00820114b5548fd8d561ab439b48ed8142010402286bf0d92253cb55894091cb028449d83f712e9233660e89bc917b18dccae48b184c66552398c3f10e6115fe4a4893712661aac2bf485f87961cc23eec6a50d5a25a239bcc1d12c11ba61f8944a8aab028449d4325864a1552346c7cb2aad182e90391db07e61a322bfc6cb24d513ee312865284fb47bc99491e2814313ec13e80a10d66011402096ab1762010c4c1898d12fa5ea499885a112ee26245058625250622944278651096625fa13ec4fb04fa26f405080452662271213ec27d0afe26f213ec64d17621b2c02280a100825aac03b807b04f20c844e8860b24f6651c1fc827d132649d4478460b8c162ec405088a123d61d6cbdd91ef12ae264cab293668aff0284359804500865ea42bf85c50c3a245c374891d114e12cc3af93328d4f012469645b78daa172438744fb89f6269c4e8857b8d564e1a27dc57b0142223c8ed804500825aac2db86e90daa190c5d886cb0d660df444a883110921cbc1b88625138a65742e484250e2a13ec4d8457b976216dc365888f23b61ba4353857a8dd301e403b807b00fa48445d886cb0e5e4aec374863113d51ba65d886cb25b2513439992bb11fa0f9c4ce826f2f791a9e2db807d003e011405080412d5618f4cae843b0eba086436a855b17621b2c05088950fc64d24191837707f214dc47845b781421acc02280412d5622643af888f23b62ec44be938312f625fc273850f0a9622f429b81cf11d915ee95689c4887301e403d839c873718642bd434787a622c213ec9ab270626c2050c9a704fa272c21c85a50b421cdc050834717621ba44c2820118550d1e35d80790082011403e94510a5a139a050c4390b42) (q (ReplayFast.packedGroup 6 0x6d60af81b503bd16fe0758237262616fa2c4c22f04620224018843c803300642c449c180324b9a4dec019332d26de00c932293630064cb249ab80325d0a4d3c0193211268600c977c933f0064972499d80324822446c0191119266e00c937890570064415486d803221b24cbc0192509265600c92389327006491f498d803248b2019c0190065022e00c808a931705346a249898032186caae4985843625da4c1c14b0fda0c1a4bfc28304fe3a2a4bed82b071d25ee31c983492ef1fcc943944e92eb08bca07824f0e2d08ae323863f045525ce00c846925a525c699581ab03463f8a061c14b026502a604780e10ee61dfc41680a901860be425f496d8c12605a2bbc57729cd077608881dc92d3013467a4967807664d22b4c6ad0ad1259630d988492c3186cc58476d8d561db246ec04d11b9155625485548aa30fec2a8495f88d6370a4aec0f7339d256e0ae973892b30fb4abb47df8d5a1f7a2c3c6a50b0d244e087891292af111c5994433830210ca020c45f0081254e11a9744929f038cbc7494d81c263d24a4c6bb2805251635d93f486cb1aec1b2436b8d760daa4a0c2652fd11db638d876c927f17e49d9493b8d765f4a49bc6bb243924ce01e96de925f1824c07401d803211b412c92fe80230d84c73400b88ee002c3b980a7000e004400e471f88ee1c7a495cb0d15ee0f2c56948cd919a0f541e98b3c8bcf1d6c8f583272aaa179c1d24929a3da4e1a493c3cd2809248e2ff83be875305c41d449218bea128a48ec15702aa1baa0f3c07100de079a48dc28716152466b6097968aef006431e92150daa1724a1795ab248e1aec2bb42a585220a9448b47bf83d61efa48bc4a10c01244e0c4967e86d31aec1b4490f83025af2486c5012821242637f86f32a85241e0af813b02821424aa14901800a342c23b8e0691fb498c250976891e34b5c43c45cb8b964992476c283031616fa472c0192e0d237622680d091a3066409a48cda9222942216c781102e0304008842c918f05441a08386918308f415f97449167104c223841c916305949dd48ad889e00f407881550ec921c601b80e10eb121ae07480f11d69215e24f94ca901f5eac05882a12dad1fe619695908e9b020c04085de8e6f1614395c85709150b0e23482c28e3f03a46f14629889e115c8db457d96022c243138afd08e212a4304857d161e1c74a8b9383160e2294414884f0e9a1b542bf864315ba1c7c8f298670e562c122becb09160218a42be8b028c53225c3148b050af62c32314cb011606211c58484a90ab21adc39b8af70c521fe239bcb010e6e2c223fcd8c516151cde3048b03161a15f444b955b144915f6304857c8e3f2b7457b82630e3e2c2457e8609095211c43138483161e102c9c183f1114a21942638e048e57182425484710d6215643138629161e1c74a8b9383160e229445086d50afe207c414884f0eb617d42fe92a723ca54c417b82f910ca0274569868505620f04ca28b0c8c5318243698b03161a4fd457486ad270e225c2bec8290afa220c583457f8c4e213c41484a9251915f62598829109e635cc93855588e2189c2454139871a5a9c09c450b8dae1acccb544cb9f420634756443981f653c220dc45108350e7e0c7967e85972cb457883ed15f5077e43594a70d7662ea068c03b28dd007e0c1801e8143053409a407d84e2034404d407b896612a461d40798032022c97282590e2101de00c810724124b94388406d8c32173cbcc40438032014499340418a06432c017843e807f061cb5e403586e259f200fc03701d25baa00ec03d08ee113c9db401b8bea17f41594019803201b4050893b1326010421c801b003200d4050801d00f608a401f807713b224ec4ba86d306560fa4021837d259a27042cd863f0e121d1c2028541003d010e01f80a1127601b4020c97513a2006c020804306c60f04c99934c80ef006401a80a113b22714022d365113900fe00c89928037006403686bb014201dc01f801d0086011403d801b126e266ca8d857d27f618641148973132a243c18d899f05f201e44d085c5118230ac051821b1d1d01e600c80a1003624dc022806d13364fec48780432a3618644cf82f90c521aec2be85a113a21a94940401b80da011400d93fb1379006e0368043008a006ca8d89bc8037244c0ef89d107960b2c4e883cb0aaa028400e807b04520e7c438807900fa0fa49a692d111361c94352801b141d01f64c18619131101e603686bb006a01e403b807b00fa193431482f90ca615fc2d08a13141e166c39b439f93a247ac3ad934d0e4a1a944c542cb80da006435d8043008a26f42be86190b8a0b2c4e241df93a201b402180450c06546c506401f8142007400f807d11665ee200dc043008a01b435d857d0b42546c30c89d10d121a94c558c930ff2171496589891fd6285a00cc03513b201b435d8041008647e41ed832d01425f8426580190802227449d839f122500662658079003604ec03680770d76010402191f903be006405080d5065a5f8403d801d04520f6c01f893b1226231c4ba88f105f227143ae89a71382028c10d8e311ce2067c72a44cb899601b403b80790d76010402191f903be02841ed99bd118e23c44db81cf1161132e036832d2fc201ec050801d04521aec020804323f20f6ccde8077007e006403e85410802036444e95cf099e) (ReplayFast.packedGroup 6 0x11248e6526b804e04fa258c4b109723132932c19f1f8949666f8921506d5492e0a781d6a48700e412280ef029e4ff291fc19b2dfd48ee1408b50a473011c76c4c39850230e291bc0e501d638ba917c10d026d48b63858754931701244c54b8396a20be45c1522182a6051c7ef4be381821dec5f14f4f8292055c7a7521dadda5e2290dc55f0bee1a7ca1e8368a427546409f44c1809a1302908cb4f05f22e02907ce531cf6350622986a68b773d7c4e28fa2814b1164b354009aa3204f2003c03702aa03bc1228d41001216ec3d693112602001c05248bb811a22ea760c2bf058a3b02456c787115948262838142938b04444e251f993e62e328fbcf750d4e3f828f8c61d0d6247da8f6c14f0302548c0cc970ea3c714b427491e190ee51e4a75450388be140c8eec1610a59475601e93b6a38b03dc0f451bf86e25d2a8dbcd771b26350c9228d95067e06245285137889e0ad620982b4a2571214ba0953f12ad029e07687590ed21dec3b996ff094e029a73fce7f0316411a1abc6bb06ae1a82890c2992b514276026804b2139447e88f9121048a08dc89b5121a23e448411d9154a23f08e412382432255443689c823722ad428611d824721311e368508239217502fe0eb9309017d0f5ea8188b287470624c0a83a30f1a1ffc1eb4387ad4e0e1a87cd4250065220651081911101329664984b30956329287bc6dd0a192e8e60983f7174543ae77c903d034a3f52865d49714a1405e0c4818b1c7d28869aa8a209fe73944bff4fe79f7e40fc0cf8ee89dab3b540d4819d034e3b3276acae70336066476a400d85820032728c18303023942170c2e127d53f965748bbf039e29427d4c2c506ea00327cbc1b928f93b0e7198ec3030e3b927c3c23704863fca7c1c1bd0e8d3e0678e848522d53de676484851f513d6e11f824322053d46227800a9e232a546a28a749b333e647648f631ea23e1c0a58d988e631cc474e4eb3865a3acc537487390e6635a759ce8b0a7229941f68a869d1b04fc0e34e8b934e28941f58a64934f0cb453742618796098430a994d07491bb63a489a6875b30c41d68c02892310ac44586ed09213a260b4810511c93a1e1328e858ab21874300485f84c2217a738d20723b60cac1f693429cbf1aecc2c4e478c2a655a721d42d2531270602789c085bf498c2a182df05b61d1a720c14b021a0cfc0904e2988c6544a70cc1ef041d22d622a88b49c2f054c0ab81591ed1128e2fd84a2885f1214b6e953f085d38562b997732da9384e07b81bb2d5a127cbf14b2580aa11845924e118202118c264481982ae4c1a3bcc44708261214b63842f10321de2707c1ed24b215ccc5792469c171c6cc344e098d5a6222703d4e7049e2832702cee52072067c7dc4e038a722b626a9c6491aa538067ae903f031a39926aec0291ab937c60fa822c9bdf0fa45364de982a205547a04de58a565b8a606c6cb0d8e1b246064de38a8a420a6e3c18703063db26e1c4550a3d36ee07c808a9b5f03ac07780e51cfa06ec71c4d9986e647d26cbd0bd231615148c44d838c82128a6bcc1f704ee357601383369aaf014c127808a9aa7034c9d04d5189ae55ca69dd203322125fe4bf8d3a9a8f2e8c2548b929a8b12cc2538a9a907708e441d4a9595622a2c2548a949a83091c0aa92b1071d34b61fb8a4a85970b2c1f98d2c93fb13c44fe4285850a30e62b28b50986b01ec61c8c4280f701ec61b84ab186934fe83390830c9e421a698cd31233d34ee88882811d5134c66988d3b0856302c1f68ccc9a7730241f68cc09a6330441f68cde9a5b305c1f58c469a4f00f401d80371d112de65bc8d23988e305c1f48ba696f3348c5bc83f717e1348e1f883ed16e5348690781f89a371b2c1bb4d0fa16a42441a08f6c9a1b18c493c944f25261b2c6064d0b8aca114ca544cfb85c2180267bc6ad078e563267ac32f042133a6818947f21d9339e2a688910e51333e03f83948c23168c3084c8184220d92317c62f30a530761c186c50dd52f9e114824d049e1c425e9c087280d2ec612a825b06d12cce2628311019a248433e4a638d1a4a0a50fc62b0639286e21288bc942f0d641074a1386b610d2507c2812ccd0de6132837883bb03a40c181dc941b0d941978228941700dc07592b2940f0124bd2844b271527fe0a6844b1b2d27f60a6851d264202822f9c557085617ca2f3c3c70bcd27de31384ab134927cec918d7916e127c608881a502ed003e2ac86b10d41003611b950f0efe02fc006800f14c527b60de886893d70fc4a3a49d784a20d924e7c6d50b8a1ac4388449788ba125cbb745cd8daa173489f44f9884a1c3c28784f8937f606c3be49b5adae48624d7c46b09a126a62c89214934b151cc1e865093231084094803292ab0dcc0ee434b8d5a0d2a488c607284e4a0a462c5cf0ced11fe4df89cf122226bc4d28613118a11fc29789a8918b207c44b88c49223273c4da891113ae4aec450875b134a231630988c49223269401e86130a6a26a4c6d94711105231639488c507a60f341ea895513225fdc48849e98da61c4a4f2c5cf09c9278e129839488f700dc01e84710c1212a423d49df91164a1c9c149d985ee4a024c2c3f713090ea61e683a893a3505495e941688ff00dc01e847e9397506406049c5834e052c1b880c32d4e48da0bac111034e05d20efc37328f5)))) (q (q (ReplayFast.packedGroup 6 0x39ec3284fab839e4c142a34cbb9a8a12dc682924d1eea43749bd80491975001eb41920d0e5222643af8cd3151234446ec8e231bce151c0034cd3b3be33e40c08cfc9623193458887548b67334c2d94b118a72078c39e873f09a6135c28787070e1647c41f0826930621a7c1488601053e4d3c1cd8fe5241a1ab43ef88990ebe2c4462d96951f5639ee2548c4c962364040e7854709662c421cdcf7525822f34740839b068239ea05cc0b906aa4aba9bec2591b754de6541961114a14b069608f749f9306740d08fc8a6cf05b4b12852c99b71a7c1b28ae9160a2c1c66d8cf0a6b32b9c47a5355abba128a9a9c54103c50f161e283d318613e367c6818920c14d3e53d8a77150a29443569900a68f04a4415534386d24cd299cc361055d4cd6c1883e0a66717dc2ff82b299770434b1f4cad851e0a843004ca3994632ec65184a919594cae2fb85ff05614ca65258a6f07d22992814cf9d030241c27a2c5f530e92b1e3268ac69a8b3d148144a898c9a2a546a284ab15112b1eb0d8ac6a63f117c220429185225002669c1cf19a53e560c08f94a5834114958c1871cf94abe0b39394993709949f54779800a326c68f8d9d1b361de467f45958b3616542cc457d95ce15f25aad2b116a911e623c8896a4ab2fcc2598bf8a4730cd401951a1ae6a4002897d00922ee0dd48975187935a12ac4dd42a7854e5d1a8b3d111234215948cc511d9856168c6144ca5994a31ea884c41700653d9638397129b4f5c4435b821297334b0463142bd8e0e369a13dc27b057a11ca19ecb991eca3da419e8f6a9f2b492c92a95229eff3dfc7ca8f9d068244427d5d187223a0d047d5439b9ece0e6c8524f7f9f2a0cfc19e8f7ea203181cac390b697cb053c5f250b78d5a65127cad1091f2a0d148bd4f0f809a012c0238f0e9c975314128829727ae1a826d3c46d255d341601c803d006e392a650d71129d2440225bcda71a09002ebd4800b194242dc98f84b6a26b013491c5029a2ce3d040a58f68991b32340ce81992005323682e81a11f712f46026804920512f363268bd109562f32642c46d0bc24f2c042913497bf32345ef8c849ff3341486e8ff91ee94506119822f223d425688590949c73012c0248fce9b4f03bc71c4d059c7203cc0758e7c989367b4ce58b50966300141558d051ba6376c1428da6965f12ac2598c488b6716cc59885ab165d44d622f93528c531124314500d9ff64604810837322813fee89a900d06de3fea89ac37106ea44d284cc37106ea42627bcd6710a8258d2573cf7915cd16ce2d9991492ab460483d902112aa4502993c09317c54c8e121823721314c8608c8996a61b15749a743a39fba42dc0a590b7208a430c7b890cf261a0e8a646c5b319194bfe0d3903ca5b356acc69836c9f834b647ba4eeb9dd6067c7e052d9a1ba49347fccff9096d3b869828b0280bf012402f4ed581de4b62573cae71daa3b840d58fb29eeb3dd47b8527586de3f3a907d20f25b13d160a78f44a46b0ebc350508d847a090c846520f81e649d2885c245047a090c85d910aa3ef135c7b85095a1764252880c55f0d4142ee1199235223d425611f824722013dd67b3864f1ee93fe625291f70c9e4bfa740d0a50c9e42ea73dc64f212921c601d856508a6572a25dc8710ef6535225bd0dd0d4e3f7202fc04d00963fe2005c00b263e42ec120908c8017129486e800b00be12dc25d400b894a43748fb8ca122ce483c353800b1fb112ee737909301da002a25bc0ed097612dc7408e7b0aca32b298fc23f048e425298dd4c504a26184b88531380a6092c0454b9997324c3619f8341211d4c2e8588199200d25c64b88f3121aa067c8134ebd8bf209b4132943c9d773aec75e530980725922983c2470149286670b8a189f8f3f1c0d0907ca5cb069c01a486b90d603b47414cd399a631ea8dfc0f125c9459e0a8814f028e3f4a3c6d0a10f19454e6ee86a0a00b1e2c3ba97169a833e348b6916722a635048024fe781e245ba6ddc04f1b751c7e8338e9d0e3e45a27b7c053011535061238d409d773dbc0cd81991d753dbe7a081a51d7d38fe383875499433dc486e8f691e8238fc7ba8f6f029632827bcced51fce068c0d08eca9e3304448df438b86e60e2a739c0e101da3c62650c247001512b625d84b7095a328271cce3901d203c474c4e399ce603b48554e339c663bdc0708e729c5f38e47178f78a60b12cc2558b109c5f03b40738e2e9ef339f40708f009c7303a407880e31c7136667bc8d98a607412c78381a51fc54bfe85590af1fa2115c3534f4582aa05247a252f58b062e5a974c21106d14b9e02780f501154b960718f38a5b352dca588f1899a716ac66952d395ee0fb4587521d84824bba76ec25104ae0da2767c463243923767678edd11ba3b62092c12511ba1e2a719c0e901c638ca2bec57d15fd4b36312982d181a643290ec1012439119e2338415101a171421e52b185f22e22956c0cd021126d64da96d700de268249ec93d05f224527a6c24306024ab40a58f4c9bd364dc1218301029637a2956c24302a20c02953c24325094a36321981ea513181c4fb5287a10643b40cc9030a443053c910528582a254d41c74ebd9d7a3d4c0cf8f3ea503032c20187569a8f12a462d47ed84860c063f683008b773e542dd8f4c971f19345c78d47172149d60728f00a39b) (q (ReplayFast.packedGroup 6 0x1d1c77085f503be4e240d74e05825a045499a42df85be412c7f181a721a922dead881c689bb137405c407b89ae01ea190ce9d1d72193c75a42df85be42040d08fca85bf06749e4407b80f60bcc29c8e05116e1934003853501b60b7c323869b0642656a702c53900f63a1445b82bd05e6193405d8e049d0b01d4038852c990b43747c748b780f60bcc32690f9000e143c29c85352816504487f8d552996036c06b946d0c8e02646428ff9116e2a249434c85990a3a141f150ff9dc2077c73e4321857a0bcc14f83209f573eac7fc50f988d22f4c29650dd9f62193c7d6509583363cc27d5cd3f191a3eac0ce864f23613fce05882a92dad01ee26b807a9dfb090c95a4eeb9dfa3b5e775819b03323b5a768c0ff2c8201e2740c19b1e7135569818d551de6067c7e54e5fb25245d2702c321063e0a7c1468647013650446a086009aab066c0cc8ede9947328c0cd81991da1328e77b81a51fa10e9e07c807880f714d403d80070c9a0e9c3698319251e0f8a1d3c0070c9a131c03d85290da60e9a35ccfdd1e02069482243a78c9a0f941f186b9128a0cb42ad83a694673e3c3278fb091034c2c83347a9ac5a35520efd0ed1f5a0604841407b8a6a14e4a0880070a72193426381e311021d141f386d30a1e4254132928f07c2077c05b94cb05be01ec2698e7b27f612b694381ae874f306c5d885da835f28b45148a27145628cc355933a80f70f840f183c115123b8403d800b02e24d2472f8323055e0e9c30e87fb25a2328c3d4889b10b248340d741df87c20ce432684c703c614ac29486b31fe64d241a68711095a381414e82d520623eb494399612292077c8c44e0584ca0bbc7408de985521802256c2b703c609e437084ad15123b8403d81711bd23814185918700f1425632684c7212a3fcc06d9263332a306a7f9c64d098e078c7138ff31dc142563699349075e10127f9c5491b152206003941109a62202588cd3f1ff206047d648818c9a1b4c3a38645098e191c2fe85f503c64254a6580db01ba498c157808100521fd44408da70e1a3fcc73d8b109fe7532c0f18a891dc22e3c92a83f51fe6380284ac1e30c9a131c5738ee121da3eb484191bf1f2940965f28f8ea02f60bc1f1500d9f1e06048334ff9a45242c27e4d545038d0d4e1a993d69f8325149574fab9f9241fc0cc90249eff433c7ee81a720893dd685481a72071001e29a80069e9b4b14aad4e8b82962f32740cd5705c60422722d2151be20da2588d00d14c922de1058e7b0c9e2c447408f608417082c45b81831c893a060c68e6a9cfb28cc5158a291462289c352933a9cf739ec7338e4d03063d7a733c181031a399a73dd0451cfa061c8fb4007800e637a72ec57d248938fead2989521f133d613a80328afb33d41b14007800e38fc0598027290251dc326873f0a721dc42be4e3f89ae38fa6efc5ff1bbd390651d82f9149538fe39f864d098e1bc43858707000e143c29c81e31c7e092c544934f248a1b8419c8eb31f4646bc8c08247250938fe1f18e3f0bfe60ba71fc3e31abb25141f24d418d3e4c82669c9a1248932ee92283630d3e0a9a5e6c37300192886024913492ab01340248fda910307b4115468f853e4d7a2cad095221643fc12091548587397c6504007b1be1cfc161852b0e16135c003850f0a7214d40f185950d3e46dc922964d269d1656aa0864d001215f2161c70b09ae001c15182a9052a1cfc39e86010d3e4d0a125c8811442405c72e8f52800f001cc6f420b916e3d5a003c4d5000e48949e687070a56166c0fa820b2626092c18582288417082c26a8007244a1c1c2cd81f509a647c4295870b0dc218fccaf86d9279a156c26b82790556569c12492130116539c06f82b72502078c16143a3944a0cf657b83cd16190b0e19c864d0e7e14d4263833d11023a2c5448d411e9a4602105c0070e0e082c14f828d0b29082e26a80070ab614ac90992250e0e134c8f8870b09ae09e42878cb50586082a1cdc9a706db2bdc0e78c2685870ce41e0863f0db2193439f85390a6a078c263833d241a1ca444b88990ebe0b0c7458a8920f63abc81085472c290cf69268cbb1ff1082e65a859b0c7e1b64287836d0a7214d40f1820b1fca4834aa8889711321d7c9a782c39f56316c2bf8c4c84171934263924d07363fe2003c64d000e1c1c34740078416001c26b864d05861d5439e870b06c60d9cc5742c38586566439c84d309aa135c13c864d2d0a4c6c3aa87390e7e1c2c29c85352dd20cf47f2888115123dfa19ec33d179a0e8a105c64d04161d5215ec0892a29082e26a8739000e4cac35082ab09a6193415e98d303e2135c2958d5d0416484c92c911f0e7e193429c853503c64c7c263805f096e334c4408e8b151225526aec0070556193415e84d331a6135439c8ca101024d8499586a10e7e14e429a96e928be357406b857c99a7351425b8d051eea43747e092b314424b049bd878b1c823a02588c1810306393a3fac5f50bfa17ec72f82ae800f14d432684c7000d002e3fa8cd319fd001e39e84d70c9a2c449168007052e0a7c14692c306d1001e32687550a56134c9fd8cb5245a38fc19c853903c64c7c39e87390e7e0f0426a84d704f2143c25b800724261a841488e7b1512002c74591610b7646ac92191ae9cf732d465d920d0e52225c44c884f0ebe3eac62d96950c4e) (ReplayFast.packedGroup 6 0x11a433d538b88d25dc29c4c46d08d219fa70ec00508a6111c70e535f8b4a6122501c47714054a1635f86a9289a0e0ca1051f3840230528dfd2d12ec539f668183e49cf70ff418c4d07861e0c440454d0386260c540454cfd8c26129c6734cf98e3a1fdc3e3cc4d14f6316c5c08bbf169e31d423887c697c34a14854487d8e3a1b1c43e92ba910f31145d2888718292c7e1c8808a962f0fb45fa485190a22e922d9cb17094e2c7a16ec64d1cf60b742ad998b2b32148c8df8be10ab2156c3268755158e14fcb9d85b31b452f8600284190c9a1d4cb9d99ef17c12bce00284192c9e36847118d151b125cfc6b947bf86d20f92292c54915e514866838cfd19f234043df8d0289bb5a2c63f43a7809e0e9a184c94507c50b762978e7b0a42149429983090a6613fc2808e7b2b321934291875505ba143c6aa80bb1dc239f426e99608613013c0d796a50611441e91a83e08613498c1849016995347cc88384ab19510b763268e7b08d2544a168c2d105ba1802563c5590ab61934563973a9cf739ec29981e2a3e712cc8834fe7a3e60afc1628f129f471e5443b4f05895a45ba217c449085d3bfe7d28eb1030e4202398c7311f1d3bb683d8eaf030e3e8a76cced91dda069c0d48ede9ddb3bcc0d58fca9db33cc481381a5210139ee291864d0eaa39ecaa08ed91e0a39ec29984d70c9a11b4ae0852f1dd93b662808d549cf714042998fe709ae14bc2748eff1dc239ec76c535b84b65c628fcc9f333ce47e29a1c413088e10c298dc449256949f6121910c831b06347c7504383ea2f9a1a9c25505460d4a7e1c877026a04447a94eff895a4a1a776cee103be289276cc4b7206243b49a190829b33366477f8fdb034a410a6cccd991dda067c7e14d998336066476c4bcd9b3206047e5906d1de62f3482c4f059e0a3f9e326852f098d3c162808fe7032e135c29285210a4649f46428f0523c64c6ca7e8a32a637135c64281970a4a14848f19313a6b60c827f3c50109ae148cc6f931326363f9c7fc53138a46637c78284d7190a149429083211a7e061c8f181e326254d6e0c38d3ea4fb148cc6f442d90ee10b43cb4fe79466321493e80ef1fcd49f678284e9262649f29a7c14903ad4d0e0a49321822206fc09a48d182222342428cce5188a2f644288cdca63703f4c1f53138a02187a7a8c0ed1ea126f60dc89bc81731a6405c4a19829e2862985c3eb31d136be0798dae966718f4599457780a615da458c115116123460a488d0a607181cc6b48c7847e231a962c1472a75377e2fd8ddea45f051c917521f82c6487a7a7c14f1e9d385612a8e14a58708d4bcd4a1784a6285a03bc46900ed0e26be88388a22b00e4c2d47378c5a1cda031c6a900c5441e66084a9196516f6883823d222915462de855107de30ca960c267066d4ac608284cea55f4594803837122ad16262c98588a51319343a950bb8e522a122cad0bb0b2901ee03d8406a50b39e41409090a503000cafe527d90ee1e443d5924aa4d342c478380e5001927c604989f0a4cb0b047484e8f85923a3a846c6b30e214016076900481731a7c05c508ba11a422c11f90a4a4870a8c9118081042113ee93d927d09f5171e40685c724550c2e2fa85f905d90c26185830901152cbe3039850895b2cbc256523784a2484a916d5530ca948a653a84b314f5484e72e8216a41f00a405851f7820a65fa8dfc46d24d146de80690b0a35f003c742518187c60f841518368a1bb039c0798f1c9d0b46047424cfb99f6224a739c0eb1ce5132e26590c89f573eac0b692449f5749149d7836a9ca34d6c7288fab1ec538ce86e8e329ccf12a453b4e4d9c9a3d7c73390449c9b46bc73381831c9946be9588f70a357095cafb518787920f345ab5181a06245241b99188a2ab524c8644e199c32180289ac9a106d544c607180e91c751fd62fe85f5055e1fd4b77418d831a3a72006d0b11e0e44647f1800d21452a265448e26a23f02041ca5119a17a3f8c1b990a2a21707cc1144eef8302063c83a420b841644c2588ceef22e928ce7fc8d3f1622060451950ff8d2e1a7c4cd45498a92671a87cd9c91a3d43760779236a06b35545124f61830e06247564e6b9ec2064c7354fab831a39b2782d035200e193c8184eefa25a160c8b54ed59daa483a76dc37929ce0aba742d16f229246248188e851e713b461b9837522a13a16072814b0019351e1ba83732309258e8138fff06de404235cc6b912c6066c93249639dde066476d4869807a00ec88c44ad9a8e31321a7cf05209206947f0407b92c60cdc0fb82ee801f3ce484181a52061001e003850f0c9a003c87c853909ae502c03d853521fe2a24a08928680f7502c179864d21f201ec003850f0496550405880272fda14d46aa90fe835f0b6c931400f8a72003c2d0807b0a1e135c29a81af150a29ec9448a76835f193426381e3000e092ca6594111aaa3b840ef400f800e1b4c35987110a5614a403d850f0c9a06bca898ed109ae134c29c88690496003ca088535151212b2007c34f001d01e607f8078835f1934ab6850f000e01ec35984d70a72134c369871118365044350834f03e206ba30fcff91a7e066494388810c9e40d20d7cc1b03c614d474287450c3e532c6aa8ee103be06ba30fc1e30c9a092c15581af0c3e35541708600869f47c4bd4834f04a64f5a742c1e31f56))) (q (ReplayFast.packedGroup 6 0xf346708cbf1962618c30491fe9ecb26bc3944f3198fa39261e68c269c03590468197f29b8f38046e38e7903023922745c3e107c60cbc10483689c7f19fccbd92a9055e50b4b964d3f8bf61c02698c7010baa53a261bc6b30a561d7436a904329e52f5661b885927722f52691d0c91dde33d626b8fa0981749ecacb86c91815221e4438ce4864334fc7fc8183064107d6a8394fd2b325dec0fa870d0e1619fc63c84d7190a29ea491ccf50d3e248a67ac945269507d60de81f4967f1a445eb44bb808e12ea54aceb122ca03ac10b48ed81ca3a2a3fad261278d1f3e35d92450dfb1a7438841f5aef607d22bed23b22b10e068378f9b030e3a9210bd165204e3cc48c28e8b228907d69b082f301be01bc04094fd2b3207d40dd81b702d6065c29c8537042e3d9437a857d070217249a4931f09a6105c71f86fd045e2de43e78f8527620cc44c447cfa27645648bb90131d163c9a37ec05b255515f6a7e959909ae23b4161c4ad18f1085e35982c30de21d44a39947507764b7c04d8a3f09ae134c6a0899b2662085c2be8b3f19f2348a161d08d0cfe1a7436a931f09ae0ee44769245152a30d47c28d311dfd07d6bbd959903760b0c0db936129fa020417984d709aa0bac02986fd13360bac0fa87f524c21f3a3fac1f50eae0f8a37ec69d0daa5f7c72283e0858714e4acc81bb036e05ac26b87f526c23d94425874f0de201bc07e87510dfa43fc269947326620b0cc3890169747181ca1347f589ae14e4acc81bb036e14dc9b094fd00de0bcc26984d519ea42344cd8ba30b924c7c20b87f50666320c91c47f587c60f84aef83310fe92e8e53d8eff32c212b45d18ce299eb1a7436a931f082e29ec67a931396f23bfa7f9cff3016932169898c84a9af4cd499c901693cf27ec4fa8981140a279c4c28946a9ab38c4bfe51f581c247d20eed03321e242148d9918b06e20772a68cf4f24423dcaa67c239048644b2476c8ed2311533689880e11e0d489e01b82430506489aa45c4ad2915530e35d988aa427145c2888c6e9d7f3afc7b64d5788c25ae46ab4c8384ea026a10bd21306be085a5efcbdf190664e46494b3f967e4562887d32b06ae0aaa59fcea522ee47f47cd8b3f221d447ea578bd3223e1342982c253041d3f16043807f099d3dfe12c87149ea73f147bf49cd9aee06a468f49b3939a144c4d94ebf9d7e06a47a95047afea65422d9d3050b653f1e7e3904721a2069c7ef4de39bc6412a7d6ce830a8a3ad2476ceb522de3eb48d188ed2105489e079922709664bf2a60c25524254d5e34b869b0e2948ee9ab910f24763a92781c1ef33113bc677890d11de2411c0d48f02a97702440498e3aa8d319b4330976a9227024c0d4893091db244ca3488eca44f03cc1219226a963041490b45518aa227cc58754ab8c765becaec54a581d6039471b5499829a054c7a454938cd61d42a48c2d1081551ee3a788bd0ea150ee11b95be935f181ca1d4673820e19cc4d754798e061bdc35054759e8a5532a39c5f90bfa19eaa38c10f2eae6052890d121053200a4bd7546fa0963c1c0d490d4a8af1bcc37f815f2df1408629b97949f8b3f140ce819920413f1683d81a11f89514e33a87508867043cbab8432a64f066c993543983360664769541f93e2563cb6641dda066077475b507d894203e4335995a81870dc40614fc7a83e3f1a778cef120fa066c7974ef1833a068c77843d198fa50e41e85451997e30545d2898519b9513e2e186dea89732f4397543998fa0f4c1ea8b40947f28fc1e4c3c907aa0f345a443c996ca0f246224c378c1a611a57dcc37196608046034a6794ce31ea51fcab32ebe28fa165c2cb188e2bec1fc8bf0a86f0f3415d542d8102084a1e8ca5507a228fa91bd8af246d42b614c9236a1270534849509f84a262bccc49247063607bcbde509382b23f4a807c03d0076424a78dcf1b215a3c0c85c8fdf1d16427a51ac1550292403a511ca4b144628d2a10c6491d0d1bee37d86ef0d41506604198eca38f11348e34f1ba83203bc0718f1aa83342b40728f0297c7038c5f1530782b24c1aa08c14b1fbd30366068732946b28d41fa8a6c8af315e4ad44227844e0bbaa05c72f257618c43198b96a80f093488554058d4a515aa01c5f905dd500636486cb18152cf6a4b949916794ff66548ce2a7eb0fb453253d18c1a1a028c3cc7d14f60f4c5df4b1f87262c7a1e7c8cd150a2d5c1e78bc887970f2c8c38b4707aa30c21e5ca6f14760f2c54253cdb0460d929e5d5452bf14f264d8870e9a17090468553c596ee55645c553bb84ce00ca9d9d46727494ec663e8b4f07aa29ea993c0e3264d49969328c7a9f0b31f461383c7177d28be7c28c44945b28b451885a5145d4e8e32e93a29b63001443889331b61377e2ff85f70ab6157c1189215311a377a932cbf9050e309a8f9cc47050e305a48dcaed12362bda7c2d1f319c929c66718c430402304a533cab514ce08045384e319f0a499415f82c51c6149969328e369f0b3b040c38ee39f0a0afc1628ee29f0b3ba416090549d833b047c282c11d8d4ebe31b93ae967f0d041408b3e99eb04641998cf5077d4ebe9c49918918717ec2fb88c30ced21ee43d8bd8a75718e4bed53a38cd218021e1c2af04d64422130c733114247ac3ad93a30786179c1308b4087872f641e18b64a7476264622538d88da) (q (ReplayFast.packedGroup 6 0xf2613083e7079a034c0fa9401079231ec10086a515f6184c9ed86310a6e30221e4d40107ce0f34359868c84c30f2435d9401079a098426e87df18f61b7c3a786a51c1a4b1cbdb47df89ba09841e480d328020f3430686892f6a1f7c4f2806d0b9e4cc41f192152456465489d918f0b061ca46088e71111d1f7e3558c7484c30f2435d940104c20f3406981f50ab613743ef8c7b0e9e1a948cb97b707c60c8cc5f942f0b221a823efc6bb28020f34346c75d0b921b5410c871506fa2fe419597c11a35184636a855b0d764d2429b835127a6139a1e4d401079a13741e4958d30965eda306d58d17f10f263568bbe84c30f34069940116f209841e48c7b04022dcc15d861315f50f261e683c90c1a2dcc5d0958d0c561aac3fe8b9f13ca2cea306c3cd05765324309832b180d0f263ae94e700da2e0415d94c90c1a303a130c261064e0cac5d74261a9925edc3568b6c81a731fc06983e704c2310c61f8999188a189430386c924f22294450884f0eb61f7c5db956727de0f041e48c410bd24fec106826704d610844c8913484c331f463c83cd01a60f9c5d18c0a81a7098406991f318f509860698c7b14e2034c63d8261188a12be352868d30fd09860698c7b145e18940698c7b0c0e0f34bad40d381a633346238ce519c60f341308cdf19ca14dc6608cb30856559c95e855484c3034c6238ce5079a338c30381f50daa12bc5338cd910b2225c4479207182e4d345d3864304c112be0698ce317b633943038c47182e12bc5d38643079a42dc44b86d504c314dc660857f1965034e0698c43187e4a0c450875b1e62559c62240d390f6034c6708c8b079a32bc95d40d390f63324312872f114247ac4a38ccb19ba034c60a988f16ca14dc65f89df0b42168cc6740d390f6251c66e8ccb1992189439788a5109e4b2c9978f8517b221440698cd70d6218442d08c1507da098429b8a11197e4f4c443461193be14dc65f40d38b46643c30286110ca632fc5b282f701a6631a4a3ccc9167d221e2158751235921ee0fa887b188630fc622928311421d6c3ef8bb714ce4fbc620487b83ea21ec6708c13079a563435686ab17ae299c66a487ba8021b540fa86250e5e229443d8a671766305466b83ed0656181429b8cbf128e221c7fc8ba4928f190c4a34bb3a8022cfe312872f11421d6c1e6956694cf1aec36a85c513cf1d44387487ba802189439788a10eb647ac45286d51f0a2cfc60a8bb307da5ed443d85370c8632fc4a3c57f196118a63568e0a83eb14e40fa8a7a841718dc36f41f5841607d4314874f1eca348a314c20b0c5202ec0fa874f09ae3942314c20b05e614dcb968629057a07d426b874f2712394426a84d3118602d4151995918324eba3fbc26f31511f1e30c98731832195c70c4629841631ec3148ab515622acc31286070f8e1cd4bad47c78c52082c5334735a30e5fdc9d8462983ea082c63d82f30e9614dccbf84d703be618c9fe86a5135e1afc391888f23b6512a105c53914f631fc10589470e6a279c269933109ae14a429581f50a6e1f1c125800b078250041f2832d128a5f7ca7987010df21fdc1b48d0533120ccc1f3927911421d6c5ea86289a0b1fdc12583c132f6405c1f3927911421d6c63e8bd590b231d23e3c71d03ea51dcbd597f3016619fc01480270e1a650409f81c707fa1fdc3e3832d06d1279e26b820b128e1cd40fa86f113ce092c0058d5c93cf14dc37887070e16134c99884d70e3a5eac05a97f3010251ccc1783fd0fee1f1c90d894488eb4dac31d861b2c823804aa7989e841714dc10586b30a5214ac4a382692fee1cd40fa84d709a64cc423a953930520ef41258c3713ce1a74ade8079322e19fc2ea821288eb1cd42699331128e5fdc26b853704161acc294852b04d250048c3861b03ea11d4682800b24824a9431089e71cfa0abc698861b0cfe38fc252833307ce49e445288a110521d6c5ea8ccb197e33748ec8cb09a0b02ecade95410cfa19fc2fd86f51c91082e4a394012fee461c39a861b03ea14dc2699331041660a4a2f99773122490445086370eb62f54314d4511995082e26984d70de21c1c38586b30a5214ac134861b04f219347e48d05001649049a493a3254a551432f8637096e39348a08d4504164c7c93b862900be4bf27e4c0bb2b7a5504aa685fb1c93441c7e44d3fac9a365267ccfa12192060483a4cc98d921b1c66449478a5214dc39a81f509a6135c998894707920f8c691824b0e161c1caa095bd016a5fcc0599473010200ac0148e5d2dee22f467c8a018c7a520a4a3c4d709a614a429585370e6a07d430d894714023924b2095bd1a06564c33f931f1362105c69f4e4980165f1c20393129a7f0c5403795bd015a5f6c33f89a11a7d28067c283e11a45251e29b873509a64cc426b86b30a5214ac0fa87070de248e4b968e4906260c3468192f91402251c4cc860d286d3926aa6863d1c9148e630d83151c9218f4be3867b0202002a724d239080e392291cd5412b7a55342fd93ca979b484463c400d979a00328ffd3692161410e34e95449c932de46e347358a6e392439a8f65a762461cbfb8f308e6b14dc65e83e70e6a22843ad8f6518f939267248c7d20860f04a2f93b0a087410c6334e4998ce31f472490438d92512c657c8a10eb63d9259fd567167e32ba7fcc8a51142207c8f598ab0316) (ReplayFast.packedGroup 6 0x305460891d108a646ea62ecd570b261d325d9cbb320712f665d38bd8988b3114874845121b1311622a844f21b5305622a8c149433511492f82ea82a3286470b815097af2f5c8624c43807200ec7bd4c4182ae424a5e6d0c5179a41ca61bc0870259307683d818b1d5d30666118c61050e2fd20a8c1512171305e69082ae82a305440aa8f72982b113c22b91c09827304c8b882372295304e11d82452251304622884592379303e2289198981701240238ed2981342fc83781811f35301e601984917f52f9e5f38f6b02a643125f9c455089e466a5f3c157029e3e7a5ecd02921852f5ec2b907297ab49d47e94bcfacde36525e6c1831d552f2e75490710306430a5e4cf59030a3da25e1d03d0a8a41ca5ddcf27202623b489d4bb9858a3c325dad0711f3a061c7544bb383123d9a5d7c24d24c122d62a288b4975747e41c04ba7974e06140c78f5e974f41140c48f708587522c1614ba5a0d23e440c090b297333b140c08ee696f3100444e4b73a2463c525b2c11d02c6495c33e4b579f3241b40c38ea296772cec83a4b418102333a59dcf611f412c5eb5d92f094e318f4bf34a1b80de2f0a43dd80124ad21ce5e992f08fbf49cc2f288728d5f1abc64f84b319711abe2558caa8b5716acaab927f260518b635993d4864b14e41928bbd064a2f2429b80d3064a2f2c5dd8bb92706184c45288a1114e207c3ad875f2402516c0c891fa8aff0fc48df98aa87ef129ccb143c9993230c41438c02864b0c9429b83ab079231646388c6f14e221421e4c325075614dc06983c918c632649c186a90a26228c41f8c1d18050f263569423112a223c41f91db270631842898c1d17e90f1630b8b56864b14dc069832510f60f141e488a5114220a43ad942318c6323c4418c5487934aec9c18c5c878b21ec6328c9d1922508c44b88291106315a192c3f7078a0c946398c71184a1ab43ef43258a6e0c9432183f701a60f242bf8c630c624e0c4528c5510521b541309583143632522bfc6c92846223c8ed93830e662c5c61143c9864a0fdc0698c9d0d5a508c44b86b30a6e319436a864318ae4cec130850f0792325a1fbc32507fa09bc29b80d32fbe0eec1fb86990d3a60bc1e0887b0c1a15fc3168b99175518b6356942314c6223cbac8c5e8aff1d446328c9d1922325c356862d09566404a2c910087ef1b5432183fd04de1abc1dd982f24821834a4584c705521d44cb08de50afd0c9619283f710f731cc6388c6b2af6508a1fbc53701a6221c1fb8b3b2846225c44792cb23b6502c6328c05171a1f7464843f787ee3034450875b2846318c43d8b8a87ef319464e8c91284610ac5d343258a6e034c19283e1078a101c8fc8ba5232d0c9636a853701a62d045d28b7307a6508c1928897111e0f9c414884f23b660c4199869917ce1d741fb891116c90fde38d8c65171a325c2638ca90c0e0fdc8f28e250ec52dce6318c9d171618c438e9383114a20a442785cd16f2522c2638c55192a479471284710c122192192c71b0d5a508c44a888f174e476c21288bd0b3a2dcc6328325192e13acc804ba5968251ec2128bab2846225c447882923b62e9436493830e5e18cc5be4bab98c632743189383114a20a4ac18c54974f225c447882923b651745d2cc65171a18d4ac18c56968331cc638948516812cee59d8c9c90a7144c4294b7ba10a3ebc8784b3da92e2cf45da420184022dea18ec6330639231630c88c4945f52045174ba3878a2ed41e68bc896f31acc61b85b696eb02cc8f380b487ef315c1fb8bf296e71b2493d8b6496db00c421f4437886e00ca5b2cbff25322e1a5a0cbf725322dfa192cc050da22f2c1928c88967f1ab45e34b3b97160fdc6014afb8d4a555a538c3d31779299e3098c52945f02cc05a9477004e01fc7464a118c860bc24efc2f916fd21f62ab887c93334324756818320e9089e136822692ef1aec4bb4991b0420aba4bbcb1f0e2525660af95448fc30caca0987e106f5251e5d89980910f1b243668c9090f7300c4c28c8e84032dd41008baa90a363ec3e5946a8d631ac438747dfab1a2fda39bc20d32d91cd673897b532950aee1e6860724f60aec346c8a10eb64fb2308c6b730e50466094811881a714e406945ef8d3a1c4a069c0d314f50f46a57871681a731fc1e880d32fee4ec429b8c7d18ce313462d988728b5137635792a487a30f44069940107ca60a48c38537312222843ad84dd290e31f21e8c0d307a2461c3068537280217ba306c6af2f8d17bec4888a10eb631f4a2d9423179d13765b2942316810f4663c80d30bde0f4419697df0a6e1d4418c8bcd098e3c121e8d4010a6e17bc1e884dc8bdf034c39a85372fee500426e457f8d661c4c387825b32d225ac9a88169038e550472844dd997a31f45df89af2ec1124636a864304c318242bf41f588561cda069cc2704c2339466580d303ea28bc60a8c7b07da18342f784dd19ba4a4c45288a110524b2c8f5988f16ca14dc1868ce50c5618f42488cca8bdf18f45178c7b0d6630541958ce507da332c36481f51f0a0f244ac85ef19ba4b5c939862b0ffa2d941868537092332fc2488977016e0864c59460d982a0cac67286c9174a3cc4a64426184c231fa26ec6b3117a172436a86110e290f2645e85c90daa1c549868537295e10ea130c3c904c233241f383cd0c1a1a24bda986f3295)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3942577caf50a262bba06ec0dd11fa43f406a484d864a21340f18c0f8e9e361a5ebccc9316921363a7884c967b2ba4585838315d92cde0a581591fbd2cd694b854283432cd40d381a120752cd67e9819d1f752cbe6468f751fa12ca67eb8e5903063efa571d93f20d525c69c691dc909b05cc19281e315c625c45948543072e398466b8e51086a135c0ee84e925360ccc1f2983104d24904189869d2b3618dc930850d1c2e496c4264b2982e64a741f2497182e62b8c199832503c639448ff929b086a2ca49528f0d12e12ca631d929721fa09bc449897192e2172c58ccfe715b92b8e192929b02e60ec44bd860095af2cac596885116310c765718b3715ae0c7459a4b159a363aa4476905903063a4a575c49b27092b562ac855b0bae1d4c5ef8e2c922758cc67f8d950326350a3e3c7f70cd6180226ac10524610f765948b2b165e2cb20b9c32503c605cc59e83dd09aa2f3c5ba8d3e89ab05cc26a83dd064a078c3e3875516ea33e23e3c64d09aa05cca3b83dd167a0c940f18b7517323d64bd580b501665fcc02394b70a622f64040962700522ecc1798151041e3a8c5eb8c4308aa33e4c538caf1811135619281e302e60f7426a87551b0d13560b983dd064a078c12584d7179a10d459e8d87314e1d3c29a873909be138c27086a1272a0214b5d87c727ae13545e544df9e363cbc97f8fd489ab2c0c2a29837211e2bac56a81fd16290d261a490b48697378c842434986e6426a153c26b252d05ce1f0832503c62e8c15384e90a621d3c7ac8d87219241d469191a5023610d4aa08157241a0db47f29439203e302c79586ad0e4e0c9c0b980a101c622541a584e10f2e1f6c8ce969d047e0d22153c3e117460c940f182a70abe156c2fb85590bfe17ecb428d3f1afe3654ab895411cfe10d426b9439004e2ee4109812d055a021cced90e533fa336a153c3e109aa0a9c21a84df12261d5439e87390c361a8492892c10c01244e29a83e11746244c4cc84c70586468a4ccc61b0c725e1408095de92270f845d1832503c6266226fcba3064a078c3a785431332407c8648dfb1bfe41d469184832a8248341b68fe5234a3cac3568727064e52f444a84f327c50a9e26a83e117460c940f1824b1eb255045cc8cf90eaa629c39e87390c9a186c60496d732b232b415394c700fe589c1798bb317b25be4751891317862b9c58144d589c60f845d1832503c6092caa084d509be2e645f38bd7008e3d6467c8755314e1cf4326861b1812656465682a71e82037cb138bb31886303c7518cae9eb31d3c67c4d47a28a351c8134e7d9c16174473e4e3f8cbe1a3a706d26f216533e667c8e3f1c1a3dda5cccb991df13d5e08084c709325e127a7d0d51f4a06048404f41900e5e1a798cfbd033e3b9a797c1a1033a3ef278dd0bf202606648374ce7839e181c6734f0d81ba479c06d4f0585e65cb2777c67f2a3a19f270dc44708a2386a6c1d0f71b06150a75ccc8519261b9475c9087030e3ec2762c49925613ade2c885d69d6b1d2c7284bb39d6a2ecc0c2818f1ead3ad685397271f113abe22b845523993aa677981831c7528d66208a35282242e2751c243047a441274dc1cf21d517c6014802d0be202c274ccee1165139fe04080852be1258630d896104ca620a16ec2dd000d39ae08195109cd33ae48798183210d2f365e68e7f032206147344d879cd62662482cd9f1b0e060c6894877a0963f8c783890510ed35266a48d91030235ea65fd20f0ead3126b378c489773009c9cd8cbe96e72ee45b94e8db2f661c273ed0e11eee3c1c7f193c3085a439a73ac0e51f5132768358f93031245da5e4cc9d07552e965e48ba49ce300e401e8fa69cdb0dd489c4e6b9cd662b48254e6b830a06447364e61a17a41b40c18ea29cb755040e384070c7a50bcc4e97da97133f9c5c44e4f85d647e2726c4e1233939269b190bc99bb3374897901306e644ea54bd73b33362a5a71fceef0312412a70cd1a31d6a062c8414e179f5a060c6f1484da17a3f8c82590d5188a43b486f8e832146044401e80ed04722132706c1851ec521de7f188771eed21360a5884c9aaf355c8b74a1980b62862705c5451f5e4212700cd971bd349a48d785451e7645cc81988ed229937968118f2f2306450c47691629abb3f9c8b2912d05923c726abd16b1e3a45a489590668b97172c1144d318bf24d12690ce371d2239644768ea08b97172c1184d1b9f96060c72d4d05889611448dc4ce5a10a060c75b400d9daa35148db800d03bd338e38591aa99c303fcbc24cdf9cd606240c58e4e99bb44bc1b8836f1fe933662c999c4975b4f04c068230840308045d64cd798f658145df4c0f97e6303a667c275221133266678cc91ce933562a290be84435aec1109394999f06140c88e60999b18f4afd4bc99792063cbfc4ccba3f22eea664c18b207524e697e80391d8224e25dcc2bf17712eee8bb8bbb22b1330689d915905823c9a65fc8072dad32f674c9061030642aa65cc54520c6060c74d41d39882074c78d4cb18c9a435c97e8d91274530567a78c14995f0b1498e43258a660c92655c2c3176904e60a58138993f0a546f44b5596aa324a5c4cb71317a2e2250cc26514320aba64ec6bf322504e61b8813899130a744308f7f272121361b8884c98c301243d587af0f224a043b44c15a44253440a68f409823) (q (ReplayFast.packedGroup 6 0x85e576930b15ed082e105888904420aa414a820b0a7226640b985310c021d143a0863f298616f2105c221052a0aa414e817307b6082c0f180fd30aa212c0cb81b7037606f40f481631d161d5c30082eb08163a1486e91f9042d102e24c96ba841705cc110829505520f6c205820b06aa05cc35d85330a6e180435084ff116e1544b1a44ff8c0214cc2e5420b881605cc110829505521aec29985370c0213fc1a686a104163d5c16181de8b97101c2a8c6430dbd13fe205853301a614dc0b98221052a0aa414e83db078213fc7a791f907563064be392fb1eae21440ef84ab192513fe29980d30c0214dc0cb81c3038a101c6a28e5b0c860b947ab8e8524d2003498f8e0a881705cc110829505520f6c1e0840b06aa05cc35d94332a821a846aa86bd09fe14bc2a844ff966a150cc0584fe881705cc11083db07825504205852f08123d3c58a8551961e2bfc58588511619102e0b98221052a0aa41ed85433016102c2a88f4e8443088444485cb044205cc35d8e5106aa1a843a0868e8b970884444822102e61aec728835530ba1a8491295b10e86037429c85bd85be2c245858b0d16062c1c4298b0081bb18e430d93ab2f8e1804133826b0b9603742a08307af16071a06ec0dd15ce2c648ff422184420c1c2de925702c621322dec307051a0a7c14b822102e60f6c1e085bd25da21c42f086dc90e31784a198e6109ae1384a4881dd05be31041ee834b1f5a385c7f1909721aa31148768049022208fca95879101851786a8984c7301653da2dec2211d690c1e110817307b60c1c0f19505109606dc0dd81bd00b221349768361023a058c0f480df0a6e135c19c84e127f6178454b8eb1236646c48c29165222e46a42de91b508ee05644384a978586420c8c4916f138a40c2426c1e30643541429b92b105866582183c17304420f6c1e08eb506aa0d8418383211d6a1b7629980d30a6e135c16190ed1c2e474a190ceb5286605cc35d86a10d7a13fc13282af0bea187420482df05da2c2475b8320860f0c1c75a44ffa866102c16f8b09161e2bdc56e8b0d07e20aea183c4c70a6e14bc24d94331aaa2c045878b0912222c32110c17307b6088418683072cc205cc11083db061a13fc18383550d7614cc350820b0d1d17c64b390a289ff05cc1ed8221061a0c1c9768e6106aa0a34189861b0d76102ca1986a1166a1a3c16f84ff0dba196c0ee822f1cd21b941b78af4860f39440f181bd23f23bfa110c17304420c1c2f8861b02e61aec29b8b170a665f6c698867f2a0e18dc157971f09cd17c630d836122662d92183c2210c3605cc728835506c20abc74682671a6209ac23581730d7614dc270812931021a849fd808100de17742c791088443186c326817307b609e40f191ff1ca24bb41b08e61055e50ccbe38f5b04d6102c06e84d705be016471981dd160623bc58583071882145c9cf417382e6088434f85ff077a0f94110869f109a05cc14e82a30be22a5c39f9830952f21341108173053a0a8c2f8832503c61a6c94783972ce22a5c21a8549167a37b254bc84d044217c41cb8a970bf617dc33e867932fa201c29882bc8be30c940f185fb0bee2b543a7867d0cf2368cb06997d1fca39fcccd4221909a17c45ba884d0be25eac1e7822116520e5c19281e32a822e945cc8b3d19ae073c74d903d121a06a49bb873f217d17c6594832503c6088442681732a82517c134873f077a14c4c5085f096530c940f18221109a55043a78f59086a17c66aa8325072e2cf48bf906d030a42f2115d4cf221908864268173064a550411081e3165210d41f282a9053a17c473f853509c652d464f8c430c721cf41158ae71eae0b0c7424b29909a0f94154829d064a078c11081732a82481464f873d0e8a18fc199823116512c56a3781a3033a3bca110c74f07822134192954103c60f9415482211eae2c541cb8b8920da392485e9185033a135c6cb83dc97130c940f18b3d19ae073ca374b15909a0f9415482211eae0c940f183c12a822c5421a84d71cfe3554a5a83dd167a365a58ac32503c605cc42683e5055208847ab81df04d20b0cc05840c844321341f282a902e609a419281e30176550495292a9166a2c5419998310b961a6434e8397165210d426b89171aaa08840a28e0116052ca61cb91b71712392258ac32502e60f9442682a9254a103205cc69d01710f761ee8c7a909b213434f81730bfe0efcc53884d064a078c435cd171b46060c6c5484d864a21344358397167a1d540f18e6083a747fc7308b1503a649a21b7cb2906e20dbc72a8fb703063f3a594cb2906e63a4484d818320a9245e271939490d721343aa8917086a0c940f182df064a078c42695e51b0e245c0b9886b09c6310a435c917086a0c940f1884d09ae613c0b9884307ca09e46aa83e7081a0adc16d82e3072e47fc93e8e6118820eac66b8625039e52347418e39094a21ac22a80372b7d245e426832503c61d54728484d82e60c94426863903c60e5c48b8b3d195e2f5a48bc173109a245c39f98310d321ce419281e30c72332421a939515ce01fc6579046999305cc426832503c618e41258caf87ca4a6c9204917864a078c1cb8917167a3982621c7432469245e19281e3122e186c1f28d86922f310c0b9884d28da0c946578f0d11fa126c6988916995f310c21a832503c63552621c32503c6) (ReplayFast.packedGroup 6 0x17ec2fb86790cfa11ac21c85352b7910e6435800c861300340b9830906b61d3c190cda31ab606046c543098e9e003419089db07820c22190c00d0e9e0c8221bc5fb0bfe0714aaf43b18762364c0a58d5e876305240aa8d64864317ec2fb83c10cf219f44b799dd06132f240d885590ab635d46f68dcf06e630045fe8c0317f61a9431593d085cb1514b4881831a21082ea19836883f3677433e41ef83865f52084c10512b614f4249983f0a19003600681e30a6604220eec63d2741042600681e30a7204240b9836103de1d4c0b98339001a078c0de884b04166414a049507036e077406983c103f10426006820b03de0b94a40800d2a0a078c2a092b11096502410599052a0e06f40db81730eaa0ce496d85df02110b96006820b03de520400681e30ea60c82170c537058507be00681e31096082c0b981ef02060c5cc1383e283df00340f181bd041605cc35d81ef06aa047417082e50e721a82172c20b001a078c0de81ef023a1d3c170cd31202d07be00681e3037a082c0b981ef0a820b8439c830885c3212ca8292db162e0b820f7c74f001a082ca408173001a078c0db81bd109650240dd8a1b04160f8c80b832d03de65ea084c10903b90b8631c8eee83f30724a408537098e07e42de997283f307e42898b5b16c633f45af41f996ce2d8467e8b5c83bb421481991b3231627148b941099d722d5a052c40915ce246a006c00d02e602943a787391289029610583e280bb53b4962400d801a14cc006820b014a51dc0b986bb1ca20d543508173041651dc728835b0382071426b81dd18820d842708d271cc204a41aa80d3009e0ce41f190170dba5f7c13a81f91366484c24f84392d5e01742cb836e814b003429980a5041600340e18a2f2b623942052c00d038e082c052840107c502960068533001a034c0e38197041605cc19c83e307620ff4170835b06c2042405980bb016a5eac014808105e608a42708e850a6e251405282c2821305cc105800d038e0f8c1fe82e106c20d6c1d880d300b2065c73084d709c21264094812b0a6e25142e58d270dbe0b9471781091c2e39ec0e9909721be43cc9c9864d1a150b960b98339098e566c05242e19ca202ec05a94a312e101f621b8b0a801b01f4105817307c60cb4170800d286601f40b9820b07c613fca3b82e507ba0b7a27fc00d286605cc03e820b07c60cb46aa82e5016609d41df83dd8e862512172c00d286605cc1ad807d04160f8c19694650d76398426b8945244a1d0c80b855131ca0dba006c17304160f8c196807d001a0b8636d9454801b082c006814100fe02d4728400d80fa082c1f18173065a1aec72894772f5602cc05d80b50a6a48946aa802b01060204a51843d1c8a0032063c63b09365dac33e407d82e6082c1f1832d0d7601f491990e309d20ce4a2a95910a5e142417083dd06b60d8409484e109fe031ca3b97ab016602ec05a8d970052020424c822d1c01031e27f88f503f2031c2e541f987c6405c1998cce818f34146208d271cc223d41f183b1081a0b940d782e31eb607e402f9109018e163cc4084b71c2e1d9c84b91192d69163e73486e516150b9620683e71a0a349c6418059221207e416a82e51c663d6c30094610c06163a27fcd5505be613c0e79477035e10346208d051d06425ccba91ff05c603ac2f843dd9ca251dcbd580bb1aaa3b5443b42e187c60cb41e08c7b15ae355416f984f009e51dc17081af081a3944171835b06c204a427081f900be08ac6208e611a4e341488484d90dca031c25b98811cd101f60b986bb04160f8c19683dd09ae50cc350854300fa51dcbd580b3017609d41df86df081a19046c1859705dd0c7627f8c7a80fb0f740b986bb04160f8c19684d728660d6c35086bd078201f480b82df03ba09bc18e84379606144c580407d82e60f741b084e102521aec10583e3065a50cc350854300fa10da2c7cb0f280a2c3221bc1730d760cb435085431906355436f840d300a23d421b910880fb013c24f86df081a601403e44ff96262cb4595861328090f761058e512f5651dc0b986bb07c60cb435083c1016602ec05a802b004e09d476a91b700fe0bcc42888710276163c1228d551466475c27f83dc8ccf46c42a291b28b6716cc74c45ab8d4a16aa2c8c03d007621a480785452235017625b96b700ba422c65c8cbc844b01340248bd112aa151481541d38cb6199a084c09b0212074c02985910b2e442423782250115029636f80a50cfe365c2c884991bd101f603e91088e9b126c263458f8b1e1d32052d7ab0cb2398471991ff1a4e090c24c80591cd202942e5496392c60dc47364971af56065ca3b80b5016614cc29b8083010200ac014843b0452003245bcaef15e121de0ef923321c639f2438c1df00b201fc0b983390a860bcc09e84831aaa0f741a58e0b16f63ddc43b8511222921460b986bb166a0bcc2fa860110a2139a429c619248d214630c951f2bb219fa426c6bb20851d0628495b08dbb17f42fc9021038d1786bd3844108c251ca2e5cce521e107be35d8369133607bca2799408b7b1abc2898ca48b1f163c6c1455195e22bbc0ee44ff9926144c591449982aa2cda110c50112e1082e105874f1112082c3a787550c72327c105874f0eaa18e430d860102e6082c3a78739314e09941ed86bb0a7214c429a86a12986326c1aa8ae71b8e))) (q (ReplayFast.packedGroup 6 0x1a6c38988070bf617fc34f811b0252005409387490e7e32241df82f1333250cc2de4127813a046c403893928664d5c34b869b0e261d442e985d533fa14342a184a3002a049c973411b87821a5c34d89390e264d5c403811b0bfe1a7c2ad855d086a0f841df83e70e7e1d440d885d3032a228442492bb181a143421e849f0a4906563ad87a5032a3f94a11920c9273201c2ff85f702ca58ec49c886b06b60f949d282ae927324e438488072c7617fc2fb8b29164e5eac15686752ada514a593c80712721c245948b27064a04a400a8b2b165b14ccad84b2b8ab6157cad985ff0d3e0ef40e39845086e65dc3a880ff15ea02d2593c9390e12001420c964f0bfe1a7c4038b29077a58ec370803d0ab6157c5918b27025250ccad98015002e16bc4fc8549067a36546fb99a519d52c9e0028559086a2e8c6ca8d671b5666946fc8199164d2ca62fd869f0bee0d6c1f28bb9266a0a74a63873f2a9a1d4249cc80712722c4c4354939900e1a6c34b870f02ca2c64aed89390a66034a592ca3f1bf924e640381650d361a5c387893916330404b2088e492731a6c34b870f100e58ec589893901fe2c62591c5ff0d3e0ef46bb8d7f06da0f349064b19900e1a6c34b870f164a17fc34f83bd02ca17dcb2095412a9e128ca1985490b660cf46fa4b138d361a5c387825b32d11b7e34d869f0d2e078c0db86de95af17fc34f969b15ad2bd62fd85f731a12bc668e8d1f03023462577c5ff0d3e1cfc56bc3bf23012b560ac81571b252a5ecdc8dd0911b22341f24a2f86b20aba50bcd9f13fb05346af49f9809601246b149b38546285a3dfc69f0ab2157cca087be9333665418f49398bf617fc2fb867d055a665405a491b867a37dc6b389fd1be5230e69f964d1aee06246a14877847a08dc6d2486bacde2f3c67f818b1aed103e33e9994881701d403784d081bb05cc00680dd014a14e435d9433120e491434e85312985037606e8533014a56c445b40dd814a00340b986bb01ba50cc483894881bb003405280dd02e61aeca19890706c64914198813b00fe02d414c800d014a03740b986bb120e50cc5d28bb304864914198813b00fe02140439209121a05441b195410c9a656405880b50c7a18dc205925f005609e4106840f0bba3b547878423182224e206ed43304950296006817301ba0294438886a814b14e4052486b81ba029431c887710d6029406e8639123521ae052853102e6003405280dd2a82230c31c89990e7e2b9c19e9959010226ccc1980b300b600a4114886a9367186c9f28a71175a21aa4ccd7db016a0f2c179937718f6309c5fc8b0318fa2d3c35292c89187029431c83dd01b9029606e800d02e621c446180dd10ee18ec052863d12a925c614c957892ab58d4afc48c3814a14cc461491ba9466562461c0a501a60374aa081c7001a22dc26b84070c7a1d3c1ee93772fb60f2a45bc00d1eb121de07f9958814b03740068173014a21c619697f725c1029606e954101490f76080995881bb21c429c817307ba1a7400680dd049604ac438963917ae135c5e6863910ee4cdc33585310c025dacc7b8ae706de22da1eec00d02e621c435d88c281bb00340b980dd065a0ee41ee887091871a8439c8d8681bb21c400685390a6221dc12584d7179a03741e584df00f90376438800d10ee05cc125910f0e72037243bc00d0e7e361a438c00d181d21ae5dd8cdd16e62dc2434c0371cdd1f2e1ea86e58f96521a184cc7b13f216944fd400d86122da418486e502c6596c006830902e61b940f18a1b10a306ec9a34753b3de66745a846e5801a1564184869f0abe05cc3a998550dc91d4e34d869f0d761b7a372c3690546212c10846df83c6286c0dd899a86130034184843889ff0704a194309861200342ff869f02e613fccc586df053a02bc80b802703864eb45f483688dbf0034184800b02b6044cacf458f803217fc18a830d0c82675404d44ff861200342fd85ff0bee13fc2c786dd202e5eacc53867c8dbb006405686410dba1d3c29c85312fa91b762fd85f731e5190629b852f2fa9163e184800d0442201a27fc309001a17fc0b984ff00162fa480b42218bf617dc1104309801a0c2421cc5590ab61d545ef973a861305cc21c835b061200342ff858f04ae002c14e80ff07c60c5c1ff90168be30a74bd5458f887200342fd85590bee156c2c794a10cf5163e006843903f2629c2ff869f077e003421c817306b60d6418485fb0bfe17dc1f182af1e8214c429a8f0483f317ec2fb81f90cf110e600685ff0d3e10e4c5383bf02e6003434f858f33160da418483e3053a0c5418685390a6214d426b80db120a152403e458f801a05cc1848439314e17ec2ff869f0bee163c33d8d29077e16f22efc07500e664822dec5ff0bf60bb41f184ff0b2f3de429c85518bfe17ec17685508b1f0c2421c98a7001a17fc34f8173077e0f8c29c8499317e13fcb3885518a92085c6f08d691b8237544768d2a89ff17fc2fb82af06c2002a24cc55b0abe377c118849b318d10e624c8439001a1a6c2fd85f70cee230c23099e10a1a576c069808300ea09642af8309266e156c43a998b02e613fc14e83e328da0c5a27fc69b266e001420c84ff0a6a52e4a3680db105510e6006849917ba05cc34d8309266e14e42a8843907b65eaa2a8c3e3285e101227fc3e312ca101224cc00d0612) (q (ReplayFast.packedGroup 6 0x5e208dc195100e004c1f2833926ae2c843d48ad5078a1dc400586e1000a00f446992b30fde046c0bbc38f1b25046e46983c50b7d004e403819526ae2c843d48ad5078a1dc400585ff0bee09e41578b1902360ce4094801515ea004c6c689671a52363a009c3c5000a00f402387650f6a4acc3d1969113b2066c04981ff002605da08dc3c515aa201c0ca935716421ea458c86e10ab6157421a88751b3e357c024811b09d213c4b8a8d9a90eb10d41e2800b000a00f4b4896eb0f4b35bc2a28d708b7f001401e93108acb19c43a8440f9b1a67b4ceb8b50832b0654403963b0ab2103c2df933310ea1c242b28b310f4a2cf243ac807032a67fcb1d869b0d2e1c3c5ee800b081e16fc14093330f4b17fc34f89388b7f103c0b2835b274a2c722b2c2570cea5f92140c005007a37dc6bf88771a1236ac6e98dbf08a20a0402585be881f58ec2ff85f7298e009c54697ab2db24dd41568b2b28a5065620788072c76002c00285590aca1c2458c8b230f4a669499981952c6e0a144ec47a5878a58ec002803d0d3e156c2af835b14264cd41f28b1d002e1e9443a8279267e27e45934195a66600142ac81948acb002c20795db0aca17fc34f83bd100e58ec9998b13800a10645458a3f339915965898806881f1594403963b0016001420c8559081e1c24cf68a7c8acb103c38488072c76002c0028559163258dc4ec856514f927666da85451b65103e40395db0d361a5c387840f0b4258ec0b2800b0bfe1a7c2ac855b15662ab446a8aaf0d564f24558862316260ef44ec85ff0bee0ab45924b5b879e2cf25abc00508321a6c2ac869704a60d646504b3d800a15646848dab187237e259bc07500de132249ec93d138d2cb60328d9101d633fa58ec5ff0bee582c58e49918bfe1a7c2fb83bf1322405a595c7492ad92c9e3b2930101570014b3280ab1b092c8eb4b8cfe9633002c53d4af59a3e34cc2a28d3495e3001420c85f70abe094ca1e4aef8bfe1a7c2fb836b055a432a56ac0651b3a03cc6c84a9783865622546c1651631285e70d800493fb612453e49cbad121a7c9228a50935f04cc4d7823506ea36b24d7cdc52d7e372a4a3cd61046a358a49cc3bd0795246e6c682351b1d24161e2800b0dc2001401e876525de4c04710970b1a25230e999800508321564ce68dab151a294c0fe8a3c90ef36540ab8df6881f17ec2fb80ff081d1ea654b99b9047a36a23d2cd4d142d1dc656a8cc31b3d16f602680471a5d0f16002844f08a23882182ce2b1c4e37746ad815301e621dc9844033864a078a005c305078a002cbbd8032878b002c01995990bf617dc1e287070a4b078c33d84ff8a721d421e2c00b0066566434d85fb0d3e15642fb855b0d2e19f427f8325078a251c38843c58bf6002c2fb80332b3219f4291855b0aba4dc42af870d2b66306c1e244ff83c6002a251c7650f7a22ca005c305001501e60728d1e8017230c005855b0aba00cc291937100f211a4002803d298e5eacae095bd020202ec0108027011a025429584831362022c6a48af108ea38741198537008e03943858771076215244e544379ba635ec0c28d90867b001c6454079860a00cc291800b067a00ccaee832500f217ec34f85590bee157c46184370e160da41b382a3248619eca3b8211004e021409f98450ea110de46180790d3617ec2fb855b0abe1a5c33b871110c256cc51983c59c3e322a19ec0330016148c4618033067a1c2c03c8aef0a864d54b38947715ea1d4219ec0790a16002c34d869700f21c4401985fb0bee19dc3d4954126aa56242a485b280f300cc26b8078860b135c019407980661c1c38685fb0d3e15642fb855b00f20c945d8836933020d9c33e4079801600cc29580330e0e11b434d85fb0bee1a5cb20954100f24d5433e999501621ea401385b30ee21522019c033100e078c19281290bfe00cc0f181bb060a026c4038163307207a2182c0332cba201a172c005007a114456a9460832b36346ca8cff050a368208dc005007a51840ab89fc8067201c08d803300a2044c27f882a81934d5ccdb830512bd00ce49c9357006634a41d88017100e046c4358b210d2e1a6c38985ff0d3e17dc06483250672001448284510a6614e4069875105ca19c46c68d8f3396259a019c6970d3624e4389811b10d64d5c40385ff0d3e17dc01980c9b36e2f743a8873f29ad00ce49c811b0d2e1a6c389886b26ae201c2af855d032a1d2433885d30baa67f4446850d025204ac2a184a3009e022c0648032832b21ac00285f70762005c59083c1120a11442d085ff0d3e22bc3a8873f0a6a3814a6b901706720bdc13c8d29032a36344b38d8e832b0b949068c5b135e1ca444b884f302631e2093c005007a56fc99182432cd1046e34b869b12721c4c9ab9949100e1b842ff869f0ab2157c08d83bd024e0c941b2949d0252005459681c7308a34a421b41278bfe1a7c1de85a10ab22c8c093836503f606540b88c31309230a20cac33d334a2c0a093c005086a2e8c6ca8df71ace669422881110332246c23099fc82371a5c34d89390e264d5cca4811b12724d5c34b869b0e26201c1928539078204ac09485ff0ea2049c0288019038626c40569016824f1d4433881b1002a15642ad81c71a520f9c21b97f70a6614dc0698c0d114a228440f875b25c6318c1e28c548237027449c93570d2e) (ReplayFast.packedGroup 6 0x53f426b86de80af004c34d869700ae0414124950d0e29092600980571d12212c4af405780ae1a6c34b82490e2a6804009424980ae1a5c34d82490e261f5c009808724ad09660dd81b721fd09260099a0100af004c2fd85f700ae14949ba405780ae004c2ac855b109654142ed880702c659744d880f7268d015e02b801310962234b2e8ad680af0f14009800b0ab6157c4db8709276a35f402b833906b60d64ad9830480af004c0b4896a802b01c402b40138026135c00a407780ee091c11d8dbc80ef37ac11c8dcc803f15642ad8a5714b2297cae4999114b5005603b8015003e002c1b389ca82ef08fc9844077802a157c2ad95b304ae004c386816d0e16002c34d869702ee041c03b89ab049105de009870d0ab6157cad9801502da1a6c385869702ee0e9c2ae9355087a002c2fd85f70cee156c70f8a89157d09262ad8e1f11b505de2948012823700142ac8dfd1c5a345c1428db88033001420c855933de2ae200ac0130032001420c84d72d561c2c00f869f248a046c23484a50a1e002c2ac855f002a085499595c10e9204f612c81b0802b004c00c870b003e1a7c26b92450029046e00984d7002600643838005083217dc2fd867b15aa007c385800b0d3e15642ad855f0aba1a5c92285952d5614ac9b883d9042a084c124932b19e61a7c92280050832593cab881772a82009c09e9659000a00f408d413d832e04f42a443d980260064383870b003e1a7c92285f70bf619ec005968902ef294c52d8a552b9212cc71140198032135c00940c98ab22efc63e8c7526822d3a00cc0c900261a6c34b8711003211a42fb85fb0cf2007c2ff95c102ed0c0697e82e584fe0a0c68040c9803e004c34f870d248a578c064417785622bc405540198026148c2ad855d00264dc40bb869b0d2e0064388417780261c340bb42b5800a10642ac804d3306235a00fc01309ae007a140d8eb1a9d046e09692b4803f007c009811b0a4612941e0850f0016156412c81b1000e1d245588ab91592151c448885884b3156412c855b25762adc5578aa31586151c36486ab1081096645088a70eb61d7c2a38692832b0a8cbd5401f8d361a5c00f87110b42002c34f8559032a578c53e89371509065600f819483ff5eac23a95bc832b1a7c1b4800b3336294208dc01f0026002c34d869702361c44291819506ce07fc0038749000a10642ac8ab1157267b429c944083ff007c34f819506ce0da434d869702361c44009875100160f94294852b1196340a096c14f025906562fb85fb023619ec0098523001606540038a80832b1a6c34b801f02361c442fb85fb0cf61d42096c1551a95046e00f80130e0e04b408d4177819204b62fd85590bee156c1b382550cfa660208dc00b003e004c383811b0ab615742919371015a00146d18e271b72356c6c58ded047e22b4b5e411b803e004c38380c980161b8434d869f0d2e454c6ad8ded33364a9a055c5ff0bee0abc00284190ab21d4a00fc55b0aba004c29193710e1a1c2c5ab800b000a10642ac99ff1c3e67bc55b401980261c3438585fb0bee19dc005855b18362afccff8e1e802b5a240058a50802706549ab86970d361c4c00585ff0d3e17dc00983bd002a257c5ee9949049e09541588281032a1a7c9ab895f04aa0d9400590ca802b004c0ca93570b421a5c34d8713001600543eb8461003e00642f18b23000a0f140558d9d1aee366c04882b4815709e4591806501561ddc3ff968506724ccc0fd99a50ab227f41ec40ad8b7a1fa46794019803e06549ab86970d361c4c00a87d708c219c4cca88af04b2004c403800b0dc21a7c2ac855f293a0d9421a812d002e57d401389db243200646cf891b1b36357c27882e48033276400c823f046a36f200cc7710031007e0ca80150d2e1a6c38993570ce20bdc2d0800b0ab2156c5568aaf15621814311865333422aca00ac3c50bfe1a7c0098807032a1dc49ab800b0ab217dc2af8b19334a00541588b2332820d943d4801f1b3a364cce18d8d33ae36444859226803f0f14b48801f086a1e9200ac013163266940ca85ff0d3e0ef49ab800b0ab2157c00a994106ca432a00acb19032a004c56a88070ee24d5c00585ff0bee0ab4af18255067202b406480151b26090c6c84015abc65a44094801515ea4c9c0cd8093017e120c0eb82b732621eacccc877b1b8a36046e440c9847208dc6e840ad84f22b541e281950ee24d5c00586e1000a00f400c8d931b220e3c18087ef056e4accccc804b1b1d00661e28005007a5a44b7587a50032056c04a80ad131a2bd42de98788027201c0ca93570d2e1a6c38985ff0bee2c84009895f17ba652403982af07ca04a4064882a80271a5c34d81950e26201c9ab8b210ee2002c002803d0d3e0f1400982590ce21f5c2b285e32b8a32244cc846104f2519429c853107c21cfcbea8129002e579cafa8997011a046c59180ab0ee61e543b4891b128e5a440888199135d046e9ab85a10016001420c855915662ab45458905309208fcb034013832a201c9ab8b210ee2002c370800515aa1ea400983e50672046c094817716463d446ce8db31bce36146ec897d141d05de00588d311aa2414046899682370654403801307ca0ce49ab8b210f522b541e2877100161b84002803d28ee046c57a804725661fbc0bb83c5000a00f402392b30f465a440cd83e30742)))) (q (q (ReplayFast.packedGroup 6 0x1de441585e302160a02084c0051ab236842ca8e22819301e400599db010e495c2ad855900f2002cb3b80c933b6021c5ee99e10bae17fc34f95db077a0424bf9886b16250426aed83c5027a04244358a7a82131a7c2ac855f293a04241b2413d8016049e0b98a7a821315642af949d061a670413c800b256e0ce418240c980f2002cced808717ba156c2ac967733c2003492b95db14f502ae86588c280f3042403c811d0156032400585fb0bee19ec3aa40ab821201e408e80c9021201e426b85f70bf619e40058c1b192657acb1d985501550326084807900161f4a03cc10909ae065409e800b0bf617dc06481270eaa1dc4326867b198a285c03c81b12f562cb41ec8005007a15643d482b516620c0459e41b18bee17ec33d864d000a00f420c85ff0ab609e499582ad298e02542de8961036606c46c88d1f01ca32c20d9c55b046660642d741b180ca001401e95f30ed2374c6e88d7b1a4a1ebcaa440798bee17ec064800b027a065409387550cf6331450b864d0ee2042403c97ab10d501e6002803d04f24caca638095086e16f46eb92fd2be601e2093c0c9032a04f4084800b0bfe15642fb855b06fa58ec15681b1024e5eac5988b3d05ca2d440d98a47148a29049d493ee836717fc2fb82ad0ab2001420c8c48824f002c2fd85ff0d3e17dc33d874b0e7e0edc09395cd1bf258dc51f41b18bfe17dc156800508321564207412780165a3cb4987b88193002c0ca81b3078a04f408485ff0d3e15642af98a7076e06c43b8812732820f2c1b28d952cae0322093c13d032a002c3a798a703662b542ad85590bae168408485fb0bfe17dc13c932b055a1b740fd82552bce0e9c60382ed13f210dc0938cdd0bd63de40c290f883631a7c2ff83b715aa0f14005855b0ab2175c3268005007a154c2fb963b2db60ab423083cb1afa36546e98df310ee595c6d58df5082629ec63e8c75184e08f42b392eb276e4a2c98e4195827a042426b800b0bf617dc0d8800b0bf61a7c2ac85f70ab6175c326867d03f265f44b78cc5046609546798a1706ca05cc0ca413d8212135c2fb85fb021204f4109867b03fa002c2ff98a7042a405c0fe800b314e042409e800b0bfe1a7c2fb83bf07c20d8415794c70dba02540e384990aa1085600598a716522642109c1fd0212002c2ff98a70e9e405c0058213164204f42fd85ff0d3e17dc15786dd077e34a417685968427096ca5a41fd821204f4326800b001a17ec2fb831d0cfa07e459084d712de33143d48cf3142e06563b8831d0b42002c002803d0ab2156c5428a8314fe29f49f798491bba368c7158ded112e0194af9969d265e4c740fe87ef31920e2209ec00b001a084a084c807027a05ac005869b0bf617dc0ca938d25ee085433d8109270256f412c421580166484299940c832b0854403813d001615642ad85d70872065499580fd307e14e43a58d5b1b160c740c48dfc842b04f4403800b0bf617dc0068215271a1594bbd867a8acb002c4259920842b002c109c5590ab6175c3aa831c832b1a7c2ac855f0aca085209ec807032a04f400585fb0d3e15642fb855f0442194c9228755271a19ec383821504264cac36f82bc8ca7201c09e81950bf617dc0b68653271a1c1c578960b04a666d2383c5f70bf619ec2ff869f0ab20dac15697ab16b62cc2329c707044110e600585ff0d3e17dc1b582ad02e657346ed8df91b6e526c13f8a368443002c2fd85f7036319e421c4195827a201c005869f0ab2156c23699212db62ec412a8652827b201c0d887530016003434d85fb0d3e17dc34b813d0ee619ec11081952716266a3b9c31d0e0f002c3aa413d8016003418e88070a1e17ec2ff869f0bee0da41f282af0ee64e3433d84a52b7a1c1c29a813c8ee71a7c1b4800b0e96573416e95d114b51d4e005800d063a17ec2fb816d0e9e1d549c685310a590c7600585fb0bee19e4b1441b18016201c23699210ab2156cb6d85d70442093c12a82bd001a143c005855b0ab2175c2ff85f70f7e0abcaa085310a6614bc4b285490362288c5138a31063a278451447078bfe17dc15786df8a5e56f2349c8890e9d194eb44817314a1188e06d82170bc727340ce81a31a390c8600583212c5116fe12b800b0d361a7c34b94a7292a266a2cacd15140636222b2caf1248914960028e231ea2345223ac25729590f660fd83a7801615642ad8a7f150a29f49af8a82860b368c7158db91b9e01940ab8966850b002c2fd85f7117d092693181af061a405a02bc2572969004e1b98dcc8017002c50d80128017004c02b977b0015015e02b800b26ae257c04292f10025015e00992f300170924009959900ae09240098305001617fc34f85590bee157ca7e81e310960ac410883651186135c14243058026680438685fb0bee1c2c33b8c1b0bee004c00585ff0ab2157ca7e884b0562084400c424980261a5c34d82490e264d5c18295050fad0c1612486970d361c4c2ad80132a0a15649ab884b0bb61d24af381e3032e015c00585fb0bfe1a7c2fb8807077a06dc0dd8beb037a59744158ccb05620c12124c24900261c2402b85ff0ab217dca869a0103c603dc07e82b115e22cc459e828500ae002c2ff869f077a20ac182c12921950a1602b8013001617fc34f89bd076e2bba124c69b0d2e1c3c0099505136d015e02b82490025096634d82588493) (q (ReplayFast.packedGroup 6 0x4eea415cd3105dd206e1258a248d8b1f8c362480f8482444a403c6bb2f9d1ffe30d8474802718cc00947f5836649123f4c20906c91b163628c3c8faf16bc38947d385f22dda184c3e106120f8a0fac6cd03e91f1e53b8a79130a29fa3dfc471103e55ba3dcc6d70f531aec38980c7869a10e2002c005018d0a9e00282a687bb00141ee4659800a19620e9c00503a51e9600289168ef3001459a40a5800a02923bbc00510991dce0028e3e8ee300143e340dd800a03723a9c005252d1c1e0028ce08e03001464f46fb800a256236fc00527291b760028ff28d8300147e046b9800a51e2350c00528d11a7e002907c8d3700148104697800a515a1abc00506ad1a3e00294c28cfb001484f4579800a15e233bc0050df5194e0028cac8c4700149d14601800a4aa22ffc0052b3917ee00292368bef001488342d1800a0b422f8c0052df117be0028cfa8bd7001434745e3800a656a2efc0053065175e00295448523001414845bf800a26d2004c005001106d600281b48b7b001470745af800a241a152c0050549165e00288fc8b2b0014484458f800a24622bfc005101d159e00299588acb0014c5d455f800a4a922aec0053015156e00297c68ab3001494e42e7800a0b9a2a9c0052f291546002894486bf00141af4549800a550a293c0050e01149600288928a4300149a444a9800a481224cc00524a11226002923288eb0014920446f800a180221cc0050d4110de303982c88670f34617443187ea3012207cd2d14c90c76bfb831c87b3104c21843d388e224bc254881b1046123a1e2c5f90bfa19da09ed54102790ec601c87b2843b065c10e43a79c2a0da2143ca8314de0a1c532439b8c2a184c51e438b83f21cca1c4c4590a4d0d9e686929315310c8630c867a863b2b4c1ea8b0c861708dc11e90fa8613186c132830d2672511a182c16506ba4ada09ec13d15cd0c061718d5485cb102426f42b58c4a646cab342a1800a05949de9478851700144a29394850b394c7ee84771fb10a069478a4a84b3498c00296c084a31ae40d78f5283fb02d4bf9808103f9092612295be844f28644f94221879a30b210ecd55035e0b7a10ac9df1699084e35f991c83fb550405980b505d600a43fa41f9944a0fe453241b38d3217ba03dc07b05e106c658683d315d1065615097f282ef0fe45b8413d828260440a1412d87ce2c5208dc6330afd03260c08432817f52ac33f40adb14224ea04ec09d2999002e0a5800a8157190c11340a785163c0a03cc047014d01de196839a80cb038c05f40578076342a00fc14d140d0066225898a802f0c2c4a040138c2a217a005c239071500160058a1b0009002e00580050042004ca6380188017001400585590ab6239c47188d911b6005c35293ef0d821694287958a8033002c006886a802f087400585df00aa01442ac855b119e238c46c88db0b4a2f02009c013001600140278051314e1524c4988f48027002c00285df050a003400984d700ae0882009c00b0bbe015402885590ab60874aed89f506122f02002c079000a040c4ad9a0113b6005c064800b0ab2156c00c8173298a007c52e8a5714b2293c2d28deb002635ca00fda012cc25a2200cc0790ab2157c34f8017000a68041b2949d248a21447354005815a01e4002806509ae005c064811b0032676400584d7003215642af949d153a002c2ad8ac72bd62b046499447338229346e7821b14d1006617b80190cea007a002c0ad00ca005c06480790016001420c85590ab6157c2ae811b09ae1dc405594c5293a0944cec94b9025620ac3f480f91b7601dc2378525093e573422194470a66036a055c2850bfe1a7c1de8365025a5fcc055412d93b604b200fc69f06ca002cae68cf1003d04b600598a70eaa04f4c5f93290911046e032801700f2002c34f86972c7611d2056c00b02e6005c03c869f0ab2157c34b886b293a11d41b2406580ca01e40058a9d00ca01e400b805701921a7c056812d248a0d9cb42811a825b01e403288070213041c08440ad820e1a7c2ac855f293a0dac4038469133e5a32032c079002e015c06483d9000a1064b27805700161a7c2ac855b06d602b4b4488b914ba295c52c99ed0b4a01940968d591b6e05dc6f540ad80ae0a14671880680af002c34f85590abe05cc489949d06d5005e03c85fb0bfe005c92b81e313b6058c5f58259053a21ea00bc0790016003406480ad00ae005c26b998b00162a7400cc00b000a10642ac95eb33de2aea00bc00b00f202b402b998b001a03242ff869f0ab6157400c98a70e9e1d5480b83bf062a0a7418699a30b1e219c29885390a6a005c57989f90762188c22189011b61006600585fb0bee19dc5638018821311a44cf40ad80f204242f880c9015a001420c85ff0d3e0f9480b8edd0b7e486a056c0c900f2662c005800d032a0c3443381090be2668c1898279198a38740568005007a201c4b9814502c205b400b8d410a4222ec3b2419580161d5419041098016003406480790bf617fc2fb8195036204240d995cc8363002c00685fb0bfe17dc0d881b38cee629c80b41b1800a574ccc5800b2b9a21846ac8da11c4636246db8d371bd6243c023823f1159065606480050832593c03c998b001600342fd85ff0ab217dc2ad8279053a201caee80ad0212573433b830d33461d3cc5388670a7214d41248a2d1c5e) (ReplayFast.packedGroup 6 0x58c7c68cbf0b76393c0c4907a84ab50a41558c1d04121d5c72742059436212ca82942902d25b147a28c1d288a47e200bc53901960c940de942910e6286c4259505036e06ec0cb825504da005c0b496c505560d746554017840a099400b805b14224f94116426d90e6680492b816306c65ec465542558a720c940de81b70376032c0cb82553402495ca7f810302c619241b1820d0cf9095650d884b2a0a50a4c63820502d25b14155835d17550816243817f865e1fa2054c0cb064a06f4439884b036e06ec19c8197320a05fc054820504da39cc18382c3090609548a791a11e2a416c800814b23e9095660582ff00ce40247de8ed30486061c16284bb1e8e135c12a42ff806e0bfc8348ee704860dc40a5808f126212c4b5b42ff806e061c4e28f911e3e135c27096ff22fa2fcc8bc877f0f0611dcbcf882f29c60bfc25f4307a2f641c48ad89c5203108160de832503ff50a41e540a982fe032c19281bd2852212cc82948110e654140db81bb032e0f2c6058ea5202641bc793838122b246448bb80371ce604440a584d709c2090c8c98bf323fa4634bd68769126647543c880a9231e1044b9e80a082ff032c19281bd2852212cc8294810a7221cc0dd81972a1a037cc20853702fe47e416182b707960ce48388f2922b62ed471e835d06a21dfc4bf91110f6e138411e82050d72459a0bfd42907961d448cb413586a217fa065c325032e032c0de81bb036e04d4183841f0a7213cc30d855327ca212ca828a71285250248fc822902fe03f42b396c50bfa18ec31b95632d761774c7c417f82fe07fc0c5905d1f7e3ba447690548aa729c4a149a0124ae058c1b1820d041252748fc874f1dfd13ce538942909e6680492b816306c60834104949d175513ce4258a710c3650a49f29409090f08a4665441f9436032a183c0cb060e05a409a9842860f032ca408135064a06f4a1481b706720f2c183816324ae1a4c83a9197203e45fc4e2915c860f04d40658693167509b642594811d4a395c71a8e631d3e04444e2809301863a543cb925702060c5c3c08163056e38f406280e709062c5c5da425582b2052c80d41ff9d2e396471b88ed1d2105fe750818b20d504d606581b7037606f419281972a0a212c50d81350c3605fc0ff8393163e5b1408282b128ea1c2469841ff864a032c0bf8197037a06ec0db813503fe095492298232ef653f4a3a42559436212ca82811d02c65b14a3a41ff832e032c0de8325036e06ec09a884b02fe186c50d950503fe491408e81632d8a0ac433b8d3083ff065c06581bd064a06dc0dd8135109605fc50d95050d3a07fc0b196c5221d07fe0cb80cb10960c940bf81bd037606dc09a861b27ca1d5c44e942914e2332c8fc82791436541464e81ff2d8a5ff471893c483ff06f40dd86e1064a0ce403f814502d606cc33786570ace5ff46d78e310fd905feacc9a0124ae058c92298230ce206ca09ac84b026a5664d00925702c6397492285cf304504d6a1483cb2902212c44e817f026a47e41c0835106ba01b427086b90af905fe425863d25be4e842e488bd28e6124c58b4135826a539c50641358796332a065c0cb02fe02d403f8081010602cc04b8027005200acbf981352a82037429b85330a7210ec09f88bd140225520bfc0cb026a037419286bb13ca07fc12a85370a6614e42ad802b004e2554ad8813f010e0584aeb413590e20c92065c13501960c9412583cb0c3607fc12a81291b0e00ac010826b1312197c2374135864a0cb41de80dd049607fc26b84e10a42361c99886f30dde4f340539472819703741928197060e39dc01b81ff218614cc125903d0252135c09584e117e603b40488bcd1b0e04fc7ea811101960e8419683bd04de54e40bf99430bfe19dc3d0878d2f3d032e12584d7179a0c1c2998325025204ac09f8fd5029a40f408881ff21861384c1b90c11cee02440768bf30a7219340cb826d056e156c06581c51df238f43bf877d0f061e5440493010f3e20bc09a8133083e61340bf84bf09e613b419584870eda1ff465b430783fe14cc1838bcb0a8a034a183c24b09ae2f32065c0dd2662092c29995b10796430406584d72189032e7ea8049218639dc07690bf04960374370864d064a0ce40cb814d3126071c81e812b019626c48638057211e0d749238bd721423c62136c40723f242fa12ac0dd064a14cc29c85372fee156c12a8955016256c403f83150eee04fc92285950d7219fa12ac55b064a5fdc06e85330a7214dc12595b11b0e57ec18a910f0dde51d20ffc3250a6e14cc29c96bb04da5fdc2ad86590aa609540ff824b0c4656c4135830684db14cc29c85372f56092cad8826d10be188c138827510cd217ebd58d8684db5eac06e824b09ae0c9429995b109c214dc59b853910be0224435953904da219a42fc0dd064a56c459b84c92ee202040e3886b2a72101c136c26d10bd21ae99881290d76442410897a70b9216dc9e688b10bfd219e20381c72f16026442fc6231b0d154e29c85330a6e0c9430d97f70ab6196412a824b2b620d740e3801b8556006c2a94255a98e49ac4aa41ff81ba14cc29b96bb064a14e412a865910be092c3e785d303fd217e26b95b10e2e071c2e997708cb35fdc2ad840684ab1aecbd5824b09ae13843898717266255a412a94df0cb11c9630a872490a30c94525484d84d6))) (q (ReplayFast.packedGroup 6 0x65c22280c122e613c48b5845d08c2116c8b7917522d2437401e8e3d0efe5dfcbcf915704822ebc8818ebd05e103060de81bb0082419c78e916508d2119422f916f22d245ac209971d085d023e0208229037a0ccc0de9165008208bc96d91f8810b118466c859316d901e683381bb1e3a024c5b49007022206f48b28197010a45cc05087970f0201e48b790dd2e825b4c71e80c122d644b415b84830b12419c0cb8b69200e0444042917301421e5c3c081bb1e3a01e48b790dd037a459404996d3225a38f415b91752d66539c8814079832e419c042807922e502165b49007037a45940dd8f1d0082065c0b58123011e0414042408f832e06ec091906716d2401c020916f011e015427e97211d3a053c8b484771895053e27e878309b61dfc7d18f8e811f06ec8b790dd16d2401c78e819722d6355c0478449085a053a091c46908ca117c6ab40859ede022c89682eb0592048a03ccb69200e044405087930f0e541408e87310ef901068338453008202040448197010a016478e884b203a42c4071815504660204044916f089e01e4268848329661dfc3b48039007a3e3c270916880f342c474e91ff00f1134685880b5016200ac21d84e909a2141c80344d181c6055408895fd18c21e5caa494f522ba0a8c881444f88ae113c22a917522d245cc27e85c6810b021404084d103d242c2268c453092e45bcaa08e9d04660704803822b2e7d114e229884b2161114e8b5804d008208cc0cb815508a63a749b4803701d2134498d916e89a3065c0448081046601048b5906708a63a749b484d12ee23c72268c0e9006e055428184d122dd140e224807889a30134264848329661dfc3b48969088e45cc269916888a701040aa81c920ce45ac02682330112065c15395410a6645bc78e8ed501a61124ba085450efe45cc3b484d709a639c20c6c4d722e5053e26d8f8e817f070478e408f83763e02020d157109642c402080bf031a45ac8b7825b011e094c8818081011202144ca912d0466419c2298157029e45cc26b8f8e88a703c401d804b0eb21dec6c08658831b455c42590b1017e45bc078825b0082023c1299103007602040448085132a44b40258233031a1d943da906708a613848124453a2ea440c8b4979d04f202d20c6c14902ae053c80391732de63e3a05fc041011256f48ab8041017e212c85880810112065c268848304a6096c72f9169011e440c01d8081011202144ca912d009645d4119864d0c7657543f4947720ce3c74a59877f100620543b496c90b8205240ab916b0dc2401c2819172817f3844ae3863b07b9023e8ba845708a611348b7916922d63844ae38415017d01068ab884b2162094c881803b010202240428995225a012c12d91751d3a010404781c3038a401c8338f1d031a115c22c8453089a45bc8b991692eea45aa0c6c0e90466020404487592e7e1dec8b7923f09061322047d0b10292070c8034041909642c474e8253220600ec0408089010a265489681eb04b608cc0cb916500823c7404781c1200d023e0cb8081011202144ca825b04a6440c896884b21623a748b280e922ea05240c691732d66023a0c6c14922ca3a74074825b22ea02040448085132a44b41298233105e3e3c0c6876b03ad20be881803b0096136c8b484532566023e3cb82c520cd0106074912d009645d404782c92da61dfc3e0954b043e0dd42c08b11200e01048b987ed82ae6302398c2a70e611fa607480e31d3a51dc78e47b186ba440a3c6c35d25b11e0eb5093d31e3a437424196cc8efb53ac7c7477789264f4a3b5c7ad0f0e53aa383ceb308711b8e07181d68d270744512466f878e29ba0e8c1c903a22202115c4550892113c8b9916b22d2127c27e93d283a3065c0e481d1286646da0e8d0670dc61c1c283916b0a1213a434981970336067478e9165275a08ac3379173089601343b581d117c91dae8b9844b0b1b043cb58422ba2ae08cc11582471eb607b411682e322ea1634ad047078d26065c0a146938dc645cc0cb81c9004e042c08991b720ce066c0ce8f1d22ca1a4c3b5849b093e45bc8b58545009a1c1cac481411f1e45cc03f80d505c608acb654707a2e611540898f8f02161c1a3b5d06703363c740e48113236e3e3c08580270dc645cc0cb80d700fe03ec8b7854508aa0504383c4e92d611a4e06f80f101ae126c8b7467d8292053c803866fa8663e3a32cd5411e39190eb38855b28ed0a9ea6397ab2b8256f430d82a68c170434a7a83412c7917ee12d898c8be30c9452845e794d62b3c5548a9f130a2b0a2eed8e11509176607f897087e30fc46f745bb8ed656cc38a45958c8e1d1a2b5d2d307f20fac6194553a42a07b49309824858b04441ba813280f3023c02380e9006e01e43d8406583460b1403244f38c92190c92d44bf9e260dcc76f43838706365a25dc4932ec906560ca8706896312646a84487a6a217c21c0c4f509d640ca183d1cf09da40b217fc54902850bd629f80d285c3123c414944885b31b5c21c426d87e60f1c30585e7111e22848f44255801a032a102d3eb08dd02a636b8520802f14e40658325037a06dc0dd80a9002e0b8443995050d760814acc9a0124ae53fc0b185d906c6491410697b10d3a095416c85fa84ab307417a8ffb0c862fec9878bfd0e2a15ac66f42059436212ca8294290672081412a80fd2d8a) (q (ReplayFast.packedGroup 6 0xcfcadb401580e60ce401280f51e16083c005805300a212fc78982391dbe052c02a8f3500b238ec01b80151d9248bc19f87971e560a5c01a80eb141613042238f3d2f223cca07ac33901e9002e038802300160ce4adb807109d2053c0288edf00aa3cd42788f3b16361b8402984bf13021294455800b067213d427b814b06fa00940398d391a7a01641a0833f06860cec7858f2b10fe41041078845139e0a5c151854f130e00d489884292649053e0aa878b0016014476f814b00de00840a78ec906820cfc7858f2b244638eca728ef2829f002c00ac3390029002e0288edf00aa3cd42788f3b09d2014c789807100ea053c0aa87ef00161b84296415580aa3cd479c844900a6014425f88ab1dbe3c4c11c814b00b24acc4c084b512f1053e02980511dbe015479a84f11e7613a4789807116361b8400587eb0f0e4b1426b8ec8826706f40f340f580e2008cadc40c580964e7204ad5411b0d00d604a90b1006a078a04ad0670083010407480e301290106020917309ae07447ca8f8e8187190cae040958cb23a72030d4c7054e016e0138c36808300d434981c923fe143c01a867d03a2550478e80e320ce40340c2943322ba401c006804122de151445a88f909d213c48b5850f008245bc22a86e12a820164030802f005a045402d91750e2e26cc90e910280b7118402d4061adb21c5c0d9806100f21c0405940798b161274a84406188c200ac02dd6e10a410106a6382a7004e11acb6c8716806b419c0308f1d008245bc02d90b1012a3a74074803522e601e48038149032e04440c1849722d602fe0df96be808302540209301006a45cc03c900700c23c7402d90b1032e419c38f88b509d213c4b50916a812b018432c408f8a8a0762020c0611e3a010404a87ad006a45cc02d90b100f2401c0a48197298e45bc078854503b501063d6805b21623a7407491ff00b642c403c90070292065c0eb403580b642c403c90070292065c04787ad006a3a748ff9252806b018478e805b216200d48b781c500f2401c8338111032e0524047879302664abc0b69165058a44b411580f10092010407a92e71356264c232917522d200f43b282412206154cb8c408f89ae1e1c02d90b120ce548c7c7403580b642c403c900700c23c7402081971382059c0b68f8f22ae04340479165255e00d43cc87930f221fc43c387ab118e0e7ccbc910322ba587c74e408f80c2071478e4079817e0186833805b216201040cb8079056e023c06290070222055419c86bb029e061403080c322ba440c8ab800d047e1b84ba58373225a08bc36a942a829f0314803805b216205240718197029e03144f8900682ab016c85880c5200e0c940a480e3032e053c0629007064a27c20a7c79f2f0503160e180c482470d5421c40c580b6023c05b81c700f24594164912d056e0104ad8853f04520ccc8fc408f80b642c407181971f1e46dc04780c18f0e1eb4925408f9f1e016ca9190b080f3016c85880e3032e253c3bd87ab0182016c858894f0efe1e54047900711a213a408880790ef61eac09191572a9245740a7832501a6003426b86bb0189053e02d90b1129e1dec3d5808f200e065c0a486e28247065c02d90b1129e023c80381490ef61eac07180c303ad031602d90b1032e45ccb5f916b0a8a45bcad797a68187016c8588325030a0d6c8ae408f811e016c858894f0ef61eac07181970e82030c8ab81552a92075c8ae800d09ae138c38940c38e8222c42718438811f016c858894f0ef61eac07180c280f3016c858894f0ef61eac0718197018202dc03c82eb225a016c858894f0ef61eac0718197011e070c9a79006811f016c858894f0efe1edc071804723fe0c940c2806106724574881949f06b600ec11a812280f344b402d90b1129e1dfc3db80e3008e01e40479103007608d40628a4b23fe0c940c2833922ba527c1ad812384f2455cbd5815522de1da422a818c818b1dec3d5805b2162030e0cb80c19f1e46dc925408f80b642c44a7877b0f56038c0cb8061011e492c7c7408f80c2016c858894f0ef61eac071808f06ba0d848ab954922b9023e047900706e6455c055c16513c5023e02d90b1032e056c4f1915702aa075a03cd12d00b642c44a7877f0f82254c8818a4b00c3016c8588325201a06141b0915c80b7065c5b49007037606f48338f1d22ca044402d912d05d60b241ba80610efe1e543e080c32cfa254c8ab8f8f22060d744284061832e2da480381bb20ce06f48b2807900b644b4030917302d63c7416482eb09d2024c0208e3d129a031406f90dd1d3a120c4d5916f22d611a42678b1b08565c843ae894a80c30dd478e82c909d2053427882c522d61e643cb87c50f0238f403090dd044645bc2c097a680b701e42748b69200e06f40dd8041011e016c01880ab03e64b7c6a9844322d613c48b991f7058645ba02dc08f056e014c03c84e916d2401c8338111037a45940dd8f1d0082065c060805b22e605ac29697210d663a744a6877f0f121e5406191570df20e5419c92c5087222c47c7405b80f22da480384f122d613a402080d30a2205340de81bb011e016c15b8f1d20ce01240cb822d0eae4984b8d8a110cf245d413884d52e1a45bc74e90dd006e25343bf87892efe5e7ca72915704823e3c0b487b12e01030604782b700f22da4803906703763c740de80490082) (ReplayFast.packedGroup 6 0x189c30486d90c7e098444b853918f628949c394172aa21a8c3428825178e48941cc8263134d13f654283d994ee11c43138e670c121a9453d853f282a4cec2d588970a2e207c414884f2ece122cc0483d92d8622ca27bd2d5085f143429985ae84f711c43138609103e20a4427886508fa4db413d844e87bf479452543d1a7ea29ba135d3fb041a17a4210956904d50d063a8842e864316cc5ec431f8b9e0c8203bcc310a06309c29c8077063e0d0461684b30c8e2bdc29a8a6f18460db4c928cfd18523a1c1e543418e9230ba18fcc27282a14fc44c8c230ebe150457b93e114dd01de29a807685ff131418d40cd80ea13140668b33249220aa16ac3c3010e0c7a03bc4f70da65db40f183410c8e13dc298807718561b4c3a3976d05fe1d742e482d505c619fcb5d81411aa90bfe61a84c705fe4a1c0a18141004e01fc84180d71d010d0627b86d32eda2bda17fcc35320d01de28184f70da65db403b86b309d2160436982ff067630ec215902d160604c45f8407789ee1b4cbb6852d0682308c35d84a7110613f4414870f108e143c2a780770a410d0629684f709d216041a08c23094e10ac27e83d1285e5e9c1ef919e8a5b13dc369976d186a131c29686bb18460f46274858132ce10ac2d091cb08824c7c1e8452d89d2160417f833b2062472c215852c899b129c44184cd0a8d13de6188c2f0b12140c29a84f7187516262818c270a7f1a94289933a8a5b2be40988bee8a0714c461244fd8b421724cb38c2a89ef1a94289933b184513d6346928289b740fc0c48f6c89ab09045f2446581f617ba22fcf3928fa218c943441f9a620d3ccbd440b8c721ffa201d3e932a5088e22a8459239100260b080088017002c111438380160e0a135c00b04d5042600581088787002c4bb434f80163a221a4c00b312d0c7e00593c88637002c58f41e18016341a099c00b078502960059108803b002c00e408b8016239203ac00b136101ce00586ec80e3002cb62406f80162672029c00b10d90146005808a809f013c84c8348809f2f547eb4041a0663f8c2a2903080431aec290835509cd002e50d805100420c6c0f08071009e014c00580408043008418d8133080d0086028831b080604cc0f088cb064a014c037802100e601d405880a51b0e4bb426b84e1001a0f8c38b93fb08ca176a18dd89300a104ce02888cb064a5fdc039805300de0c7c18d81e1026600d218fc8cb00a2609c19241e183c2014c3a841e18a720142099c0531279029602988cb0ea23942038c0530815014647a804f814a01c4037819703c2013c02881330e7e3552099c07100de065c0f0804f00a22b9a052c053009e01c4037819703c2014402ac7511aa9014e50d84d500a628140278051083e014c47a8ae707ce27544658055014a22f44fd929311421d6c0999489123d04ce26a81330819014e4658051014a136c2c088cb13aa107c26a807100de013c028807300ea13d4481898f08be073c02989510b0604cc31e834f125a173c50a86ab2592268c137831f26e513d627a83e709b6232c4ea841f09aa013c02886c70c5617b493c88a10eb6508ca4484f708be073c029840d0b0604cc1a785cf16a113de47d88eb13ca23a227ac41f009e01449ac44db919601440528055117a270a20fc4d513aa232c02a8051064a624c1f380a5117a107c50e8987109222843ad93ef14122794a448924883f232c20f83c131260c9426d83e30aa21af44ea84d513ba287c48a44db89aa04ccbfb840689ab232c038806f009e014426a819703c202943a48d5489ab14e447a44d181a62c0a18fc6711aa9014e029804f00a20c7a267c63908dd1306312922c897f05240ab9032896b3ffc8a384f122991276901872e860f0e04183431f9f9e3bd40d29036861b1afcbdb413384ca0c3431e9372808315044d6400b938e013c02a8133278612d424e995f137612ac8e5800b11fe10ac29888f6801701548e5804f001601bc039853f0806420c003831f0082250c8e944b5809e002c02a8051320640b224ec04f001601540299147090a4522239c63d1055119636a928c88bf015402780511b31116e0e185ae88a74c0c4788554889f189cc6644338d9e18ba217c31919da00d2214ca83086632621ebd3ef079a30a21cfc5c30b350e56335846e8447088c9fd438797da0f3453243838d76268421c41d196aa0742135c6bb04d6213424c8cd286872e8c19fc33f15090d0619f8ba314e50cfe5d1866f067d0b8631880bd05c10b1e30986310e364e1c44b888f1132207c41491db0ebe48049b6929f27ee1cbc23982c70d161d8a19fcba314a10cee98f95090e1d0bc66638408846b199c86a422fa1aa4254840422b83c60372111c4211099083e07b951083cf42a478b819b20b9076e58483eb185907665288a6507062a0a0e8c319006906fe29187b8831b4ffca3f81678db615220aac523000d053e0698a2a81eb06ac73a409da736094c0168da6804b4dfc01a402387ae047a00ac7a102f1002e037802500163c1c75488ca8017002c792806f2a19002e00a80231d92014476f800b00a612fc917814b1e2608e41c34023ac82008a012c0210161008e02a8f351c76008c50d8037002a014c02884bf1e2608e476f814b00b20274b5b4023888e112c79984db1e7500560388023004a01cc19c80f51e16083c00a82a31e56))))) (q (q (q (ReplayFast.packedGroup 6 0x13c40a6829b22ba143c2268037058a2044419851b30be16e43ac80e934024322162c29b22ba113401b934312ae16042c185a50b52120c89e9461053f5a7c0708f2a8537113401b80eb048a1d943ac94610f7a204445985a526850a2e0718283aa823caa127ccf90a6650ca10fd17f0472090c123913d22ba16f48d3420f809a0164b50919e83d707ac01d82370096039410785ad0faa1ecc3db87c12586169c10f41b9832e06e48cb907506ea0b143e188c0841f090407282c10b5a0c0a0f9c35d277d073614d856f3281072e2258451233e10548ce4191a34e26a40f68571049e042c2a49075203e064421c8df129b65c6c2c0889f234a467c0a98169033243220c8c9a906bd062e80294e483071934a8041818cda38a20b7c24501de1a9a0a9d6bf0fb213c49a1414b8a3202e627484d0813f0404028409d882a1254a77971b03e611ba023c25708c6041c021401183c6027c0a98b0314f60044a198dc72a82011a008ca7b160640fc0e581cd0dc22b9c7df95411cca371c01b819120de0274571801101721114bb884d71ea611547e34011848608fc11c8c8d209e004482a40b980924974098975309ae3f1a04ecfbf00921b84271816509ae0d6c27081811f8e1ae483b809d20fe114498a904f01a220e204fc1530dc22c0c53d816f03c6371ca198ae70316137c0c18fd71cf2012401b80b91df60d4c04f90b509c6059426b835b09c21b7c7e3939b0d72027436a814d25de00b486995b32111027e58181e314f605bc6e3943315ce060c73c83531df6054c370818b09be02e401b8fd700920a0c0b8814b013e424411f828b0ed220e4416820f24ce2f8414f82b72b7d0a7e7eb8b0315ce036c24f90cd09ae27fc7e3420f96062b9c1708f53041e498c2cb8483093e24fc14f84bd077e028c5a4420fa67a0b5c107435381d603b485490cf05c31a843a6409f9fae052c73c803714f6371c26b8fc705c20d4c075809f2152004414b836f16890d4e77d804925dd0b8612182392152004484d40b99cf200dc7eb804916062b9c53d8dc70d321a740c08355010e05140b2977115c602e47a98fc708aa370c41c80ed25660a2c1218e4b2151060e0cc81831cb10a2e7eb94f52121062e0c581851cf10a0e58181e314f605bc6e3943315ce054c03f80f90d660a0c34e81810dbe443c1458a3f09bd0a0e0f18a7b02de371ca1981530d6602045fc82e1077e09bc14142e1960629ec0b8836d05b23f5c0988c3e8507371c19983b9045265a41b78ae2841f0dbc5f841818d3a0d5436f416f83c62c0caa0816f008f011c09e416fa866487c5734153960629ec0b9800d02a650a4056816f02e230fc5f881312026062c0c481851cb23d2490f8fd682df29ec006906f02de55047328191032640fc1078f5c82df29ec006817302a602b458181e315cd054e581853114f6054ca1981e301ba1d2c16f415394f614c40f188b6808f2c0c298826114f614c40f188b70dc20a0c5818ae70a023bc4274818f1812011c75f8efb207e054c28e816f106a1e1c35980a9024216bc96a83531a1d011e5818a7b008e06040cd8ec6808f29ec58181cb039a078c0c78c090a6222dc370828315ce1404778850709d23d7477490790072011c22597530a021acc05485af25aa0d4c835823f209d0ae62d78718831f136c0c2818f1eb90a0e0f18a7b1b8e14c4581826198fe0fe45fc414f9c822a0205bca85016e0f6454140b7816e29dc23886271cce098415c850f0a460a0c1a38aa1029e4e0ccb182e1114a2abc2488a4a868f1274341933a85071c6c23886270c122ad455584cd05064cec2a389f7158a109434288470b421b549ec88651052213c1ef42b984c202dc53b8e67068e2ad435986270c120a0c212839915561b5c28684270aa20ae444b992d0e510ae636b86b30c12213c15c8650884f182453084352aa2139c3df8896850711c431386090916114c41288230b4220743ad886f125e11f42bd87290caa106455e828323e229221ccc42508562b141cc88970af6167455e43998daa1acc31386090c9a213c32885a113cd0d1e1308a7708e2189c733834709d24e0ccb188a51052213c2458437084a16841cc814f155e0b8436a93d914950e6630486c909824e0c452884f086e091423886271052123c072848b084e013440f847b11421d6c24e857b125e1454251434794f209843598a7708e2399c13dc6d70c4e09ec414884f091610dc21282b98b4213da13dc897114a0d1a130c0b70c9a131c53b8e67159e19343a88a7b0e3a11c43138e25210629ac94888a5114e20a413d875f26de123a124c499273502de12481550d661b4c53b84710c4e399c304864d098e14c4130870f0b42601c4378823091e02dc36986b30a722894243800e84c3399c53b82490c9a131c29881550d661b4c31386090e7e14e451281e304c2139c20c892f1ea6208434b88792b010986a198f52849313f447088df159a29dc23886271cce182415c8a4b0a622a9c13088251052208c40e875b108e21bc328865518f6151c2a6872908fa25b428a851105060922130c64708e2189c245848f084a10ac56086d904c2167c3f28847112e086453486d10a7231ec51293870262153434481a306f50ae615c8531154d0ae638d84710c4e18241cc8ac10be610ac2458827104649cc43787f3057219521ccc71b08e2) (q (ReplayFast.packedGroup 6 0x1bc0de919680df1b84234810502d60144023901f00323e840a3806f0212265418d89e3006a44f488980f503723caa037c233008e407c00c8fa1028e45fc97283712e05013683a8019009a3e8201ec0c1023d006600c803d023a468a01ec03d20ea01bc06f8019020600d407b8f2b01fa3ab401b84d7234a11540678483010612148cf843b0062011c80f81a5010203a471e96cf056e08a489e40e9803201bc07e8ead007a41d406f8103006a03dc795803709ae469422a80cf090612148cf93d3233a11dc041843b08221dfc404841a819f011c80f81a502225b343bf87952f3e5afc1228237233e02fe8d392492279022e40791a680df597c00c403da0ea01bc8cf8505008e407c08884e1233a135c8d2845109d200640b187a5007a1aec1ab80a10912444c3cb835122fe080ca7a406fa0ea13848ce8413008e407c08884d7234a11440a684e9003200f4050956b02a61e4c3cb879b0f7a205c41e841b083a255c28d85a50906129c8d391a3020a620201ec019008e407c0cb81a52a2203dc79540198032135c8d240199c9a143c864806100de011c80f841908a200f48ae80ff003202fc8bf8165019e17ec045919f26ee13c46b59074819f469c120823b22261e3489e40bf80de08fc88982992fe500f686480ef0032090c05f917e8033143c0378047203e43240a480492d3a1e5c00c937720ea0a9c088819908ba5afc8cf4019808e407c864814900925a7441c8451007a00640a5919f032e215c8aa40bf848a08f411b9113227a0d740c8939a80df011c80f90c902920124756803701d2135c27084e3234a4674228806f26ee41d46c381110332033c08580351dfa45fc0b28113017e467a089d7a70926117426484c7010216dc1ce410b89ae01bc9bb91a5008e407c083810b09e2467c249810f88ba1322085c0cf1b0e29e2067cead20ea4324023901f0332361c074814909d24c82037cd8714f501963bb919c80c303a41458eac80b33d8483a404d854e3d82023c047036e243402381b7009a016475680ed019e468a02cc113008d01368d28047036e0184756943320ea3e84087806522fe05640ab8059233e01342259673048608fc0ad915d2226467485685610045016683a810f008e03f4032917f02b2055c0ae9737053e0164b398233048e26348d3406180ca45fc8d2815902ae41d4023815d036e01848cf8507053e5d54521802f02163e84a7091a3031611dc8ce820f02b659ca030c06522fe46940ac844b006e013403092b30f1641d402381b729ca50cc7d04061a0ea02440ab806522fe011c0ae8243048e056c8ae91a700c201bc8d1406580ca055e02381b728663e8483a8f61022703f44ad406580ca3cac02381b7144a044c8cb81a920e9044e0da8081242d019602380f712b5018689b919c808f432412782d700c2044c1a991a526ee0a6c0cd8a9720ea465c442821f02be055c02c8f2b012601948ae8257008e041c0378043233a469c22e803d03821eec3bf80c50fda44f412091130aa60e720e0c2b705925e8489e419ba1920d4c8d2815702264ddc16b824f22fe066c83a82e1038607048cb80591e56024c0eb8be300ca1ebc241915d0e0a469cc2f871713925dfa170c19b049e28920cdc061032e5f54864811306a64ddc8d2829b049e41d40cd8f2b2bc20b8475688c907310d4e49a907521923cac0cd907521920b5c7ca8cf4843f0704512415ba2fe08fc10f4061a1920b5c12784e90a02141c8d2919f02ae013422580611f4200e40ad83531d5a0dbca9084d8843f087c889436fa34a112c02690c902ae4ddc1b78399a19246948bf8fa102ae00d41218a0b0f16539483a436fa2fe3e8401c91a50ce6469cc2f824728c10d4e0ad917f00c23e8401c8501234a141c8cf844b009a43240ab84e905ae093c1a993772bc23cac83a810f03363bf48ae867330be4c5a1a9d1a5089643240ab84e9106d056e83a815b00c23e8428091a50a0e467c22584e9049e16320adc3530b5e1aec0ad815f00c23e8428091a50a0e467c225804d21920b5c12793770202022c8d39075021e0dbc01a824531d50dbe0af81010116469c7d0912109aa444a1a9c15b0a024694283919f0896432428484e905ae093c0cb853d10324ddc35a95bc82b7057c0308fa10a024694283919f08960134864815709d20b5c127815b032e070c0e09075232e3caca5d8819021e01949bb915d008e01bc8ce91a700462f942dc931682b7140412790c902264ddc83a8a2503364eb479580272e55044e1278a7a80c3142486482d706a6044c03084e30b5d0186030850921920b5c12784e90a024694283919f08960d4c089815b02ae065c0e181c1103241d48cb8f2b26ee52ec03284e322ba10e4037810706920d44387962480c3142486482d7049e13a428091a50a0e467c2259433032e070c40c919726ee138c383806086a700ec889835708690b5e07880e901c6468c75695e11e55044e0ad8113027645fc28091a50a0e467c225804d2192055c274824f032e206477e937722ba01bc95a8247234d093e12795b119f10b16370833902e50a7e22a81cb29c2468a14dc45108b2112c0e5919d234e467c4068493097619ccc3b84c680d70534278919d234e113401b80490536457416288b31016201440088112686255c2c085830b62120c89e829f00d50b1602491a7233a) (ReplayFast.packedGroup 6 0x55e2988b00813b0c7404e407d89d201f45818b0b0d4a1b0c47988ef14c62c24420854b0a8e07240ab883f25721bac48e8457048e0374a0d4157912a228c9ef4139848604e20a9c5f52805053e771905c829705a44f14149816e29d20a3ce571d4e13c47554137950e1f1c52541218e96006208fc5a309f504761f6832b0d961cd2089c3f91449043e215872b0fb904368688fd709e24332085ca91016e2b22084c6d30d61009618c802481eb0c640a7803481e334148e18447239d03a606d863b0a49038634c86fc81bf1aec16a40cf842a31b2060c62707a502fe0c78c08817319ac2bc406b894201aa050c6a90651027619281b08133112c111408b8d66248a042c2ab0af901e61338c1680df072470b406b81f2178a034c7011975019672e85cf0f9d0186294852b00a1017638c95b080b3258c6a3401d83661a6434e801d0e21013634c84e6808f42040c48fa4807b3ac40c98fa4804704ec0b381408033006401180612191008e00c80df00463cac07380e101ca468c756915d007a15fca828ec4807b19842b34023aa82006475680ed234606ec24d92a32edd006602e806500464ddc023901f00323e840868147007a01748d28047203e0134278919f09d2008c8d1845500323e840a3803900921e2c959805922fe182c11c8243048e444c89e915d234e07b466c8079039a0b3c2374059808e407c02480191f4200e40a3805d234a008c8d184550f164acc02684f1233e13a40329377340200d41228237017d013602e91a5009a3cac023901f00323e8408680590f0a1e4405081a520e90166023901f00323e840a3810d00ba01940119377007b047c09083390065008e0268047203e00647d0810d028e008c864915519f200f2011c0690046467c22e96e4804701a4026805d234a011c80f80191f4204340a38049089613c4035806f020a01648ce8023020a132426380cb2545008e02e91a5008e407c278844b00323e840868147262e008c2dc9881234d01be00c8fa1008e407c8aa8cf923c101a6026804700ba469480f8493233e13c42418f2b00323e84034842d22aa04140868147009201ac02c919d12ae204c40887871066047c09082c50a3501ae01c94610dc2033a034c05d234a112c249919e80b3118c037404d80ba4694026844508aa5dc48d1404d80ca0174026919f00b2468c9bb81bb01ee41d4aa08ead00d601a400c8fa1008e407c037810d028e01240c3967280df08cc0ad816900a101ae07b92a080b301748d28047203e13c424d907500b206eca6597711d5a118c235806a80b300647d08047203e432467c8084809b019400c8fa1008e407c026805900de432483a808583324782037c065009a127cb9b81bb30ca3ab4a3e90750132125c023901f00323e8408681470092468c03484f308de20342b68575011659ca034c047203e00647d08147233a11dc0c54059809a127c02e8047203e00647d0810d028e13a4b50919d023e1e2c3ba805923464ddcb9b81bb30ca3ab4046970a80b303ec087404d80ba013402c937680cb01748d28019008e407c032806909e2467c0378cf900b300647d0973700b1013622e804c80df01a4274804700de3cac80f80f1017201a2037c04722aa1342034c06500ba4694023901f00323e84086814700d201bc04282330a3255ac41a878702420ce404e973322a902760cb876f01d10216032806900ba4694023901f00323e840a3803900921362037c06500d201748d28047203e00647d081470072012426c917f00ba4694023901f00323e840a38519106620d43c88787245e0dfcbdf406980ba4694023901f00323e84086814708aa114422c844b0396468c8ce91a7233e33e41a7917f00d204dc3c987872daa21549624069808e407c1b9809d22790196032805d234a011c80f80191f4204340a396b1023e478422a845108b2112c0e58785032e468c8ce91a7233e53bc3c88495245e027489e837506e6465c8bf8465069e4552032c05d234a011c80f80191f4204340a3804909d213c48cf811f0f1601a4b65969d00ca468a034c047203e00647d0810d028e047c3c7883d00ba4694278919f09d201a428f86e100de4324060967b01ea45fcc2f82430472457489e808518ba0b3c0e940f5832e03d48d38245297e457207ac047203e11847098f2b01e306acb4d919681831b841198385281245fa037c047203e00647d0810d2d46011c80f819920e9017603791a3008e407c00c8fa120ea017486480f123d9017683a805d00de468c00c8fa102d603d406094fd1ec1030683a8047203e00647d0810d028e047cb3d87850ef61e7451281bb037a3cac8cb809301820fa40ba40f5808e407c00c8fa1021a051c0248197034a069c79591972ce23e5c4f6895d1d5a3d8424f803522fe03b48cf8243337d0176023901f01ea05ac02e819720ea0694b828f2a80bb011c80f80191f4204340a3805d023e1e143bd80f502d60adc03791a320ea03048e28f2a8183039c71e405d81ea0adc03791a300323e84023901f20ea3d8407e983f018206ec1928f2b0672017471e40f580de468c023901f00323e8486480f123da41d2074c0192a82132a067c0392ce64acc0b9878b2e45030607680e705063ab2037c06f219200640309075008e407c0cc8f951f4101beab0816b08d2013483a8047203e00647d0819723c6))) (q (ReplayFast.packedGroup 6 0x57203aca871476287c53f4055afee0cb405485210daa012cbef81e327e601f4041826f305e1acc2a1855d025e039402a845b02cd0156359832d0152148436a97df07ce09bc2a1855d27e601f4072805505c6127c16d80750aca050c0cc80ed024901d684e84b70daa11fc13782b72fee3f6c7ee81771fa23e1c224864d00ea4c743788a3480ab150c03e97932456049402a82850c32315462b8c510bda313a092c641121a139a072c0a90a861acc24d849301ca063c5e9856500a9039619c86b306b60d6422d86b90df2139c60a8ebb1f9a4dec7d98ecd1fb63f840c0812501ca328a097c04b04de0cb405497df0a86157403e93f303c65fdc097818909360154311866d098a130c0c781db132a054a0c7c49b0c4619b433281530e2e15dc26b8368831304bc025826f065a02a4bef85430aba5fdc29086d503c64fcc03e808308fe60bc15b816702ee01d4a4984b7255a062203ac1db00ea0c3c18881d300c21c5a03ad2ad00e905de3a8830102ed0626024812f06721b8432681890cee1bc4877924d146a1d9c98e87f1071e42920c4c1db00e905de3a888432232495487641678daa0cb405486b3031e0d6c35c86f909ce48ac49082db0cfe187c4214083a8ee5eac05980b50a865e4c0158083087d03b6043802f2eed012e19685210daa1af405497f7067206240f193f3081a0f0419983bf046217e42fe85df00fa012c5ac8c5718fe2e3454399a702ee64f2025c07d0daa11fc20681e30d7a03b400887330096228490681cf0eb60e6c39440ed87f6059a025c6bd00221ccc73c90d52136229c2ff86770de2012c3af90b521a643442a680ed260d06260698537021f02240c4820318e6315c6328b8d180a324425384710c6a043a101c20318c631c462a83f7191d080e3e5940a831306245a640e78ea2009200fd05d20063e2c8928f1722be45848a8803904723b44073801e83df1c3c150871283db1f4c5a341eb978641c20edc3930a5604ac0e68717074e5aa2067c319019d075e25c85b50ca107361a681b283973d4c03e41c183b62ffa0dcc1e3049506d60b085d682cb308c5be83e917e9053e0b2814e83630fa419582630ec21f9c166927106ee0dec0728243130506b63fd813102e2073c0d6411f8d8e047a0d5c1491501028641f87db31865fc4050415b8796056a0d3c61d28310146235810500a106966908e96819f033c01a41a3865e5f341048365049a201a0d0cb73198106760d0906b201642d20cdc1a3033a3b920ccc32d0415064e31e867b2a9a214c0a941918bfa17d451782b0831f17fc39d874e82db05b4386971282471aec09140c78d76031a0c5c2c103d505de1fd843082cf05dc5c640eb848a00dc075838912990596771905305923b920aec07d039e31d209bc89127c103e63aa92da814f195c331846e81030204053832d1a620ef2053c0f901020cb41de85fd078a1ae446280a706c903e609b832d02ba03e4182880681f35fdc19683bd01020cb41b2942901f204dc35d826f078a029c2ec8d872aea15cc21c812902ca1414a8481ef0a6e40d207cc32d02ba03e4a4a87f7249d04de196836b248a057404097f7077a17f413780a7300223141ce4081865a0ef40c597d7026e059c040832d04d2063c06e8bc907562a0c5428a3b02ae1a94c36418f8bfa17e45b298a48317059c9f9413782ce04da0bac0fb0abe03a20b3c5510e8650a209bc0810e9d041e3a489e8810302041c9812b1291022609b8a648103041c1c881670baa1c5c3a4832d011202042648537198d041e19680a9065a1aec083805108c6130c99884390da6150cbeb83bd2fee0c5c13981751901041e196810702ea25241b283bd2fee09cc10884e12661062659c8b4316b22d2c4c28b5282eb0cb435c85ff32f60ef20b3c32d0d76135c922816702d31be421c4167865a135c7d5416584ea09cc052415d84ae275a0adc3e3003105661e88a8682af103c5434095812a3552026c6d70a161acc054852308ce0a84026407580ea19fa096c12d045d02761d7852080fb01f429a807d161a2bf45818aff02ae01f404e8b090c722c3457e8a250da614c4039874916022c140ac88970d22216457485510745056657f8afd1606207c414861711062b4c583861b0b921734c95409d813a14d403e409d96062bf4586807d15fe02740abcb0b0a7e055a04ecaff15fa28945818b0d02b6155431384b30c2601f436985310a422c0419181590b4202744d2415b8966184c4128829103a1d6c42392012c3a559a0acc42508561664583409d8b42659c2298b0709de13ac2e2876d160901f6587807d161218940ac8aff161a2c0c57e8ee1013a1b9c238834716022c2c28786b304f502765868911013a28920acc07d16122c3c5128b0d0a5e2c04488809d813a0e8a03ecb0d15fa0564587815b00fa05720adc15916162c3c3738afe82b32c3c586815915fe18c45818afd02ce05a458086d702b6059444b841910525aacac19433288505a61fb9383160e228436a875b02b5059e318850f1606129c1a3416588e2184c253847902b5056657e815902bb14bc5804159961e1b240ac8b070daa056c44791db0e5e1ccc31983e715ba156c576856b04de60ba0adc613270e1ca42bd86ad160a2ba44f28551125505663098b0f257622843ad93870e5215ec35683c1160a2ba44f293f31255) (q (ReplayFast.packedGroup 6 0x21cbfb85ff06be031c1a8801b005e1d2439f873d0a6a00e4a65819515ce5114001403984960aac40d84c71e220942017d7f70ea21024996861b017e289457395410b1e0aaa00dc0c706be5fdc01c85390a6e101c3a881c70c3658d400d40158de6000429083510aa20f2c063805700f600543a4802e802b01ec37f86f30002021c385852106a2139c2a883cb018e0d7c02b83390ea20214036880d085e023c00a824b019610240fe401587962f9c53d8a79002a07aca38808d012202cc0a3408f832e0b9203dc6ff0e160004379852106a2139c19185510796031c1af805707220e4c5958ecf0ea2092c036862300f63acc4d3880d04ba10bca3d83a525a2226c45483671492521c56740878b5e14cc37d4085880e47e48c880bf217e464c2a28a7a80f7130c17f405783c6015c00083930e12543492b810528e613fa02bc19700020e44379870b0e12015c29c81bd036e06ec3a885510bfe0d7c06392df065e08a48fc950d01fa0aac1e581a120263c9c7529193232a03ac8ac40578a7204943a8402d8e3650d2000c02d00ae14e4000832507821bcc37f837d0bfe14dc19183af076614cc3a886fb07ca17c4677860d0ffe071c52586372c6a179c02186ad03f61204393405f8cbe19ac34d40398a72156c3a8402d8dfe16bc02b807d00021c24016805f0e9214c439f873d0bfe2d04a5783b30072485c57389ef01b600ac17696ad049a16646f8405f80ae0004379809d005a1bfc2d7807d00021d445a0921715ce036c2ad83e4805b015c0008535005a1d4202bc3e10001010e3b99870807317ac9d3402d8ab20f9200acf6b1f3e15147ce4003944a085c05f4001802a000c1a18001005a447c677802f8dfe1cfc29a85390b5e137c1908a24805b1bcc37f8248802b00043a8400380022d0400a802d032e000cc4a93ad0ea2485c29a80d715cd000e0008002805b00043a880298a7201f200ad42500071cfc3a84001810e1bfc38587090052010c0179473295e2d04a9c83bd0776116c19a802d015625ec31d8637175e065c1928533038a11049cd8ed500be0e8460a8001002a000c04c8eaf23a10056609801502f21e7c3d68039215e023c8b64039846e48f49a78ffc802b419411b9056800711fc00187690029000e832904908fe183a000cc151daa017ca3983bd2a720e8432686e1000200e4001805708fe4acca5487970ac256ecbe580852f6601ea042d3971f85015e122823b20a5000e08881790f421e5440a800303e215842e082450476304cb5f91268073115c22c91c680071e8c3d080d108fe03143b4824521e9000660a8ed500be54e41d0864d0dc2021406180010ac256ecbe5800302f2015c3d140039d963ee47de8fb51f6e09fc0c540018b8252a442e80390002000c3ce817d1e7d030e22c8457205d0216122823b1fe1015e60a864d0dc24c1403688dd00ae024cbd980848157553405a4085a02a3d2c7f48eeb1fb20d140644057982a015c7f78fed1f9a3d0c2a2931880f701247be808500ae01ec7aa40859dae414482f82410c1d01ee024805702de4132021cb410cbe095c3b8402f8e12021ca3a947300522d041de83bb066a00b49cd824b079e1d245288029010e1c24a3983bd066a4e6ca9c930500da0eec1f386f30dfe1c2c2738419101a22f4217802f0ef2180c0218c0d11421d6c85d4043959e2af413e8a48805f14dcc148088805b06f490b40298de600a437f8709010e1c2c3a481170bfe12642a48043024a51d4013802d005e0d0ca578b412a1a092c076815914f614cc29b843b14f222f444385bb199a52bc299843b117a2d0433d8085021e07140a94043804e2d0405840299682021c38480430c7a030c014807b2afe486203dc07b0186010c08b8343010e1d2438580ab0c7a54f4176824d1be217fa055d4af16820d24029824b02b203bc53d407b808601ec33582d080f71d242048117008618f42ff81c500f5010e08b8343010e1d243858709080e47e409780c3232a4644a578b41006200a402180850c7618dc06c940f087a3c9c89d81a1231e121497a4085863e486421195950109010e014919522b209148c880f323261154a578b410c9a09e430d954d0c020ab4103863701b2052c05592150086302c60a8f9b03420ec2097c117024b197c1ca4117810e1c24a3993a502be0514a5780530bfa0d0c3a4870b0bfe045c20391f91af2137c8c8919320de42fc13c86530a8a05ec75241178bf20b4416984df038e2c0c99680efa32233548c940c3866e17fa043c0871682030c29b84c8818719a432e80c3068611d41e740c3822e1d24a5886ff0de61bec334865d08de021c33a8125265a10248ac90bf202603bc2ff8409265a07dc19b80ed022a56f406180bf20de120ca0f8f26824b045c3a494b10dfe1bcc37d86690cba11bc33a837d08ea157c1398175260a1034a03806d034217fc19184df15b22b7c568856915c9045e5a080870a5e1322076c3370812045408b84df1035021e38586ff0de6021c23186df09cd02be2ee83cf28be29ba04bc0af053a025c80b40098a020022072cd31012e64ba041c6bf07f2482c0f288a3033e1b1203acc25079a31c202ac32507c20cfc00c404bafee012c137982f07ce0cb4bef93f30782148436a86bd015201f402a920d0a86157403a81cf18fe31dc15a92931086228430c875b10b2) (ReplayFast.packedGroup 6 0x88402240ef97fe14c464b8751009a324c64a86a50d96314c30986e7287e317c1fc853700f9013636b86b30a46642c217852f009900c61968364805b00b429886d30e8e191462c802d113a14c4636802d0a621b4c2ca8b7f005a14c436987470c8a165444e8c67095614e403e8031013f02f422f40318e8e19147e2859500fa4e149c0812c805b00c429c802d00fa14c4003889d108500b603e889d0da61d1c322802d01de14c400392db263e027c08b91ac81df4b6c44e8531067a00c601880ee818b031478340ef8da6642c359802d0a621d1c2fe85f50b2a227496d89750df603bc0848035057e12d2084c6b30e1e642c12d94f724da0c649d9930f041a031c1594087837651f2018c02d0a621b4c3a386450b2a227496d96af08861104a8480310e2e5fbca7b8d5c805b14c436987470c8a165496d810f000e00b45d08b930856021c445885b25ae15545c840878b42168c0848b9e805b14c408780070da61d1c310859525b600b45bb8087023604943168118824b12ac5d48b6f078e18b4880411b810e1b4c2ca8531021e001c96d86bb0e1e16845c28119895607d43ef888a810f1b4c2ca802d16ee14c408780070e8e191431092db172e021c5b586bb06761c4c0b286fb01df4e3c8d64087800e021c36685571736181c369975d0c52225c96585850a721acc2438380810f16842d18109172900b608785310da61d1c32285fd0b2a14e4016807d173612ac1df98a1010d00b608786d30e8e19142ca8b8f021e181c36985510a7214c400387470c8a17f42ca92db07760efc1e0869931421ca419d8307010e22547018ae1005a2b6a043c08728fa03ba087c6d30b2a22745c340efa70a3d4a057c3c1285202ba06ac24b0089030e01380d481170214200933680d701ac12c4055896612ac653405383c6014c291984080a7541c08786f9018603bc89f805301161be426b969b2a1a53f4022805502b603dc50c91f9007a00641a6852081171be406180ef2d36212c045411798da10ac62f410f8186043c37c8f830bfa5a6c077816b1096495ca7e808b008a005c1928191202d043e15e940881df1c349ad40c381865432076c25303e503ae2e1839f29ce5e02074c271070503860d9846d01c1036687594391e61035e1f1855107c903461f2801880ef01dc61040c9adb2138c24c40c59e76151479c4045808a29e201dc03b10d1030e38594a2808b01145378a85150e030c52580c51c8e28ea062c0c3149629bc5428045150e1b244f588a123d61ba4528875b114620fc1f884e927de29f427285a114f6031453192b91502279454140c589ca16845428a6f0d121a9408d8a830e42279439b8a8124524b32061c04514f6031406180d100262a0a062c045150e2a143a88a810356056c94186491d0e0314450404594f603240678a8101ae011454180d102b5035e29c8a250192033c5408a8514de1d2454186a501a228ec9648a6481a32a141328a750c0214fc53b40c9819e2a0429c8a2509d2078c06480d1008a056c179861b01d2101409640d194f628943a48a8314ea292c54289d10a6a29da064ca4b0a72033c5408a7b09d203443a48a830a26289453798a70a6a032453b40d18a7228940678a8114f6292c31c80451506144c0ad861b0a6a0814c718a76819f14d40a440c989060adcc35886328fa3f1a062c75b27b9004e02287490026292c2ad80450e92030e54383cb14de2994c5c8a3a80272a1400982790dc219345378a6501860f1cc9686330d964a6445481b10432086c3ae8a7e81874d34968889b11524a64a2d8a928027056453783cb018603145368013147103169a692d111524a6454340c3959e291c53586330ff901160ad80c501860112062c61b04f229bc0618a4b04c61b8432683f1150a299454386cb253218cc67b88a511521f340d8935d043629fa061c55b02b502ae0428280814719343aa8018813b193404e40a19e9a0ea204fc3ef185902660f3819b2072079c0cd81a91ded023e37f85ae810f04b4a3f8ed8810b1b6c04c84d101321b4c3a180870db2026463b8bf9032e021436d869d27320edca0e808f1701026604c80850da6027c2898c00813f026429c809f14ca028c0f180a08147073c57640a18e7243c204fc09f0db6001c04c840b17fd027e04c8b430da6021404f853915da300453281372911027e04c8c02813b1d540e840998e8614e439c80850da61a7434a9465077200345128a4b026214d41fa8015204e0634096409188024fa4192408fb1ca3fda00ac015077d021e0068a7a810b1b6c369869d010a023c5bf4085810e1b6c0488b4d0c2a1b4c63786a50db231ac5fb8695056e097c042809907821c9444b87c925963facbe485a118d25d440fd82891896028c53c40998db60244043809d0db62fdc36c8c6b04360adc0488b4d010e1a7439d83b731ca00a41fa8099227502765a6801901330f5453c4091810e1b6c3698c6f0db231ac5fb869d0d2a02445bf808d18da186c04c874327f102661e083db177a29e4a1188953192028463440918da61b6c34e808fa732003453c408d8436161a043c6db18e102163aa80ce80f70f941e7801880db0cc408c40578e2a000438740398e9e0062017cac9151e2a9429f8a9a80375e34155991730fa627c235809e802b09bc9f540038796137a000c6f30dfe00041c88057002a)))) (q (q (ReplayFast.packedGroup 6 0x41b485e90111e4a04440718093137e5b32012c083004a14e43a740258106022cbfb827914ee29ec54283ab004a0b1c53a408b800e022a041d7f7072e039c53d8a5100fa078c0f690bd241a009453281a91506020c543800701a251b405580c1040a4f3a041c07d250a07e42a2948f0bca020a0f6d8df03ce1d3a0d4ca77039e316a031ca851506018c53e40b78e7e04ea04ec46b2a4d02461f0809080b75dc402d972a812307d405b8343013a024403e81f709be10d412580bf03da40f40d495411df107de048873f081107d61a1801883e71b4c0aa990a83db0274048807d039e48340f68f8507c2006439f809107c201f404e8c2702e23e1483783eb17f107b6048809d1f0a07b4356807d03e60c9c13682cb3146184c65941f380fa311c3568c210c265f0c5f841ed80fa2edc8ef8bda813b01142988a6f14a2024404e8a85078e1ab4009832700fa2a1c54183f3061902de04881e2813b2a140228a6f14a2024403e826d013a14bc05b8a92813b14c40224091864a14cc022408d80fa07cc0fd81fd03ee02441f386bb0276076401a921103da005417c8b430d96565c45188a110621d6c0468b4d27e24fbc57d86870d122e0c0e881f516a61b542e284f90b39023619687f901522d4c046809c83db02440f6803483ef01f41fe81f303ed07f60fd807d03fa0ff461841fd83e6017a0fdc1f3074207de09d815a83eb565c45187e3114a4b2c3658e43043610cc327837b09e234ea0f9c0070e7e056a0f8c14502be1012073c17326f1001e326800680bf1934073402f80be00ba045c08b005d03ae075802e83a319340e8401b803600ba0f5c22b005d079e205802e83cb09540174013802600ba021c043005d0396072802e8327064c01741e1883e00ba053c0a7005d0776267802e820f041c0174081810200ba090c64d0241076e0ee802e81f3193407c40f58c9a03d2032c065005d037e06f802e819b033401741d98c9a0d020e9c7ff005d072e1cf802e83830c2401741b188e600ba065c0cb005d06b6308802e835717840174005800a00ba0d3c3dd005d0686a69802e833f1de401740dd81ba00ba0cdc753005d0666698802e83231374017418f8c9a1aba0c6c5b7005d062e306802e83131a7c0174181a8e600ba05cc0b9005d05f6300802e82f71934c31417983c200ba0bbc9e5005d05d6326964482df1934cc9416792f600ba0b2c8bd005d01ce039802e82bf156c017415d8ab200ba0acd54d005d054e32697b082a35bf4017414b8c9a571a0a3d331005d051644e802e8287193443041418b8600ba09ec5cf005d04ee3268750826f1724017412f8e9200ba093c671005d0496331802e823f196c017411d8cae00ba08dc63d005d042e31d802e81a318e401740c38c6e00ba060c61b005d02f630c802e813f174c01740998c9a192a048c64d0631023e18a802e805b0c4c01740298cfe00ba012c6a5167d00560128a4b064a0cb4014888f23b600540548b7e80532e2c525832529125fdc59c4015802a00945bc8b8d2706647a012c01504aa292a00ac007005e292c5c68b8b0a6613d45bf40078a72078c0428535098e001c29885513062628416181ca800f001c1ff8a4b005e131c5c7873f0013078c0ef9433250e01f2003c2b700120c64bfb93b3002a001ca7f94f728ce1d540178029004a01f2014c73f000d0096bfb945f3062009416e937d30450096c188ae7066a04ea00ac2b700120c64bfb82f70a82024417a802f004a042a004c889000e1cfc01480150a720024c4a85310285002600387550a72023c004802f00fa1b8415b83c10a6a14c4bea8863165612b40a4802d18b6339c631402d82a20bec17e80bd1e5a3cdc7918f0107ea0e340e787ef13723134b4e80c0805300a4573802f032e0adc575802d1ea5021e1e784de805b14d425640238aa260c200ac0070052005439f9731165d0056003873f0052065c0f182b7013200b429d801501b61a6403f8022805b05040a1807f018500962f883250c0e554444b884f089e29da003c007005a1004298853500fa0adc01784c7095a009404f8bf4804b00bc25684c700fa0adc0128c59026233a4967845e804b00bc25684c700fa0adc04f40078a6a046c0178531000e0adc0688025064a100407c8333072e4de4118918522720b2415f8f25006a021ca7c8d96804b034429a8025023614c415b807d005e05cc003811d03c600bc16f8d55043a1d1406d9385040a069c30f411d872e0504a3f8fc503b1034608d8126804b046c15b80d10049046e042855081a3233406841198c0a047a08bcec109190426381810882270f9c727410f832e04f2084c6f7054103be091910e805f045c63c802f022601f40848c95021e324c352872311321d7c44791db01de2ffca2693e119a1044e08b802f021e32540848c930d4a2ffc5658113291d00be0848c9518f2043c64980ef0a6a046c08c8109192603bc01741198d4a63fc08c411b822e01f208cd3e10d5e4b7208bc0ef01a6042464980ef192a14dc6368c530a7e317a087ca671929042608788430211043e03e81090a7203bc29b8c6d021e154464b82c318a6317c36a99631915043e63685370a72325464b8c5318be38245e24109985a03bc636810900fa32545ff80ef0212070463c8045035a249a084c1090a7230b464a8bff023a325a084cc9501de) (q (ReplayFast.packedGroup 6 0x2241d785cb044a17ac00484b70c3e073c35c8c4108aa422c01d85d128c10046018809102461b4c09d8010807b01f4018803d000204ec05b80070da60b7402685310a6a024434786bb15ce3d4c38a80fb013900f603e80311ca255046aa890d009e00f202ec0b50d6601fc2b2404f800e1b4c3d48090807b01f47289541025a00c420480ab081a0ebc13482a90aba02a42a1401183c60042018c03d00621acc02780070276017436082a10e1d017601e8073009e001c09d86d72b62018c0258324809f00f401886b301220d44027805d0109013e018803d012204d4018803d01220d44359804f00bb1b4c21c404f809e00c401e809106a201ccc9680110a4218940c283cb04f202441be86bd0dae1b5437c86f701a656c403a847f097e13940ea9283196a229445188a1109e1f8c8f5875b07ae30c44e98c03075a4bec6478c8706560ddc08c81d72875013e1e58031007a02441a886b301da01cc84b84390da61b5c36a86f90dee64b4ad8807521e213948798fe309da013c1e6911c809f30c4601832b191e21f42b18c86806301740278085006264b431283cb00ce0c9429980d300ea4a0c45288a1114e14dc427875b0ebe01c41e6860727de09ac614407198c647ec62a405d809e0214018805d070e300a02ec04f010a061403383250d7600f409d805d20da3f2c1b9807120b100c60338325032e00f4027813b00ba5f5c01894e700ee0164bfb808c80ef013c0428067064a300c1ea97f71685019e01e804f027601740398062802301f4996840931b20042027c073007a1b8400386d301221aec0f981550e2a14e403e943300ce013c0568bed16e2300c30380a080cf01f40488339241a0db40e783cd02e214c45fc8c6707d61b4409880672012406c41d87e0809f01f4003804f17da300c0b883cd2079013e0038091015e0f2c0bf80b7009e5c6c03b807d07d60f34086853118e102be8598fd506e202dc85f40ad880a381c0274073802e078a038c4d703661c4c38b89a906c900f605781e300e6065c19280ad064a02bcbfb80732a0a212c06681e924ae01c407b8539027664b40de822700790336192816b0726491429c813b0365031e00383ca815f01cc12586b302ea2e9c026813b19f102b604681fe80e7021429a972f009a14e40f18bd8808b61548c0400fa4ca14d4006853109a20bd4048800b008a5cbc0568073001e550470c4083864a0f6c04140ab87ca027e02583e2812b04ec6aa405580aa05ea049ccf92866018a044c07d04c231f415a8c7e810f609c0e0408382be101a01bc013064a1544c1380150daa542c4ba8d5c803f39140ed8a21094a0604c1191411d5e0efc1b481130422379400f9499034a535413c80370f65020617584ab1aba316463184f51739018e009809500f9013629a8045895a002a009ca850126013400980450e5a021c031804d00260114049808314f21b241c588a10eb6078c1e0872d010e233419680810e9e000492284e1028e4f72041c093009a020c04f86e50715020e0268013008a024c396808700c628ea026c089009a022430a80830d4a2a0a041c09300260114044872d0e9e020c19682132fbe292c3198681010e0f0405781bd010102260098a790026011429b80ab01261cb451d8a77270622843ad91ef14a20cb4c1385210daa0222055c0930d92004c022872d010e5fdc0c5815714a21ccc35688a10eb64e1c53a404d802601140128a3a8027024c04380ab1506004c36b86b30a4601342a8805714ca294453a8137024a1ab4309892914fe4a54525819103f102ae049872d0dc21a943a78083050e1fe453f8a75257e14cc0fc409f81261b2c5324093810e002c5434087950a024c53c8093008a021c04f928311421d6c055955114a20cb4bfb80f504de0ef2055c3c11221027e0498045000e2a1a049c52f0291021e067813a810b04ec00c407b819a027c0bc40738e9e637c005c00b010a1b6c02286d30a7207aa005c0d100f601cc05e800b0a6214d429c81e300fa03740228551095200941cb80e7079e081406b941d1c19002e03d86b7087202f4068808701220cbc19881dd0126002c055838304ee108416884170a6214d40d540ab80f602f4068808703ba09c49b240878d6e10e405e83b508dd01ee444853900fa14d429880ab012201ec043812f028a1acc243810728da17dc5a081e701b60f3c06c4087812214e429880250106021c06b873f283901ee05588890a7201f4298890d00f6020c9b380e70e7e067203dc0ab012204bc0f3807a810f021c39f808381060242043c0910a7201f40a2802501ae021a055c6bb0aa2031c29880450a72035426b80aa81ab154402286bb08720cbc0f180dd025e42340f8994101ae0d8a063c0e30d7610e42a880c706a2139c02980d10a6203540b68045034e0654014812f01b9038e35d8439065e1544406853109c2134c29c804500fa038c06381e301ba0354087800102ca037c2dd80ff2a8207c4bd581b10809038e29c86bb0157041c0f540938db203440e580bd028203ac35b81ad0872108404884e50b7e0e0c07482e70135022e0a696bf089613c4a314083804a01ea031c2690182067a012d7f702e609a40128063000e05f2031c0250106292cbfb8a5104d205f4a1080630755020e01284832fee0e8415b80e7072e1d3c0ab8403081a065c0de81c3038a) (ReplayFast.packedGroup 6 0x47e42039635038e00740038029046a1bd40da401d82023844b9684e6802b001c005400f814e015a004c00f0012001c1f283e30016012a007c00d0013001c00780dd0006003c004800119f10026001800f049651dcbd58005001250c40038363002a1f3c09780b90326101c8fc80be802b04f4a60400f8012000c003884b003a003c07e94fd2a1a491472e813d3045003e0038015003a008c4258005001250c4001800f023600940008e5d017a11ba012c0070236007442580090d760014001806500a66804a86818d01ee4964177402381a204bc3698f82803b001400494310796001c0058038802b000c0dc948128ee01f400280092862001c06e83cb00ba0362004c325000606e40488005077a0cd419283cf00fa51dca4080b52b0a0362002c0030bf217f40048015000a177c1254005802a0f9400a8005000e0074097809e803b0054003801d2f56039200ec0090006394200ac0090bfa001c0e9815f002a0a54005801b8006101c8fc8dc6802b001c2fe81d301220024002800304960a3c1498069034e0e4c00e801a801f000c20383cb1755002600381e3001e00241f180ca8013003c004800303c606f40dd884b04de0054885887b1c62053c08b94d51d86061c747400f800e0014001800f03c606f40dd81b7032e212c09785fd04f2074c0af837923f201cc14a8291051a5ff4a6a94a506160c0c3ea87d10f121dec01181a5129a3b1c7748f09007e3c82011c0072a1a1c240828158803b1c240ac400f8bfa001c00781d30122008c0129a01003a4912012c00703320784bbd87f48047001c2fe81d301220a44146819903c25dec0e68368801f00cc00783e30bfa001c139826f065a212c43d815103c24ba2007c007001e68040f0400f800e212c0324005800a078c00381e4801303f49f34005800e0372001c0070012003c06e8005025e135c001840902ce10341378001014e074cc1180ab198d000e0048007001e03740029433004601f45738007025e1b5c37785430216126c0c481590302405cc17800280470024003800f01ba0014011800100fa0064a198ae709ae154438a81272a82048c07780028047003c004943300fa2b9c00380dd000a135c04898310d3a04543d2939b00fe608c82383b3014d006634a86990d76008c048401185be01f2002c00f001250cc03e82df0012001c00780dd004a006401384d700b600142a181af0dae0044c8540058012001c00780dd0032009c048800502ba17e435984b10d3a0f941de40278012001c00780dd004a0064013840d05d2135c09587190e2e01ec2a1402786a20d6c17840258da6135c35981ee8033002403e94331aaa003e0f18009800e0c94004835b0195002629995b10a6e001c005800901ba0c94065836106aa04a426b84e10096003c1f180830182057c0e3963500f25abc099869b005e047c38b4011800e00040848028801359740b19257064a001c0f280cb001614dc299836106aa04a4270800f0096541400483e30882030403c8132801f1b542904009864a021c003c009001a0044b4d8025000e002400798df08520062007c009014600940089353001e300c0138025000e0244008800903c6637cc20884b034606dc07c822d00b1003e0128007079a308c0048025000e003c57d88990ebe00440e484ab0a99009e0638025804e00941928011037a00240069429024206ec944884b02b6068c214992d0eae1afc1758d5d02262ddc15d8200804f00240128325002206f4006942902424a2492b8429325a058c02384af25f500960f180118022002400698df0125004629c800931be00340b9802502b65f5c008402580120034c6f801902e65fdcc968429095e0f22008c0072512009402f81d9095e0742004c03b00120c9435d82d900120c9435d8031002200dc09d802706b6135c38986d50e2e058c92b95b101a60f0437080412a1200d4026804f032e474c0de8048809f063c02a8911195101360c180508093472c81891b1231213c409c40418a6e002201bc011006200240cb832501a6009c1ad804d2b620d8401d86e10a4214dc26b804b09c2056c36a972f146a1c5c9fd85910696365c020816f2a12044402480f1006e172c037808b21cd00de36e95410176026476a80c51eb60adc3d340278022009c01b813b1ca100de013803b002204ec01b95992ef6149c6424037802204ec013803b00120c9401b8393340207a408286b9190900de01d8009064a0da435d87170e262ec436a8037041a541460f40378012065c192808d00620f8c0dd8036804f00ec0048325032e00c401380fd30aa018a013c03b00120c9435d804f004e05a41b4402780120c940cb80310546587c04681c702c204fc01380b2809f002419286bb009e052c273406386d20a8c04693e7202d013e0088031009e04ec38b81431465013e01d8009064a00c4027961f0d720da2027c03b00120c945d880d300221aec0cb8031009a14dc21c86b90daa0da472282a3011a054c04081de809b004409d403d8d3a148c0da403b80120c94018834d002204ec34e87a901c20d5401e8e511ada00ec0ef403d80120c94018801102760d54a7e977b32c200ee29b84ac802314e4004c1e3006200f400480110dae001c064813b0e31002601e943300fa00c41e086e10022001c09d80950156150c16f9541093e128424d82a509ae))) (q (q (ReplayFast.packedGroup 3 0x58d405f81c7230200f4c11400f8012005435d800701ba004409780c1000a067c36b8523001d005600380dd002204bc00480c1000a0c940cf86d70a46008c2068019001d004600380dd00460024060800500220054192809100fa01ac00e8025033d007600381e7001100560038009005a023cbfb80150da6018406f40158012000c00381a1003647e404b80be8023001c06e80230012030400280030336005400897f723f2101c05f81bf0039004600380dd002a008c00480c1000a0c940cf840d0a461b5c00c87d7002100962068ae700320ae200ec01d033d008e003815f00110076069801500125fdc35d80030036) (ReplayFast.packedGroup 2 0x541406082af1db65ff41ac8209041a03cc2378533001a030c0dd81b70882026c03680a509a6007c08e8a94801f002400081e3064a5fdca828007000603f4a7e80b1005607940658177008a108c34e80208003001c06e8011002a003c00497f70d7600040028007001205f40978003014e057c00d91f9080e)) (q (ReplayFast.packedGroup 1 0x140018007001668040819599052e0da434e81e500860f0a005c003001200040f183252fee008c003800b080e003c8fc800502fa2c5c77681971096) (ReplayFast.packedGroup 0 0x130002078c00b800f001200040f183252a0a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40824 : (runProg 6 (evenMask 217) (s40824,get4 s40824 0) p40824).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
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
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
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
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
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
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h32 h64 h78 h91 h96 h106 h109 h110 h111
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u105 := (R u111 (R u110 (R u109 Z2322 109) 110) 111)
  have u101 := (R u111 (R u110 (R u109 Z2323 109) 110) 111)
  have u77 := (R u111 (R u110 (R u109 Z2325 109) 110) 111)
  have u46 := (R u110 Z2348 110)
  have u112 := (R u110 (R u109 (R u106 Z2375 106) 109) 110)
  have u102 := (R u110 (R u109 (R u106 Z2379 106) 109) 110)
  have u126 := (R u110 (R u109 (R u106 Z2380 106) 109) 110)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s40824 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,Z7228,(R u1 Z4 1)⟩,⟨Z887,(R (R Z4668 u112 112) u126 126),Z887,Z887⟩,⟨Z1595,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1595,Z1595⟩,⟨(R (R u117 (R Z2752 u101 101) 117) u125 125),Z6570,(R (R u117 (R Z2752 u101 101) 117) u125 125),(R (R u117 (R Z2752 u101 101) 117) u125 125)⟩⟩,⟨⟨(R u68 Z169 68),Z3841,(R (R Z7369 u64 64) u77 77),(R u68 Z169 68)⟩,⟨Z1088,(R (R (R Z4834 u32 32) u78 78) u96 96),Z1088,Z1088⟩,⟨(R Z1950 u46 46),(R (R Z5638 u32 32) u96 96),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2911,Z6791,Z2911,Z2911⟩⟩,⟨⟨(R u68 Z373 68),Z4106,Z7510,(R u68 Z373 68)⟩,⟨(R Z1203 u32 32),(R (R Z4982 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u111 Z2222 111),Z5974,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3092,Z6940,Z3092,Z3092⟩⟩,⟨⟨Z653,(R (R Z4344 u91 91) u112 112),Z7699,Z653⟩,⟨Z1397,(R (R (R Z5240 u32 32) u96 96) u112 112),Z1397,Z1397⟩,⟨Z2613,(R Z6262 u77 77),Z2613,Z2613⟩,⟨Z3386,(R Z7094 u64 64),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3677,Z7259,(R u65 Z24 65)⟩,⟨Z941,(R Z4722 u126 126),Z941,Z941⟩,⟨(R u106 Z1746 106),(R (R (R Z5509 u32 32) u96 96) u102 102),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2806,Z6654,Z2806,Z2806⟩⟩,⟨⟨Z244,Z3882,Z7421,Z244⟩,⟨Z1118,(R (R Z4869 u78 78) u112 112),Z1118,Z1118⟩,⟨(R u111 Z2023 111),(R (R Z5656 u102 102) u112 112),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),Z6830,(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩⟩,⟨⟨(R Z464 u42 42),Z4166,Z7567,(R Z464 u42 42)⟩,⟨(R Z1234 u96 96),Z5009,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u106 Z2270 106),Z6046,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3176,Z6983,Z3176,Z3176⟩⟩,⟨⟨Z711,Z4410,Z7757,Z711⟩,⟨Z1447,(R Z5293 u112 112),Z1447,Z1447⟩,⟨Z2666,Z6342,Z2666,Z2666⟩,⟨Z3445,(R Z7136 u64 64),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3758,(R Z7299 u77 77),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z986 4),(R Z4763 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1816,(R Z5566 u112 112),Z1816,Z1816⟩,⟨(R u117 Z2844 117),Z6734,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z303,(R Z3994 u78 78),Z7445,Z303⟩,⟨Z1135,(R Z4895 u78 78),Z1135,Z1135⟩,⟨Z2055,(R Z5737 u112 112),Z2055,Z2055⟩,⟨(R u57 Z3001 57),Z6888,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z544 u91 91),Z4218,Z7599,(R Z544 u91 91)⟩,⟨Z1302,(R Z5081 u112 112),Z1302,Z1302⟩,⟨(R u111 Z2447 111),(R Z6106 u77 77),(R u111 Z2447 111),(R u111 Z2447 111)⟩,⟨(R u111 Z3254 111),Z7038,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨(R u111 Z749 111),(R (R Z4450 u32 32) u96 96),Z7810,(R u111 Z749 111)⟩,⟨Z1500,(R (R Z5346 u32 32) u96 96),Z1500,Z1500⟩,⟨Z2692,Z6414,Z2692,Z2692⟩,⟨Z3501,(R Z7180 u77 77),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3795,(R Z7337 u77 77),(R u4 Z153 4)⟩,⟨(R u53 Z1032 53),(R Z4798 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1854 68),(R (R Z5605 u32 32) u96 96),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2895,(R Z6768 u77 77),Z2895,Z2895⟩⟩,⟨⟨(R u4 Z335 4),(R Z4039 u78 78),Z7468,(R u4 Z335 4)⟩,⟨Z1169,Z4932,Z1169,Z1169⟩,⟨(R u110 (R u106 Z2180 106) 110),(R (R Z5848 u112 112) u126 126),(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨Z3052,(R Z6917 u77 77),Z3052,Z3052⟩⟩,⟨⟨(R u68 Z581 68),Z4290,Z7654,(R u68 Z581 68)⟩,⟨Z1331,Z5145,Z1331,Z1331⟩,⟨Z2560,Z6178,Z2560,Z2560⟩,⟨Z3339,(R Z7066 u77 77),Z3339,Z3339⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z4498 u102 102),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R (R (R Z1549 u78 78) u96 96) u126 126),Z5405,(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R (R Z1549 u78 78) u96 96) u126 126)⟩,⟨Z2718,Z6498,Z2718,Z2718⟩,⟨Z3574,Z7200,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3635,Z7238,(R u1 Z9 1)⟩,⟨Z895,Z4676,Z895,Z895⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z5457 u91 91) u112 112),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u53 Z2756 53),Z6582,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3861,Z7398,(R u68 Z173 68)⟩,⟨Z1101,(R (R Z4838 u78 78) u102 102),Z1101,Z1101⟩,⟨Z1990,(R (R Z5642 u32 32) u96 96),Z1990,Z1990⟩,⟨(R u57 Z2918 57),Z6798,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z384,Z4126,Z7516,Z384⟩,⟨Z1209,(R (R Z4987 u32 32) u96 96),Z1209,Z1209⟩,⟨(R u111 Z2234 111),Z5990,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3096,Z6950,Z3096,Z3096⟩⟩,⟨⟨Z658,(R Z4354 u91 91),(R Z7722 u64 64),Z658⟩,⟨(R Z1417 u32 32),(R (R Z5244 u32 32) u96 96),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2639,(R Z6286 u77 77),Z2639,Z2639⟩,⟨Z3415,Z7108,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3684,Z7272,(R u65 Z29 65)⟩,⟨(R Z964 u91 91),(R Z4740 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1773,(R (R Z5515 u32 32) u96 96),Z1773,Z1773⟩,⟨(R u53 Z2810 53),Z6682,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z251,Z3886,Z7425,Z251⟩,⟨Z1122,(R (R Z4874 u78 78) u126 126),Z1122,Z1122⟩,⟨Z2033,(R Z5662 u102 102),Z2033,Z2033⟩,⟨(R u57 Z2950 57),Z6842,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u106 Z476 106),Z4178,Z7573,(R u106 Z476 106)⟩,⟨(R u57 Z1245 57),(R Z5038 u112 112),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u106 Z2282 106),Z6062,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6995,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z719,(R (R Z4425 u32 32) u96 96),(R Z7775 u64 64),Z719⟩,⟨Z1471,(R Z5305 u126 126),Z1471,Z1471⟩,⟨Z2670,Z6358,Z2670,Z2670⟩,⟨Z3465,(R Z7157 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3762,(R Z7305 u77 77),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z999 68),(R Z4767 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1825 4),(R (R (R Z5587 u32 32) u96 96) u102 102),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2848 117),Z6739,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z311,(R (R (R Z3999 u32 32) u78 78) u96 96),(R Z7452 u64 64),Z311⟩,⟨Z1146,(R (R Z4899 u78 78) u126 126),Z1146,Z1146⟩,⟨(R (R Z2078 u102 102) u112 112),(R Z5797 u112 112),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R u57 Z3011 57),(R Z6900 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4230,(R Z7622 u64 64),(R u4 Z551 4)⟩,⟨Z1311,(R Z5108 u112 112),Z1311,Z1311⟩,⟨(R (R Z2476 u46 46) u47 47),Z6122,(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨Z3295,Z7044,Z3295,Z3295⟩⟩,⟨⟨Z758,(R (R Z4457 u32 32) u96 96),Z7821,Z758⟩,⟨Z1508,(R (R (R Z5350 u32 32) u96 96) u126 126),Z1508,Z1508⟩,⟨Z2697,Z6426,Z2697,Z2697⟩,⟨Z3531,(R Z7186 u77 77),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3803,(R Z7343 u77 77),(R u4 Z157 4)⟩,⟨(R u117 Z1058 117),(R (R Z4810 u78 78) u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1862 68),(R (R Z5619 u32 32) u96 96),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2899,(R Z6774 u77 77),Z2899,Z2899⟩⟩,⟨⟨(R u4 Z345 4),Z4052,Z7474,(R u4 Z345 4)⟩,⟨Z1175,(R (R Z4939 u32 32) u96 96),Z1175,Z1175⟩,⟨Z2189,Z5856,Z2189,Z2189⟩,⟨(R Z3074 u64 64),(R Z6923 u77 77),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),Z4302,(R Z7666 u64 64),(R u68 Z589 68)⟩,⟨Z1338,(R (R Z5195 u32 32) u96 96),Z1338,Z1338⟩,⟨Z2582,Z6198,Z2582,Z2582⟩,⟨Z3353,Z7071,Z3353,Z3353⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z4529,(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1564,Z5411,Z1564,Z1564⟩,⟨(R u53 Z2726 53),Z6514,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3581,Z7207,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3642,(R Z7247 u64 64),(R u1 Z14 1)⟩,⟨Z913,Z4683,Z913,Z913⟩,⟨Z1659,(R (R Z5489 u91 91) u112 112),Z1659,Z1659⟩,⟨(R u53 Z2760 53),Z6606,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3874,Z7402,(R u1 Z180 1)⟩,⟨Z1107,(R (R (R Z4847 u78 78) u102 102) u126 126),Z1107,Z1107⟩,⟨(R Z2002 u47 47),(R (R Z5646 u32 32) u96 96),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u57 Z2928 57),Z6809,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4137 u32 32) u96 96),Z7525,(R u1 Z398 1)⟩,⟨Z1218,(R Z4991 u102 102),Z1218,Z1218⟩,⟨Z2247,Z6006,Z2247,Z2247⟩,⟨Z3100,Z6965,Z3100,Z3100⟩⟩,⟨⟨Z666,(R (R Z4369 u32 32) u96 96),Z7735,Z666⟩,⟨Z1435,(R (R Z5251 u102 102) u112 112),Z1435,Z1435⟩,⟨Z2648,Z6302,Z2648,Z2648⟩,⟨Z3422,Z7118,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3719,(R Z7282 u64 64),(R u65 Z33 65)⟩,⟨(R Z969 u91 91),(R Z4748 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1789,(R (R (R Z5519 u32 32) u96 96) u126 126),Z1789,Z1789⟩,⟨(R u53 Z2820 53),Z6718,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R Z3978 u78 78),(R Z7433 u64 64),(R (R Z276 u78 78) u102 102)⟩,⟨Z1126,(R (R Z4885 u78 78) u112 112),Z1126,Z1126⟩,⟨Z2042,(R (R (R Z5691 u102 102) u112 112) u126 126),Z2042,Z2042⟩,⟨(R u121 Z2974 121),(R Z6855 u64 64),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z512,(R Z4193 u91 91),Z7579,Z512⟩,⟨(R u121 Z1271 121),Z5044,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u111 (R u109 Z2439 109) 111),Z6077,(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,⟨(R Z3233 u64 64),(R Z7008 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z730 u47 47),(R (R Z4434 u32 32) u96 96),(R Z7786 u64 64),(R Z730 u47 47)⟩,⟨Z1475,(R Z5322 u91 91),Z1475,Z1475⟩,⟨Z2675,Z6374,Z2675,Z2675⟩,⟨Z3472,(R Z7172 u64 64),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3780,(R Z7312 u77 77),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1008 68),(R (R (R Z4786 u32 32) u78 78) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1833 4),(R (R (R Z5593 u32 32) u96 96) u102 102),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2880 u64 64),(R Z6747 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z323,(R (R Z4022 u78 78) u112 112),Z7456,Z323⟩,⟨Z1157,Z4904,Z1157,Z1157⟩,⟨(R (R Z2082 u102 102) u112 112),Z5813,(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨(R u57 Z3015 57),Z6905,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4252,Z7634,(R u4 Z560 4)⟩,⟨Z1317,(R (R Z5121 u32 32) u96 96),Z1317,Z1317⟩,⟨(R (R Z2480 u46 46) u64 64),Z6138,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u126 126),(R Z7052 u64 64),(R (R (R Z3314 u96 96) u112 112) u126 126),(R (R (R Z3314 u96 96) u112 112) u126 126)⟩⟩,⟨⟨Z767,(R (R (R Z4462 u32 32) u96 96) u126 126),Z7835,Z767⟩,⟨Z1518,(R Z5366 u112 112),Z1518,Z1518⟩,⟨Z2706,Z6450,Z2706,Z2706⟩,⟨Z3545,Z7190,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3827,(R Z7356 u77 77),(R u68 Z161 68)⟩,⟨(R u117 Z1065 117),(R (R Z4819 u78 78) u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1874 53),(R (R (R Z5623 u32 32) u96 96) u126 126),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2903,Z6780,Z2903,Z2903⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4070 u32 32) u96 96),(R Z7482 u64 64),(R u4 Z352 4)⟩,⟨Z1179,(R (R Z4959 u91 91) u112 112),Z1179,Z1179⟩,⟨Z2198,Z5867,Z2198,Z2198⟩,⟨Z3084,(R Z6927 u77 77),Z3084,Z3084⟩⟩,⟨⟨Z602,Z4310,Z7680,Z602⟩,⟨Z1347,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1347,Z1347⟩,⟨Z2601,Z6214,Z2601,Z2601⟩,⟨Z3373,Z7076,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z845 65),(R Z4546 u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1568,(R (R Z5424 u91 91) u112 112),Z1568,Z1568⟩,⟨(R u53 Z2735 53),Z6538,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3586,Z7215,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,Z7251,(R u65 Z20 65)⟩,⟨Z917,Z4697,Z917,Z917⟩,⟨Z1712,(R Z5494 u91 91),Z1712,Z1712⟩,⟨(R u117 Z2780 117),Z6630,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3878,Z7412,(R u65 Z213 65)⟩,⟨Z1114,(R Z4854 u78 78),Z1114,Z1114⟩,⟨(R u111 Z2011 111),(R (R (R Z5650 u32 32) u96 96) u126 126),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u121 Z2934 121),Z6823,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z436 u77 77) u105 105),Z4146,Z7540,(R (R Z436 u77 77) u105 105)⟩,⟨(R Z1230 u96 96),(R Z5005 u112 112),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R Z2264 u42 42),Z6030,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3104,Z6976,Z3104,Z3104⟩⟩,⟨⟨Z706,(R Z4396 u112 112),Z7742,Z706⟩,⟨(R (R Z1443 u91 91) u96 96),Z5264,(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨Z2660,Z6318,Z2660,Z2660⟩,⟨Z3428,(R Z7127 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3729,(R Z7295 u77 77),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z978 4),(R (R Z4753 u78 78) u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1808,(R Z5528 u102 102),Z1808,Z1808⟩,⟨(R u117 Z2834 117),Z6725,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z289,(R Z3987 u78 78),Z7439,Z289⟩,⟨Z1130,(R Z4890 u78 78),Z1130,Z1130⟩,⟨Z2047,Z5721,Z2047,Z2047⟩,⟨(R u121 Z2981 121),(R Z6883 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z518,(R (R Z4201 u32 32) u96 96),(R Z7587 u64 64),Z518⟩,⟨Z1288,(R (R Z5060 u32 32) u96 96),Z1288,Z1288⟩,⟨(R u111 (R u109 Z2443 109) 111),(R Z6097 u64 64),(R u111 (R u109 Z2443 109) 111),(R u111 (R u109 Z2443 109) 111)⟩,⟨(R u111 Z3243 111),(R Z7026 u64 64),(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩,⟨⟨Z739,(R (R (R Z4443 u32 32) u96 96) u112 112),(R Z7802 u64 64),Z739⟩,⟨(R (R Z1496 u77 77) u125 125),(R (R (R Z5340 u32 32) u96 96) u102 102),(R (R Z1496 u77 77) u125 125),(R (R Z1496 u77 77) u125 125)⟩,⟨Z2681,(R Z6398 u64 64),Z2681,Z2681⟩,⟨Z3493,(R Z7176 u77 77),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3789,(R (R Z7331 u64 64) u77 77),(R u4 Z145 4)⟩,⟨(R u68 Z1015 68),(R Z4794 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1838 4),(R (R Z5599 u32 32) u96 96),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2891,Z6755,Z2891,Z2891⟩⟩,⟨⟨Z330,(R Z4028 u78 78),Z7462,Z330⟩,⟨Z1162,Z4921,Z1162,Z1162⟩,⟨(R u106 Z2176 106),(R Z5842 u112 112),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z3036 121),Z6910,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4266 u102 102),Z7643,(R u4 Z566 4)⟩,⟨Z1325,(R (R Z5126 u32 32) u96 96),Z1325,Z1325⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6162,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3327,(R Z7057 u77 77),Z3327,Z3327⟩⟩,⟨⟨Z780,(R (R Z4466 u32 32) u96 96),Z780,Z780⟩,⟨(R Z1526 u32 32),(R (R Z5401 u112 112) u126 126),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2714,Z6470,Z2714,Z2714⟩,⟨Z3550,Z7194,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3831,(R Z7363 u77 77),(R u68 Z165 68)⟩,⟨Z1076,(R (R (R Z4829 u32 32) u78 78) u96 96),Z1076,Z1076⟩,⟨(R Z1945 u46 46),(R (R (R Z5634 u32 32) u96 96) u112 112),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2907,Z6784,Z2907,Z2907⟩⟩,⟨⟨(R u68 Z366 68),(R Z4093 u112 112),Z7491,(R u68 Z366 68)⟩,⟨Z1186,Z4968,Z1186,Z1186⟩,⟨(R Z2210 u47 47),Z5958,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3088,Z6936,Z3088,Z3088⟩⟩,⟨⟨(R Z622 u45 45),(R (R Z4324 u91 91) u102 102),Z7689,(R Z622 u45 45)⟩,⟨Z1364,(R Z5228 u112 112),Z1364,Z1364⟩,⟨Z2608,(R Z6242 u77 77),Z2608,Z2608⟩,⟨Z3380,Z7084,Z3380,Z3380⟩⟩,⟨⟨Z859,(R Z4652 u112 112),Z859,Z859⟩,⟨Z1572,(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),Z1572,Z1572⟩,⟨(R u117 Z2741 117),Z6562,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3594,Z7220,Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,Z7229,(R u1 Z5 1)⟩,⟨Z888,(R Z4669 u112 112),Z888,Z888⟩,⟨Z1599,(R (R (R (R Z5441 u32 32) u91 91) u96 96) u126 126),Z1599,Z1599⟩,⟨Z2753,Z6574,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z170 68),Z3854,(R (R Z7387 u64 64) u77 77),(R u68 Z170 68)⟩,⟨Z1090,(R (R (R Z4835 u32 32) u78 78) u96 96),Z1090,Z1090⟩,⟨Z1977,(R (R Z5639 u32 32) u96 96),Z1977,Z1977⟩,⟨(R u57 Z2914 57),(R Z6792 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4118,(R Z7511 u64 64),(R u68 Z377 68)⟩,⟨Z1205,(R (R (R Z4984 u32 32) u96 96) u112 112),Z1205,Z1205⟩,⟨Z2224,Z5978,Z2224,Z2224⟩,⟨Z3093,Z6941,Z3093,Z3093⟩⟩,⟨⟨Z654,(R Z4346 u91 91),Z7700,Z654⟩,⟨Z1398,(R (R Z5241 u32 32) u96 96),Z1398,Z1398⟩,⟨Z2623,(R Z6266 u77 77),Z2623,Z2623⟩,⟨Z3390,Z7095,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3680,Z7260,(R u65 Z25 65)⟩,⟨Z942,(R (R Z4736 u78 78) u91 91),Z942,Z942⟩,⟨(R Z1761 u102 102),(R (R Z5510 u32 32) u96 96),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u53 Z2807 53),Z6666,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z248,Z3883,(R Z7422 u64 64),Z248⟩,⟨Z1119,(R Z4871 u78 78),Z1119,Z1119⟩,⟨(R Z2026 u101 101),(R Z5657 u102 102),(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨Z2946,(R Z6838 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z465 u42 42),Z4170,Z7568,(R Z465 u42 42)⟩,⟨Z1235,Z5025,Z1235,Z1235⟩,⟨(R u106 Z2271 106),Z6050,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6986,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z713,Z4420,(R Z7758 u64 64),Z713⟩,⟨Z1450,(R Z5294 u112 112),Z1450,Z1450⟩,⟨Z2667,(R Z6346 u64 64),Z2667,Z2667⟩,⟨Z3446,Z7139,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3759,(R Z7300 u77 77),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z987 4),(R Z4764 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1817,(R Z5568 u112 112),Z1817,Z1817⟩,⟨(R u117 Z2845 117),Z6735,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z304,(R Z3996 u78 78),Z7447,Z304⟩,⟨Z1136,(R (R Z4896 u78 78) u126 126),Z1136,Z1136⟩,⟨Z2062,Z5740,Z2062,Z2062⟩,⟨(R u57 Z3002 57),Z6889,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z545 u91 91),Z4220,Z7600,(R Z545 u91 91)⟩,⟨Z1304,(R (R (R Z5089 u32 32) u91 91) u96 96),Z1304,Z1304⟩,⟨(R (R u111 Z2452 111) u112 112),Z6110,(R (R u111 Z2452 111) u112 112),(R (R u111 Z2452 111) u112 112)⟩,⟨(R u111 Z3256 111),Z7039,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R u111 Z750 111),(R (R Z4452 u32 32) u96 96),(R Z7811 u64 64),(R u111 Z750 111)⟩,⟨Z1505,(R (R Z5347 u32 32) u96 96),Z1505,Z1505⟩,⟨Z2693,Z6418,Z2693,Z2693⟩,⟨Z3503,(R Z7181 u77 77),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3797,(R Z7338 u77 77),(R u4 Z154 4)⟩,⟨(R u53 Z1038 53),(R (R Z4799 u78 78) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1857 68),(R (R (R Z5606 u32 32) u96 96) u126 126),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2896,(R Z6769 u77 77),Z2896,Z2896⟩⟩,⟨⟨(R u4 Z339 4),(R Z4040 u78 78),Z7469,(R u4 Z339 4)⟩,⟨Z1172,Z4934,Z1172,Z1172⟩,⟨(R u110 (R u106 Z2181 106) 110),(R Z5849 u112 112),(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨Z3066,(R Z6919 u77 77),Z3066,Z3066⟩⟩,⟨⟨(R u68 Z583 68),Z4291,Z7655,(R u68 Z583 68)⟩,⟨Z1335,(R Z5163 u126 126),Z1335,Z1335⟩,⟨Z2575,Z6182,Z2575,Z2575⟩,⟨Z3341,(R (R Z7067 u64 64) u77 77),Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R Z4502 u102 102),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R (R (R Z1550 u78 78) u96 96) u126 126),Z5407,(R (R (R Z1550 u78 78) u96 96) u126 126),(R (R (R Z1550 u78 78) u96 96) u126 126)⟩,⟨(R u53 Z2721 53),Z6502,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3575,(R Z7201 u64 64),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3637,Z7239,(R u1 Z11 1)⟩,⟨Z901,Z4678,Z901,Z901⟩,⟨(R Z1603 u96 96),(R (R Z5474 u91 91) u112 112),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u53 Z2757 53),Z6594,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3866,Z7399,(R u68 Z174 68)⟩,⟨Z1103,(R (R (R Z4842 u78 78) u102 102) u112 112),Z1103,Z1103⟩,⟨(R Z1998 u47 47),(R (R Z5643 u32 32) u96 96),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2920 57),Z6800,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z387,Z4127,Z7520,Z387⟩,⟨Z1211,(R (R Z4988 u32 32) u96 96),Z1211,Z1211⟩,⟨Z2235,Z5994,Z2235,Z2235⟩,⟨Z3097,(R Z6958 u64 64),Z3097,Z3097⟩⟩,⟨⟨Z660,(R Z4358 u91 91),(R Z7726 u64 64),Z660⟩,⟨Z1418,(R (R (R Z5245 u32 32) u96 96) u126 126),Z1418,Z1418⟩,⟨Z2645,(R (R Z6290 u64 64) u77 77),Z2645,Z2645⟩,⟨Z3417,Z7109,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3686,Z7273,(R u65 Z30 65)⟩,⟨Z966,(R (R Z4744 u78 78) u112 112),Z966,Z966⟩,⟨Z1782,(R (R Z5516 u32 32) u96 96),Z1782,Z1782⟩,⟨(R u53 Z2817 53),(R Z6686 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z254,(R Z3914 u91 91),Z7428,Z254⟩,⟨Z1123,(R Z4875 u78 78),Z1123,Z1123⟩,⟨Z2038,(R Z5676 u102 102),Z2038,Z2038⟩,⟨(R u57 Z2951 57),Z6843,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4182 u126 126),Z7576,(R u106 Z482 106)⟩,⟨(R u57 Z1248 57),(R (R Z5040 u112 112) u126 126),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2284 106),Z6066,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3183 u46 46),(R Z7000 u64 64),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z722,(R (R Z4426 u32 32) u96 96),Z7776,Z722⟩,⟨Z1472,(R Z5310 u126 126),Z1472,Z1472⟩,⟨Z2671,Z6362,Z2671,Z2671⟩,⟨Z3469,Z7161,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3763,(R (R Z7306 u64 64) u77 77),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1002 68),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1827 4),(R (R (R Z5589 u32 32) u96 96) u102 102),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2857,Z6740,Z2857,Z2857⟩⟩,⟨⟨Z315,(R (R (R Z4000 u32 32) u78 78) u96 96),Z7453,Z315⟩,⟨Z1151,(R Z4900 u78 78),Z1151,Z1151⟩,⟨(R Z2079 u102 102),(R (R Z5800 u112 112) u126 126),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u57 Z3012 57),(R Z6901 u77 77),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4236,Z7625,(R u4 Z554 4)⟩,⟨Z1313,(R (R Z5116 u32 32) u96 96),Z1313,Z1313⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6126,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨(R (R Z3311 u112 112) u126 126),Z7045,(R (R Z3311 u112 112) u126 126),(R (R Z3311 u112 112) u126 126)⟩⟩,⟨⟨Z759,(R (R Z4458 u32 32) u96 96),(R Z7822 u64 64),Z759⟩,⟨Z1509,(R (R Z5351 u32 32) u96 96),Z1509,Z1509⟩,⟨Z2699,Z6430,Z2699,Z2699⟩,⟨Z3538,(R (R Z7187 u64 64) u77 77),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3806,(R Z7344 u77 77),(R u4 Z158 4)⟩,⟨(R u117 Z1059 117),(R (R (R Z4811 u78 78) u91 91) u126 126),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1863 68),(R (R Z5620 u32 32) u96 96),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2900,(R Z6777 u77 77),Z2900,Z2900⟩⟩,⟨⟨(R u4 Z346 4),Z4060,Z7477,(R u4 Z346 4)⟩,⟨Z1176,(R Z4940 u102 102),Z1176,Z1176⟩,⟨Z2191,Z5859,Z2191,Z2191⟩,⟨(R Z3075 u64 64),(R Z6924 u77 77),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),Z4303,(R Z7672 u64 64),(R u68 Z590 68)⟩,⟨Z1339,Z5197,Z1339,Z1339⟩,⟨Z2585,Z6202,Z2585,Z2585⟩,⟨Z3355,Z7072,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z814 1),Z4534,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1565,Z5412,Z1565,Z1565⟩,⟨(R u53 Z2728 53),Z6526,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3582,Z7208,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3644,Z7248,(R u1 Z15 1)⟩,⟨Z914,Z4690,Z914,Z914⟩,⟨(R u1 Z1663 1),(R (R Z5490 u91 91) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2761 53),Z6610,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3875,Z7403,(R u1 Z186 1)⟩,⟨Z1108,(R (R Z4848 u78 78) u102 102),Z1108,Z1108⟩,⟨(R u111 Z2008 111),(R (R Z5647 u32 32) u96 96),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u57 Z2929 57),(R Z6817 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4138 u32 32) u96 96),(R Z7530 u64 64),(R u65 Z415 65)⟩,⟨Z1221,(R (R Z4995 u102 102) u112 112),Z1221,Z1221⟩,⟨Z2248,Z6010,Z2248,Z2248⟩,⟨Z3101,(R Z6970 u64 64),Z3101,Z3101⟩⟩,⟨⟨Z669,(R (R Z4370 u32 32) u96 96),Z7736,Z669⟩,⟨Z1436,(R Z5261 u112 112),Z1436,Z1436⟩,⟨Z2649,Z6306,Z2649,Z2649⟩,⟨Z3424,Z7119,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3725,(R Z7286 u64 64),(R u65 Z34 65)⟩,⟨Z970,(R (R Z4749 u78 78) u126 126),Z970,Z970⟩,⟨Z1790,(R (R Z5520 u32 32) u96 96),Z1790,Z1790⟩,⟨(R u53 Z2821 53),Z6719,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),(R Z3982 u78 78),Z7434,(R (R Z279 u78 78) u102 102)⟩,⟨Z1127,(R (R (R Z4887 u78 78) u112 112) u126 126),Z1127,Z1127⟩,⟨Z2044,(R (R Z5692 u102 102) u112 112),Z2044,Z2044⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6858,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z514,(R Z4194 u91 91),Z7580,Z514⟩,⟨(R u121 Z1279 121),Z5048,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u111 (R u109 Z2440 109) 111),Z6078,(R u111 (R u109 Z2440 109) 111),(R u111 (R u109 Z2440 109) 111)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7015 u64 64),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z736,(R (R Z4435 u32 32) u96 96),(R Z7790 u64 64),Z736⟩,⟨Z1478,(R (R Z5325 u91 91) u126 126),Z1478,Z1478⟩,⟨Z2677,Z6378,Z2677,Z2677⟩,⟨Z3488,(R Z7173 u77 77),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3784,(R Z7320 u77 77),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z4787 u78 78) u102 102),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1834 4),(R (R (R Z5594 u32 32) u96 96) u102 102),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2881 u64 64),Z6749,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z327,(R (R Z4023 u78 78) u112 112),Z7459,Z327⟩,⟨Z1158,(R (R Z4908 u32 32) u96 96),Z1158,Z1158⟩,⟨(R u110 (R u106 Z2173 106) 110),(R Z5838 u112 112),(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨(R u121 Z3026 121),Z6907,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4254 u91 91),Z7637,(R u4 Z561 4)⟩,⟨Z1319,(R (R Z5122 u32 32) u96 96),Z1319,Z1319⟩,⟨Z2507,Z6142,Z2507,Z2507⟩,⟨(R (R Z3315 u96 96) u112 112),(R Z7053 u77 77),(R (R Z3315 u96 96) u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩,⟨⟨Z771,(R (R (R Z4463 u32 32) u96 96) u126 126),(R Z7836 u64 64),Z771⟩,⟨Z1519,Z5387,Z1519,Z1519⟩,⟨Z2709,Z6454,Z2709,Z2709⟩,⟨Z3546,Z7191,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3828,(R Z7357 u77 77),(R u68 Z162 68)⟩,⟨(R u117 Z1067 117),(R (R Z4824 u78 78) u126 126),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1928,(R (R Z5624 u32 32) u96 96),Z1928,Z1928⟩,⟨Z2904,Z6781,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4071 u32 32) u96 96),(R Z7488 u64 64),(R u4 Z353 4)⟩,⟨Z1180,(R Z4961 u91 91),Z1180,Z1180⟩,⟨Z2199,Z5903,Z2199,Z2199⟩,⟨Z3085,(R (R Z6931 u64 64) u77 77),Z3085,Z3085⟩⟩,⟨⟨Z605,(R Z4314 u91 91),(R Z7681 u64 64),Z605⟩,⟨Z1349,(R (R Z5215 u91 91) u112 112),Z1349,Z1349⟩,⟨Z2602,Z6226,Z2602,Z2602⟩,⟨Z3375,Z7077,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z849 65),(R Z4594 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1569,(R (R (R (R Z5431 u32 32) u91 91) u96 96) u102 102),Z1569,Z1569⟩,⟨(R u53 Z2736 53),Z6542,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3589,Z7216,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3671,Z7252,(R u65 Z21 65)⟩,⟨Z935,(R Z4702 u126 126),Z935,Z935⟩,⟨(R Z1734 u42 42),(R Z5495 u91 91),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2783 117),Z6634,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R (R Z225 u77 77) u101 101),Z3879,Z7414,(R (R Z225 u77 77) u101 101)⟩,⟨Z1115,(R Z4855 u78 78),Z1115,Z1115⟩,⟨(R u111 Z2012 111),(R (R Z5651 u32 32) u96 96),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u121 Z2936 121),Z6824,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z440,Z4154,Z7541,Z440⟩,⟨Z1231,Z5006,Z1231,Z1231⟩,⟨(R Z2266 u42 42),Z6034,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6977,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z707,Z4398,Z7743,Z707⟩,⟨(R Z1444 u91 91),(R Z5266 u126 126),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2661,Z6322,Z2661,Z2661⟩,⟨Z3430,Z7128,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3730,(R Z7296 u77 77),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z980 4),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1813,(R Z5535 u112 112),Z1813,Z1813⟩,⟨(R u117 Z2835 117),(R Z6730 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z291,(R Z3988 u78 78),Z7442,Z291⟩,⟨Z1131,(R Z4891 u78 78),Z1131,Z1131⟩,⟨Z2050,(R Z5732 u112 112),Z2050,Z2050⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6884,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4202 u32 32) u96 96),Z7588,(R Z540 u91 91)⟩,⟨Z1291,(R Z5066 u112 112),Z1291,Z1291⟩,⟨(R u111 Z2444 111),(R Z6098 u64 64),(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3244,(R Z7030 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u111 Z740 111),(R (R (R Z4444 u32 32) u96 96) u112 112),Z7803,(R u111 Z740 111)⟩,⟨(R (R Z1497 u77 77) u125 125),(R (R Z5341 u32 32) u96 96),(R (R Z1497 u77 77) u125 125),(R (R Z1497 u77 77) u125 125)⟩,⟨Z2683,Z6402,Z2683,Z2683⟩,⟨Z3495,(R Z7177 u77 77),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3791,(R Z7333 u77 77),(R u4 Z146 4)⟩,⟨(R u68 Z1016 68),(R Z4795 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1848 68),(R (R (R Z5601 u32 32) u96 96) u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2892,(R Z6763 u64 64),Z2892,Z2892⟩⟩,⟨⟨Z332,(R Z4032 u78 78),Z7463,Z332⟩,⟨Z1163,(R Z4922 u91 91),Z1163,Z1163⟩,⟨(R u106 Z2177 106),(R Z5843 u112 112),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z3037 121),Z6911,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4270,Z7646,(R u68 Z574 68)⟩,⟨Z1326,(R Z5129 u102 102),Z1326,Z1326⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6166 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3331,(R Z7058 u77 77),Z3331,Z3331⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4467 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1531,(R Z5402 u112 112),Z1531,Z1531⟩,⟨Z2715,Z6486,Z2715,Z2715⟩,⟨Z3566,Z7195,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3833,(R Z7364 u77 77),(R u68 Z166 68)⟩,⟨Z1079,(R (R (R (R Z4831 u32 32) u78 78) u96 96) u112 112),Z1079,Z1079⟩,⟨Z1947,(R (R (R Z5635 u32 32) u96 96) u112 112),Z1947,Z1947⟩,⟨Z2908,Z6785,Z2908,Z2908⟩⟩,⟨⟨(R u68 Z367 68),Z4100,Z7492,(R u68 Z367 68)⟩,⟨Z1189,(R Z4972 u112 112),Z1189,Z1189⟩,⟨(R Z2214 u47 47),Z5962,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3089,Z6937,Z3089,Z3089⟩⟩,⟨⟨(R Z623 u45 45),(R Z4326 u91 91),Z7691,(R Z623 u45 45)⟩,⟨Z1367,(R Z5233 u126 126),Z1367,Z1367⟩,⟨Z2609,(R Z6246 u77 77),Z2609,Z2609⟩,⟨Z3382,Z7085,Z3382,Z3382⟩⟩,⟨⟨Z864,(R Z4656 u112 112),Z864,Z864⟩,⟨Z1573,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1573,Z1573⟩,⟨(R u117 Z2742 117),(R Z6565 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3595,Z7221,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3632,Z7232,(R u1 Z6 1)⟩,⟨Z890,(R Z4672 u112 112),Z890,Z890⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R (R Z5442 u32 32) u91 91) u96 96),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u53 Z2754 53),Z6577,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z171 68),Z3859,(R (R Z7391 u64 64) u77 77),(R u68 Z171 68)⟩,⟨Z1093,(R (R (R (R Z4836 u32 32) u78 78) u96 96) u126 126),Z1093,Z1093⟩,⟨Z1984,(R (R Z5640 u32 32) u96 96),Z1984,Z1984⟩,⟨(R u57 Z2916 57),Z6795,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4120,Z7512,(R u68 Z378 68)⟩,⟨(R Z1207 u32 32),(R (R Z4985 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u111 Z2232 111),Z5982,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3094,Z6944,Z3094,Z3094⟩⟩,⟨⟨Z655,(R Z4350 u91 91),(R Z7704 u64 64),Z655⟩,⟨Z1403,(R (R Z5242 u32 32) u96 96),Z1403,Z1403⟩,⟨Z2634,(R Z6270 u77 77),Z2634,Z2634⟩,⟨Z3412,Z7098,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3682,Z7263,(R u65 Z26 65)⟩,⟨Z947,(R (R (R Z4738 u32 32) u78 78) u96 96),Z947,Z947⟩,⟨Z1765,(R (R Z5512 u32 32) u96 96),Z1765,Z1765⟩,⟨(R u53 Z2808 53),(R Z6669 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z249,Z3884,Z7423,Z249⟩,⟨Z1120,(R Z4872 u78 78),Z1120,Z1120⟩,⟨Z2030,(R Z5660 u102 102),Z2030,Z2030⟩,⟨(R u57 Z2947 57),Z6839,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z466 u42 42),Z4172,Z7569,(R Z466 u42 42)⟩,⟨(R u57 Z1239 57),Z5026,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2272 106),Z6054,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3180 u64 64),(R Z6991 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z716,(R (R (R Z4421 u32 32) u96 96) u102 102),(R Z7762 u64 64),Z716⟩,⟨Z1469,(R (R Z5296 u112 112) u126 126),Z1469,Z1469⟩,⟨Z2668,Z6350,Z2668,Z2668⟩,⟨Z3452,(R Z7144 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3760,(R Z7301 u77 77),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z989 4),(R Z4765 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1818,(R (R Z5570 u112 112) u126 126),Z1818,Z1818⟩,⟨(R u117 Z2846 117),Z6736,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z307,(R (R (R Z3997 u32 32) u78 78) u96 96),Z7448,Z307⟩,⟨Z1137,(R Z4897 u78 78),Z1137,Z1137⟩,⟨Z2066,Z5744,Z2066,Z2066⟩,⟨(R u57 Z3003 57),Z6891,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z546,(R Z4226 u112 112),(R Z7604 u64 64),Z546⟩,⟨Z1305,(R (R Z5095 u91 91) u112 112),Z1305,Z1305⟩,⟨Z2472,Z6114,Z2472,Z2472⟩,⟨(R u111 Z3257 111),Z7042,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u111 Z751 111),(R (R Z4454 u32 32) u96 96),(R Z7817 u64 64),(R u111 Z751 111)⟩,⟨Z1506,(R (R Z5348 u32 32) u96 96),Z1506,Z1506⟩,⟨Z2694,Z6422,Z2694,Z2694⟩,⟨Z3505,(R Z7182 u77 77),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3799,(R Z7341 u77 77),(R u4 Z155 4)⟩,⟨(R u117 Z1053 117),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1859 68),(R (R Z5607 u32 32) u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2897,(R Z6770 u77 77),Z2897,Z2897⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4042 u78 78) u126 126),Z7472,(R u4 Z340 4)⟩,⟨Z1173,(R Z4935 u126 126),Z1173,Z1173⟩,⟨(R u106 Z2182 106),(R (R Z5852 u112 112) u126 126),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3072,(R Z6920 u77 77),Z3072,Z3072⟩⟩,⟨⟨(R u68 Z586 68),Z4294,(R Z7659 u64 64),(R u68 Z586 68)⟩,⟨Z1336,(R (R Z5176 u112 112) u126 126),Z1336,Z1336⟩,⟨Z2576,Z6190,Z2576,Z2576⟩,⟨Z3351,Z7068,Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R (R Z4506 u102 102) u126 126),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R (R (R Z1552 u78 78) u96 96) u126 126),Z5408,(R (R (R Z1552 u78 78) u96 96) u126 126),(R (R (R Z1552 u78 78) u96 96) u126 126)⟩,⟨(R u53 Z2724 53),Z6506,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3577,Z7202,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3639,Z7242,(R u1 Z12 1)⟩,⟨Z908,Z4681,Z908,Z908⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5476 u91 91),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u53 Z2758 53),(R Z6598 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z175,Z3868,Z7400,Z175⟩,⟨Z1104,(R (R Z4843 u78 78) u102 102),Z1104,Z1104⟩,⟨Z2000,(R (R Z5644 u32 32) u96 96),Z2000,Z2000⟩,⟨(R u57 Z2922 57),Z6801,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4130 u91 91),(R Z7521 u64 64),(R u1 Z389 1)⟩,⟨Z1212,(R (R (R Z4989 u32 32) u96 96) u126 126),Z1212,Z1212⟩,⟨(R Z2239 u105 105),Z5998,(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨Z3098,Z6961,Z3098,Z3098⟩⟩,⟨⟨Z663,(R (R Z4362 u91 91) u126 126),Z7733,Z663⟩,⟨(R Z1419 u32 32),(R (R Z5246 u32 32) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2646,Z6294,Z2646,Z2646⟩,⟨Z3418,Z7112,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3691,(R Z7277 u64 64),(R u65 Z31 65)⟩,⟨(R Z967 u91 91),(R Z4745 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1787,(R (R Z5517 u32 32) u96 96),Z1787,Z1787⟩,⟨(R u53 Z2818 53),(R Z6710 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z257,Z3959,Z7429,Z257⟩,⟨Z1124,(R (R Z4883 u78 78) u112 112),Z1124,Z1124⟩,⟨Z2040,(R (R Z5687 u102 102) u112 112),Z2040,Z2040⟩,⟨(R u57 Z2953 57),(R Z6847 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4188,(R Z7577 u64 64),(R Z487 u78 78)⟩,⟨(R u121 Z1268 121),(R Z5041 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2293 u112 112),Z6070,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3211,Z7003,Z3211,Z3211⟩⟩,⟨⟨(R Z728 u47 47),(R (R Z4428 u32 32) u96 96),(R Z7781 u64 64),(R Z728 u47 47)⟩,⟨Z1473,(R Z5312 u126 126),Z1473,Z1473⟩,⟨Z2672,Z6366,Z2672,Z2672⟩,⟨Z3470,(R Z7162 u64 64),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3776,(R Z7308 u77 77),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4781 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1828 4),(R (R (R (R Z5591 u32 32) u96 96) u102 102) u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2859,Z6742,Z2859,Z2859⟩⟩,⟨⟨Z317,(R Z4008 u78 78),Z7454,Z317⟩,⟨Z1155,(R (R Z4901 u78 78) u126 126),Z1155,Z1155⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z5801 u112 112),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u57 Z3013 57),Z6902,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4238,(R Z7626 u64 64),(R u4 Z555 4)⟩,⟨Z1315,(R (R Z5118 u32 32) u96 96),Z1315,Z1315⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6130,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨(R (R Z3312 u96 96) u126 126),Z7047,(R (R Z3312 u96 96) u126 126),(R (R Z3312 u96 96) u126 126)⟩⟩,⟨⟨Z760,(R (R Z4459 u32 32) u96 96),Z7825,Z760⟩,⟨Z1510,(R Z5352 u102 102),Z1510,Z1510⟩,⟨Z2700,Z6442,Z2700,Z2700⟩,⟨Z3540,Z7188,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3823,(R (R Z7352 u64 64) u77 77),(R u68 Z159 68)⟩,⟨(R u117 Z1062 117),(R (R Z4812 u78 78) u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1864 68),(R (R Z5621 u32 32) u96 96),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2901,(R (R Z6778 u64 64) u77 77),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z347 4),(R Z4062 u91 91),(R Z7478 u64 64),(R u4 Z347 4)⟩,⟨Z1177,(R (R (R Z4953 u32 32) u91 91) u96 96),Z1177,Z1177⟩,⟨Z2193,Z5861,Z2193,Z2193⟩,⟨(R Z3077 u64 64),(R Z6925 u77 77),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4306 u126 126),Z7676,(R u68 Z592 68)⟩,⟨Z1340,(R Z5201 u112 112),Z1340,Z1340⟩,⟨Z2598,Z6206,Z2598,Z2598⟩,⟨Z3357,Z7073,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z840 65),Z4538,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1566,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1566,Z1566⟩,⟨(R u53 Z2729 53),(R Z6530 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3583,Z7209,Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3645,Z7249,(R u1 Z17 1)⟩,⟨Z915,Z4692,Z915,Z915⟩,⟨(R u65 Z1689 65),(R (R (R Z5492 u91 91) u112 112) u126 126),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2762 53),Z6622,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3876,Z7409,(R u65 Z202 65)⟩,⟨Z1110,(R (R Z4852 u78 78) u112 112),Z1110,Z1110⟩,⟨Z2009,(R (R (R Z5648 u32 32) u96 96) u126 126),Z2009,Z2009⟩,⟨(R u121 Z2930 121),Z6819,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4140 u32 32) u96 96),Z7537,(R u65 Z421 65)⟩,⟨Z1224,(R Z4996 u102 102),Z1224,Z1224⟩,⟨Z2249,Z6022,Z2249,Z2249⟩,⟨Z3102,Z6972,Z3102,Z3102⟩⟩,⟨⟨(R Z678 u46 46),(R Z4374 u102 102),Z7739,(R Z678 u46 46)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5262,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2658,Z6310,Z2658,Z2658⟩,⟨Z3425,Z7122,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z35,Z3726,(R Z7292 u64 64),Z35⟩,⟨(R u4 Z973 4),(R Z4750 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1799,(R Z5521 u102 102),Z1799,Z1799⟩,⟨(R u53 Z2822 53),Z6721,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),(R Z3984 u78 78),Z7435,(R (R Z280 u78 78) u102 102)⟩,⟨Z1128,(R (R Z4888 u78 78) u112 112),Z1128,Z1128⟩,⟨Z2045,(R (R Z5696 u102 102) u126 126),Z2045,Z2045⟩,⟨(R u121 Z2976 121),(R Z6873 u64 64),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z515,(R Z4196 u91 91),Z7582,Z515⟩,⟨(R u121 Z1280 121),(R Z5054 u126 126),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 (R u109 Z2441 109) 111),Z6082,(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7021 u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z737,(R (R (R Z4441 u32 32) u96 96) u112 112),(R Z7796 u64 64),Z737⟩,⟨Z1484,(R (R Z5327 u32 32) u96 96),Z1484,Z1484⟩,⟨Z2678,Z6382,Z2678,Z2678⟩,⟨Z3489,(R Z7174 u77 77),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3786,(R Z7323 u77 77),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1012 68),(R (R Z4792 u78 78) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1836 4),(R (R (R (R Z5596 u32 32) u96 96) u102 102) u126 126),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2883 u64 64),Z6751,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z328,(R (R Z4024 u78 78) u112 112),(R Z7460 u64 64),Z328⟩,⟨Z1160,(R Z4909 u102 102),Z1160,Z1160⟩,⟨(R u110 (R u106 Z2174 106) 110),(R Z5839 u112 112),(R u110 (R u106 Z2174 106) 110),(R u110 (R u106 Z2174 106) 110)⟩,⟨(R u121 Z3027 121),Z6908,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4261 u32 32) u96 96),Z7641,(R u4 Z563 4)⟩,⟨Z1320,(R (R Z5124 u32 32) u96 96),Z1320,Z1320⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6146,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u126 126),(R Z7054 u77 77),(R (R (R Z3316 u96 96) u112 112) u126 126),(R (R (R Z3316 u96 96) u112 112) u126 126)⟩⟩,⟨⟨Z773,(R (R (R Z4464 u32 32) u96 96) u126 126),(R Z7842 u64 64),Z773⟩,⟨Z1520,(R Z5397 u112 112),Z1520,Z1520⟩,⟨Z2710,Z6458,Z2710,Z2710⟩,⟨Z3547,Z7192,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3829,(R (R Z7361 u64 64) u77 77),(R u68 Z163 68)⟩,⟨(R u117 Z1069 117),(R (R (R (R Z4826 u32 32) u78 78) u96 96) u102 102),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1931,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1931,Z1931⟩,⟨Z2905,Z6782,Z2905,Z2905⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4072 u32 32) u96 96),Z7489,(R u68 Z361 68)⟩,⟨Z1181,(R Z4963 u91 91),Z1181,Z1181⟩,⟨Z2204,Z5923,Z2204,Z2204⟩,⟨Z3086,Z6933,Z3086,Z3086⟩⟩,⟨⟨Z620,(R (R (R Z4318 u32 32) u91 91) u96 96),(R Z7687 u64 64),Z620⟩,⟨Z1358,(R (R Z5220 u91 91) u126 126),Z1358,Z1358⟩,⟨Z2605,(R Z6230 u64 64),Z2605,Z2605⟩,⟨Z3376,Z7080,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z851 65),(R Z4596 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1570,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1570,Z1570⟩,⟨(R u117 Z2737 117),Z6546,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3591,Z7217,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3672,Z7255,(R u65 Z22 65)⟩,⟨Z938,Z4708,Z938,Z938⟩,⟨(R Z1736 u42 42),(R Z5500 u91 91),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2786 117),Z6646,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z228,Z3880,Z7416,Z228⟩,⟨Z1116,(R Z4856 u78 78),Z1116,Z1116⟩,⟨(R u111 Z2020 111),(R (R (R Z5652 u32 32) u96 96) u126 126),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u121 Z2938 121),(R Z6828 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z461,(R Z4162 u112 112),Z7555,Z461⟩,⟨(R Z1232 u96 96),Z5007,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2267,(R Z6038 u77 77),Z2267,Z2267⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6981 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z708,Z4402,(R Z7747 u64 64),Z708⟩,⟨(R (R Z1445 u91 91) u96 96),Z5267,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2663,Z6326,Z2663,Z2663⟩,⟨Z3441,Z7131,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3732,(R Z7297 u77 77),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z4756 u78 78) u102 102),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1814,Z5538,Z1814,Z1814⟩,⟨(R u117 Z2836 117),(R Z6732 u77 77),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z301,(R (R Z3990 u78 78) u91 91),(R Z7443 u64 64),Z301⟩,⟨Z1132,(R Z4893 u78 78),Z1132,Z1132⟩,⟨Z2052,(R Z5734 u112 112),Z2052,Z2052⟩,⟨Z2999,(R Z6885 u77 77),Z2999,Z2999⟩⟩,⟨⟨Z541,(R (R Z4204 u32 32) u96 96),(R Z7596 u64 64),Z541⟩,⟨Z1299,(R (R Z5075 u32 32) u96 96),Z1299,Z1299⟩,⟨(R u111 Z2445 111),(R Z6099 u64 64),(R u111 Z2445 111),(R u111 Z2445 111)⟩,⟨(R u111 Z3245 111),(R Z7036 u64 64),(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨(R u111 Z741 111),(R (R Z4446 u32 32) u96 96),Z7806,(R u111 Z741 111)⟩,⟨(R (R Z1498 u77 77) u125 125),(R (R Z5343 u32 32) u96 96),(R (R Z1498 u77 77) u125 125),(R (R Z1498 u77 77) u125 125)⟩,⟨Z2690,Z6406,Z2690,Z2690⟩,⟨Z3498,(R Z7178 u77 77),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3793,(R Z7334 u77 77),(R u4 Z147 4)⟩,⟨Z1023,(R Z4796 u78 78),Z1023,Z1023⟩,⟨(R u68 Z1851 68),(R (R Z5603 u32 32) u96 96),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2893,(R Z6764 u77 77),Z2893,Z2893⟩⟩,⟨⟨Z333,(R Z4034 u78 78),Z7466,Z333⟩,⟨Z1164,(R (R Z4924 u32 32) u96 96),Z1164,Z1164⟩,⟨(R u106 Z2178 106),(R (R Z5845 u112 112) u126 126),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z3039 121),Z6915,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4278,(R Z7651 u64 64),(R u68 Z577 68)⟩,⟨Z1328,(R Z5135 u102 102),Z1328,Z1328⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6170 u77 77),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3335,(R Z7059 u77 77),Z3335,Z3335⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4468 u32 32) u96 96),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5403,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2716,(R Z6490 u64 64),Z2716,Z2716⟩,⟨Z3568,Z7196,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3835,(R Z7365 u77 77),(R u68 Z167 68)⟩,⟨Z1082,(R (R (R Z4832 u32 32) u78 78) u96 96),Z1082,Z1082⟩,⟨(R Z1948 u46 46),(R (R (R (R Z5636 u32 32) u96 96) u112 112) u126 126),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2909,Z6787,Z2909,Z2909⟩⟩,⟨⟨(R u68 Z371 68),Z4102,(R Z7500 u64 64),(R u68 Z371 68)⟩,⟨Z1192,(R (R (R Z4979 u32 32) u96 96) u102 102),Z1192,Z1192⟩,⟨(R u111 Z2220 111),(R Z5966 u77 77),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3090,Z6938,Z3090,Z3090⟩⟩,⟨⟨(R Z624 u45 45),(R Z4334 u91 91),Z7692,(R Z624 u45 45)⟩,⟨Z1394,(R (R Z5236 u32 32) u96 96),Z1394,Z1394⟩,⟨Z2610,(R Z6250 u77 77),Z2610,Z2610⟩,⟨Z3384,Z7087,Z3384,Z3384⟩⟩,⟨⟨Z882,(R Z4658 u112 112),Z882,Z882⟩,⟨Z1593,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1593,Z1593⟩,⟨(R u117 Z2745 117),(R Z6566 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3596,Z7225,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3633,(R Z7237 u64 64),(R u1 Z8 1)⟩,⟨Z891,Z4674,Z891,Z891⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R (R Z5447 u91 91) u102 102) u112 112),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u53 Z2755 53),Z6578,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3860,(R (R Z7397 u64 64) u77 77),(R u68 Z172 68)⟩,⟨Z1100,(R (R (R Z4837 u32 32) u78 78) u96 96),Z1100,Z1100⟩,⟨Z1987,(R (R (R Z5641 u32 32) u96 96) u126 126),Z1987,Z1987⟩,⟨(R u57 Z2917 57),Z6796,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4122,Z7513,(R u68 Z379 68)⟩,⟨(R Z1208 u32 32),(R (R Z4986 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u111 Z2233 111),Z5986,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3095,(R Z6945 u64 64),Z3095,Z3095⟩⟩,⟨⟨Z657,(R Z4352 u91 91),Z7721,Z657⟩,⟨(R Z1415 u32 32),(R (R Z5243 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2635,(R Z6274 u77 77),Z2635,Z2635⟩,⟨Z3413,(R Z7106 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3683,(R Z7264 u64 64),(R u65 Z28 65)⟩,⟨Z956,(R (R Z4739 u78 78) u102 102),Z956,Z956⟩,⟨Z1770,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1770,Z1770⟩,⟨(R u53 Z2809 53),(R Z6670 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z250,Z3885,Z7424,Z250⟩,⟨Z1121,(R Z4873 u78 78),Z1121,Z1121⟩,⟨Z2032,(R (R Z5661 u102 102) u126 126),Z2032,Z2032⟩,⟨(R u57 Z2948 57),Z6841,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z469,Z4174,Z7571,Z469⟩,⟨(R u57 Z1242 57),(R Z5036 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2276,Z6058,Z2276,Z2276⟩,⟨(R (R Z3181 u46 46) u64 64),Z6992,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z717,(R (R (R Z4422 u32 32) u96 96) u102 102),(R Z7768 u64 64),Z717⟩,⟨Z1470,(R Z5297 u112 112),Z1470,Z1470⟩,⟨Z2669,Z6354,Z2669,Z2669⟩,⟨Z3460,(R Z7151 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3761,(R Z7302 u77 77),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z990 4),(R (R Z4766 u78 78) u126 126),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1822 4),(R Z5571 u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2847 117),Z6738,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z310,(R (R (R Z3998 u32 32) u78 78) u96 96),Z7451,Z310⟩,⟨Z1143,(R Z4898 u78 78),Z1143,Z1143⟩,⟨(R (R Z2077 u102 102) u112 112),Z5747,(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨(R u57 Z3010 57),Z6892,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4228 u112 112),(R Z7617 u64 64),(R u4 Z548 4)⟩,⟨Z1310,(R (R Z5102 u32 32) u96 96),Z1310,Z1310⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6118,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R Z3259 u125 125),Z7043,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R Z752 u77 77),(R (R Z4456 u32 32) u96 96),Z7818,(R Z752 u77 77)⟩,⟨Z1507,(R (R Z5349 u32 32) u96 96),Z1507,Z1507⟩,⟨Z2696,Z6425,Z2696,Z2696⟩,⟨Z3527,(R Z7183 u77 77),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3801,(R (R Z7342 u64 64) u77 77),(R u4 Z156 4)⟩,⟨(R u117 Z1056 117),(R (R (R Z4806 u78 78) u91 91) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1860 68),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2898,(R Z6773 u77 77),Z2898,Z2898⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4044 u78 78) u126 126),(R Z7473 u64 64),(R u4 Z341 4)⟩,⟨Z1174,Z4938,Z1174,Z1174⟩,⟨(R u106 (R Z2186 u105 105) 106),Z5854,(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨(R Z3073 u64 64),(R Z6922 u77 77),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),Z4298,Z7661,(R u68 Z587 68)⟩,⟨Z1337,(R Z5190 u126 126),Z1337,Z1337⟩,⟨Z2580,Z6194,Z2580,Z2580⟩,⟨Z3352,Z7070,Z3352,Z3352⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z4528 u112 112),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1553,Z5409,Z1553,Z1553⟩,⟨(R u53 Z2725 53),Z6510,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3579,Z7204,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3641,Z7243,(R u1 Z13 1)⟩,⟨Z911,Z4682,Z911,Z911⟩,⟨(R Z1605 u91 91),(R (R Z5488 u91 91) u112 112),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u53 Z2759 53),Z6602,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3873,Z7401,(R u1 Z176 1)⟩,⟨Z1105,(R (R Z4845 u78 78) u102 102),Z1105,Z1105⟩,⟨(R Z2001 u47 47),(R (R (R Z5645 u32 32) u96 96) u126 126),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2927 57),Z6806,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4134,Z7522,(R u1 Z392 1)⟩,⟨Z1215,(R (R Z4990 u32 32) u96 96),Z1215,Z1215⟩,⟨Z2242,Z6002,Z2242,Z2242⟩,⟨Z3099,Z6964,Z3099,Z3099⟩⟩,⟨⟨Z664,(R Z4368 u91 91),Z7734,Z664⟩,⟨(R Z1420 u32 32),(R Z5247 u102 102),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2647,Z6298,Z2647,Z2647⟩,⟨Z3420,(R Z7117 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3696,Z7278,(R u65 Z32 65)⟩,⟨(R Z968 u91 91),(R Z4746 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1788,(R (R Z5518 u32 32) u96 96),Z1788,Z1788⟩,⟨(R u53 Z2819 53),Z6716,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z275 u78 78),Z3963,Z7432,(R Z275 u78 78)⟩,⟨Z1125,(R (R Z4884 u78 78) u112 112),Z1125,Z1125⟩,⟨Z2041,(R (R Z5689 u102 102) u112 112),Z2041,Z2041⟩,⟨(R u57 Z2955 57),Z6850,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z493,Z4190,Z7578,Z493⟩,⟨(R u121 Z1270 121),Z5042,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u111 (R u109 Z2438 109) 111),Z6074,(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7004,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R Z729 u47 47),(R (R Z4433 u32 32) u96 96),Z7785,(R Z729 u47 47)⟩,⟨Z1474,(R (R Z5320 u91 91) u112 112),Z1474,Z1474⟩,⟨Z2674,Z6370,Z2674,Z2674⟩,⟨Z3471,(R Z7166 u64 64),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3778,(R Z7311 u77 77),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1006 68),(R (R Z4784 u78 78) u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1831 4),(R (R (R Z5592 u32 32) u96 96) u102 102),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2878,Z6746,Z2878,Z2878⟩⟩,⟨⟨Z321,(R Z4016 u78 78),Z7455,Z321⟩,⟨Z1156,(R (R Z4903 u78 78) u126 126),Z1156,Z1156⟩,⟨(R Z2081 u112 112),Z5802,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u57 Z3014 57),Z6903,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4242,Z7633,(R u4 Z557 4)⟩,⟨Z1316,(R (R (R Z5120 u32 32) u96 96) u112 112),Z1316,Z1316⟩,⟨(R (R Z2479 u47 47) u64 64),Z6134,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u126 126),Z7048,(R (R (R Z3313 u96 96) u112 112) u126 126),(R (R (R Z3313 u96 96) u112 112) u126 126)⟩⟩,⟨⟨Z762,(R (R (R Z4461 u32 32) u96 96) u126 126),(R Z7826 u64 64),Z762⟩,⟨Z1517,(R (R Z5356 u102 102) u112 112),Z1517,Z1517⟩,⟨Z2703,(R Z6446 u64 64),Z2703,Z2703⟩,⟨Z3543,Z7189,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3826,(R Z7353 u77 77),(R u68 Z160 68)⟩,⟨(R u117 Z1064 117),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1865,(R (R Z5622 u32 32) u96 96),Z1865,Z1865⟩,⟨Z2902,Z6779,Z2902,Z2902⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4069 u32 32) u96 96),Z7481,(R u4 Z351 4)⟩,⟨Z1178,(R Z4957 u91 91),Z1178,Z1178⟩,⟨Z2197,Z5865,Z2197,Z2197⟩,⟨Z3083,(R Z6926 u77 77),Z3083,Z3083⟩⟩,⟨⟨Z600,Z4309,(R Z7677 u64 64),Z600⟩,⟨Z1346,Z5203,Z1346,Z1346⟩,⟨Z2599,Z6210,Z2599,Z2599⟩,⟨Z3359,Z7074,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z843 65),Z4542,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1567,(R Z5420 u91 91),Z1567,Z1567⟩,⟨(R u53 Z2732 53),Z6534,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3585,Z7210,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3647,Z7250,(R u1 Z18 1)⟩,⟨Z916,Z4694,Z916,Z916⟩,⟨(R (R Z1706 u101 101) u105 105),(R (R Z5493 u91 91) u112 112),(R (R Z1706 u101 101) u105 105),(R (R Z1706 u101 101) u105 105)⟩,⟨(R u53 Z2763 53),(R Z6626 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3877,(R Z7410 u64 64),(R u65 Z207 65)⟩,⟨Z1113,(R Z4853 u78 78),Z1113,Z1113⟩,⟨Z2010,(R (R Z5649 u32 32) u96 96),Z2010,Z2010⟩,⟨(R u121 Z2932 121),Z6820,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4142 u102 102),(R Z7538 u64 64),(R u65 Z427 65)⟩,⟨(R Z1229 u96 96),(R Z4998 u102 102),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2259,(R Z6026 u64 64),Z2259,Z2259⟩,⟨Z3103,Z6973,Z3103,Z3103⟩⟩,⟨⟨Z705,Z4378,(R Z7740 u64 64),Z705⟩,⟨(R (R Z1442 u91 91) u96 96),Z5263,(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨Z2659,Z6314,Z2659,Z2659⟩,⟨Z3427,Z7123,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3727,(R Z7294 u77 77),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z976 4),(R Z4752 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1803,(R (R Z5525 u102 102) u112 112),Z1803,Z1803⟩,⟨(R u117 Z2833 117),Z6722,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z281,(R Z3986 u78 78),Z7438,Z281⟩,⟨Z1129,(R Z4889 u78 78),Z1129,Z1129⟩,⟨Z2046,(R (R Z5707 u102 102) u126 126),Z2046,Z2046⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z6877 u64 64),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z517,Z4198,Z7586,Z517⟩,⟨(R Z1282 u91 91),Z5055,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u111 (R u109 Z2442 109) 111),Z6094,(R u111 (R u109 Z2442 109) 111),(R u111 (R u109 Z2442 109) 111)⟩,⟨(R Z3237 u47 47),Z7022,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u111 Z738 111),(R (R (R Z4442 u32 32) u96 96) u112 112),Z7801,(R u111 Z738 111)⟩,⟨(R Z1495 u125 125),(R Z5333 u112 112),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2680,Z6394,Z2680,Z2680⟩,⟨Z3491,(R Z7175 u77 77),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3787,(R Z7330 u77 77),(R u4 Z144 4)⟩,⟨(R u68 Z1013 68),(R Z4793 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1837 4),(R (R (R Z5597 u32 32) u96 96) u102 102),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2890,Z6754,Z2890,Z2890⟩⟩,⟨⟨Z329,(R Z4027 u78 78),Z7461,Z329⟩,⟨Z1161,Z4918,Z1161,Z1161⟩,⟨(R u110 (R u106 Z2175 106) 110),(R (R Z5841 u112 112) u126 126),(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,⟨(R u121 Z3028 121),Z6909,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4262 u32 32) u96 96),(R Z7642 u64 64),(R u4 Z564 4)⟩,⟨Z1322,(R (R (R Z5125 u32 32) u96 96) u126 126),Z1322,Z1322⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6150,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3319,(R Z7056 u77 77),Z3319,Z3319⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z4465 u32 32) u96 96),(R Z7848 u64 64),(R Z779 u32 32)⟩,⟨(R Z1521 u32 32),(R Z5399 u112 112),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2713,Z6462,Z2713,Z2713⟩,⟨Z3548,Z7193,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3830,(R Z7362 u77 77),(R u68 Z164 68)⟩,⟨Z1070,(R (R (R Z4827 u32 32) u78 78) u96 96),Z1070,Z1070⟩,⟨Z1937,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1937,Z1937⟩,⟨Z2906,Z6783,Z2906,Z2906⟩⟩,⟨⟨(R u68 Z365 68),Z4088,Z7490,(R u68 Z365 68)⟩,⟨Z1182,(R (R Z4966 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2209,Z5954,Z2209,Z2209⟩,⟨Z3087,Z6934,Z3087,Z3087⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z4322 u91 91) u102 102),Z7688,(R Z621 u45 45)⟩,⟨Z1363,(R (R Z5222 u32 32) u96 96),Z1363,Z1363⟩,⟨Z2607,(R Z6234 u77 77),Z2607,Z2607⟩,⟨Z3378,(R Z7081 u64 64),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z854 65),(R Z4650 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1571,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1571,Z1571⟩,⟨(R u117 Z2738 117),Z6550,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3593,Z7218,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3675,(R Z7256 u64 64),(R u65 Z23 65)⟩,⟨Z940,(R Z4714 u126 126),Z940,Z940⟩,⟨(R Z1738 u42 42),(R (R Z5504 u91 91) u126 126),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R (R Z2805 u102 102) u126 126),(R Z6650 u64 64),(R (R Z2805 u102 102) u126 126),(R (R Z2805 u102 102) u126 126)⟩⟩,⟨⟨Z242,Z3881,Z7418,Z242⟩,⟨Z1117,(R (R Z4857 u78 78) u126 126),Z1117,Z1117⟩,⟨(R u111 Z2021 111),(R Z5654 u102 102),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u121 Z2943 121),Z6829,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4164 u112 112),(R Z7556 u64 64),(R Z462 u42 42)⟩,⟨(R Z1233 u96 96),Z5008,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2268 u42 42),Z6042,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6982,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z710,Z4406,(R Z7753 u64 64),Z710⟩,⟨(R Z1446 u96 96),(R Z5292 u112 112),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2665,Z6330,Z2665,Z2665⟩,⟨Z3443,Z7132,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3756,(R Z7298 u77 77),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z984 4),(R (R Z4761 u78 78) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1815,(R Z5552 u112 112),Z1815,Z1815⟩,⟨(R u117 Z2843 117),Z6733,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z302,(R (R Z3992 u78 78) u91 91),Z7444,Z302⟩,⟨Z1134,(R Z4894 u78 78),Z1134,Z1134⟩,⟨Z2053,(R (R Z5736 u112 112) u126 126),Z2053,Z2053⟩,⟨(R u57 Z3000 57),Z6886,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4206 u102 102),Z7597,(R Z543 u91 91)⟩,⟨Z1300,(R Z5076 u102 102),Z1300,Z1300⟩,⟨(R u111 Z2446 111),Z6102,(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨(R u111 Z3247 111),(R Z7037 u77 77),(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨Z748,(R (R Z4449 u32 32) u96 96),(R Z7807 u64 64),Z748⟩,⟨(R (R Z1499 u77 77) u125 125),(R (R (R Z5345 u32 32) u96 96) u112 112),(R (R Z1499 u77 77) u125 125),(R (R Z1499 u77 77) u125 125)⟩,⟨Z2691,Z6410,Z2691,Z2691⟩,⟨Z3500,(R Z7179 u77 77),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3794,(R Z7335 u77 77),(R u4 Z152 4)⟩,⟨(R u53 Z1027 53),(R (R Z4797 u78 78) u126 126),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1853 68),(R (R Z5604 u32 32) u96 96),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2894,(R Z6767 u77 77),Z2894,Z2894⟩⟩,⟨⟨Z334,(R Z4037 u78 78),(R Z7467 u64 64),Z334⟩,⟨Z1165,Z4931,Z1165,Z1165⟩,⟨(R u110 (R u106 Z2179 106) 110),(R Z5846 u112 112),(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨(R Z3050 u91 91),(R Z6916 u64 64),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4286 u112 112),Z7653,(R u68 Z580 68)⟩,⟨Z1329,Z5139,Z1329,Z1329⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6174,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3337,(R Z7062 u77 77),Z3337,Z3337⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4490 u102 102),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R (R Z1548 u96 96) u126 126),Z5404,(R (R Z1548 u96 96) u126 126),(R (R Z1548 u96 96) u126 126)⟩,⟨Z2717,Z6494,Z2717,Z2717⟩,⟨Z3570,Z7197,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3837,(R Z7368 u77 77),(R u68 Z168 68)⟩,⟨Z1087,(R (R (R Z4833 u32 32) u78 78) u96 96),Z1087,Z1087⟩,⟨(R Z1949 u46 46),(R (R (R Z5637 u32 32) u96 96) u112 112),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2910,Z6788,Z2910,Z2910⟩⟩,⟨⟨(R u68 Z372 68),Z4104,Z7501,(R u68 Z372 68)⟩,⟨Z1195,(R (R Z4980 u32 32) u96 96),Z1195,Z1195⟩,⟨(R u111 Z2221 111),Z5970,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨Z3091,Z6939,Z3091,Z3091⟩⟩,⟨⟨(R Z625 u45 45),(R (R Z4342 u91 91) u112 112),(R Z7696 u64 64),(R Z625 u45 45)⟩,⟨Z1396,(R (R Z5238 u32 32) u96 96),Z1396,Z1396⟩,⟨Z2611,(R Z6254 u77 77),Z2611,Z2611⟩,⟨Z3385,Z7089,Z3385,Z3385⟩⟩,⟨⟨Z885,(R (R Z4666 u112 112) u126 126),Z885,Z885⟩,⟨Z1594,(R (R (R Z5439 u32 32) u91 91) u96 96),Z1594,Z1594⟩,⟨(R u117 Z2748 117),(R Z6567 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3603,(R Z7226 u64 64),Z3603,Z3603⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40824 ok40824)
