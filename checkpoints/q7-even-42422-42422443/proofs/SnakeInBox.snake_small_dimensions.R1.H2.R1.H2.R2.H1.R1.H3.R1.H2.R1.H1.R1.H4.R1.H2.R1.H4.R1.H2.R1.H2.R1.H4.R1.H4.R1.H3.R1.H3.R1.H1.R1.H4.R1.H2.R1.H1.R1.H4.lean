import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s31856 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506545) (lf 999913476820959258) (lf 90117)) (node (lf 1035920284480454790) (lf 117653516009500) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912858316945) (lf 1026933971449659450) (lf 114912858316945) (lf 114912858316945)) (node (lf 8523735087) (lf 15235514428) (lf 8523735087) (lf 8523735087))) (node (node (lf 1646745) (lf 98965106622494) (lf 118753161871408) (lf 1646745)) (node (lf 12148170899) (lf 918828887084204062) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769429) (lf 1117010363385823316) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121147479) (lf 882782497342423052) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161191059) (lf 8926167098) (lf 14161191059) (lf 14161191059)) (node (lf 55531042054213) (lf 1117019159478976542) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709890961617) (lf 1022424876948422668) (lf 123709890961617) (lf 123709890961617)) (node (lf 3293455) (lf 999913476015652878) (lf 3293455) (lf 3293455))) (node (node (lf 119857170497674) (lf 125353252077668) (lf 119857170497674) (lf 119857170497674)) (node (lf 42336231399437) (lf 1080981565829988398) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789404901) (lf 138003608715290) (lf 132506789404901) (lf 132506789404901)) (node (lf 3350935) (lf 693636809745448982) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1138823) (lf 3473789) (lf 4026990624) (lf 1138823)) (node (lf 3154485291) (lf 1117004865827602460) (lf 3154485291) (lf 3154485291)) (node (lf 8855446076609772716176) (lf 1035947767908483130) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507057856721) (lf 1044959921408114758) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11476885643) (lf 8455962629) (lf 14899970104) (lf 11476885643)) (node (lf 99517749035156) (lf 98959939239966) (lf 99517749035156) (lf 99517749035156)) (node (lf 1117015867454570648) (lf 1117019159478976596) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 13872496542763149099064) (lf 7674512145478718750734) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 83418980840616371656237060) (lf 1008918473160097799) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 98531217821732469624815622) (lf 918828887084318764) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 107598678076773038304280612) (lf 1022435872199081998) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375389) (lf 7231817312605183361044) (lf 3375389) (lf 3375389))) (node (node (lf 17044242358287) (lf 98959536406556) (lf 17044242358287) (lf 17044242358287)) (node (lf 121509793800333) (lf 131949851967534) (lf 121509793800333) (lf 121509793800333)) (node (lf 893003) (lf 127558583386144) (lf 893003) (lf 893003)) (node (lf 3359055) (lf 1044917583901622294) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1351813) (lf 98959536390149) (lf 120959567183904) (lf 1351813)) (node (lf 90673421238059478307651596) (lf 136347495596060) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12544308436063486623812) (lf 131949851967546) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056437) (lf 999877191997177868) (lf 2056437) (lf 2056437))) (node (node (lf 918828891648401540) (lf 98965106622510) (lf 8560226106682844512324) (lf 918828891648401540)) (node (lf 11511308765289616048152) (lf 8456192030) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122610245066907) (lf 8486529214475047567450) (lf 122610245066907) (lf 122610245066907)) (node (lf 210015244697710) (lf 693632411967373326) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 14429659287) (lf 123154362794068) (lf 14429659287) (lf 14429659287)) (node (lf 5973286981) (lf 8855401020266358947884) (lf 5973286981) (lf 5973286981)) (node (lf 108203214782563847118798918) (lf 1022431474555158548) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162407) (lf 738671706776043540) (lf 3162407) (lf 3162407))) (node (node (lf 2885984291) (lf 981879282806915100) (lf 2885984291) (lf 2885984291)) (node (lf 122609573945543) (lf 1008905279020630068) (lf 122609573945543) (lf 122609573945543)) (node (lf 1859787) (lf 1022424878693253158) (lf 1859787) (lf 1859787)) (node (lf 3391835) (lf 999907978994302998) (lf 3391835) (lf 3391835)))) (node (node (node (lf 335897) (lf 123154362794012) (lf 936838887815741476) (lf 335897)) (node (lf 11142328842871013425166) (lf 1080987063388209180) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 119311441649815) (lf 1035940072937799756) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121131109) (lf 693631312455745548) (lf 8121131109) (lf 8121131109))) (node (node (lf 3288473613) (lf 918833289090400308) (lf 3288473613) (lf 3288473613)) (node (lf 4094074909) (lf 136347495596062) (lf 4094074909) (lf 4094074909)) (node (lf 122610245099727) (lf 1035953267077333092) (lf 122610245099727) (lf 122610245099727)) (node (lf 3178761) (lf 747675607495917582) (lf 3178761) (lf 3178761))) (node (node (lf 14563877013) (lf 1080981567373705302) (lf 14563877013) (lf 14563877013)) (node (lf 5302231115) (lf 5637619758) (lf 5302231115) (lf 5302231115)) (node (lf 66527500755045) (lf 124809469149206) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309875) (lf 972858889278554132) (lf 3309875) (lf 3309875))) (node (node (lf 99517413531813) (lf 8456093724) (lf 99517413531813) (lf 99517413531813)) (node (lf 1712209) (lf 8855473082258443518004) (lf 1712209) (lf 1712209)) (node (lf 16175177957) (lf 124807857881144) (lf 16175177957) (lf 16175177957)) (node (lf 3539301) (lf 1044919782924877850) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 155655) (lf 3506547) (lf 1044957169676255258) (lf 155655)) (node (lf 3825541159) (lf 126450682773532) (lf 3825541159) (lf 3825541159)) (node (lf 132505178595473) (lf 123151745450042) (lf 132505178595473) (lf 132505178595473)) (node (lf 16040911055) (lf 127550328954940) (lf 16040911055) (lf 16040911055))) (node (node (lf 1006739467) (lf 112159246352414) (lf 120960238354480) (lf 1006739467)) (node (lf 33538930286643) (lf 1080958476085461022) (lf 33538930286643) (lf 33538930286643)) (node (lf 66526963769369) (lf 1117012562409111636) (lf 66526963769369) (lf 66526963769369)) (node (lf 16712130791) (lf 122055186415628) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 123154228576314) (lf 12013756563) (lf 12013756563)) (node (lf 97926681115941660810297348) (lf 136347898544158) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1013431976714764496) (lf 124809334849548) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3227925) (lf 1044956069359321102) (lf 3227925) (lf 3227925))) (node (node (lf 15944730714125) (lf 126452293746695) (lf 15944730714125) (lf 15944730714125)) (node (lf 12249124497688531386380) (lf 1117012562409111598) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 136905372803301) (lf 15234105376) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227973) (lf 7674539171474529533974) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335435) (lf 3383707) (lf 107756703416352) (lf 1335435)) (node (lf 3154468875) (lf 981897974504865820) (lf 3154468875) (lf 3154468875)) (node (lf 5704933443) (lf 1035951066443415610) (lf 5704933443) (lf 5704933443)) (node (lf 974965) (lf 1044959922079203408) (lf 974965) (lf 974965))) (node (node (lf 42334217674763) (lf 94566925844524) (lf 1044942872669356092) (lf 42334217674763)) (node (lf 1098977826827436180) (lf 1116991671687872542) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1794139) (lf 136347898544212) (lf 1794139) (lf 1794139)) (node (lf 16712114409) (lf 6124994650483552600078) (lf 16712114409) (lf 16712114409))) (node (node (lf 810731505810817156) (lf 1080976069815566412) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 127008023109831) (lf 1026915279751823404) (lf 127008023109831) (lf 127008023109831)) (node (lf 130307766132901) (lf 1022399588717477908) (lf 130307766132901) (lf 130307766132901)) (node (lf 3359007) (lf 8559982885914686996500) (lf 3359007) (lf 3359007))) (node (node (lf 18144022470673) (lf 123151745007644) (lf 18144022470673) (lf 18144022470673)) (node (lf 8707800064226900869260) (lf 98961684119604) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909355) (lf 90166597746724) (lf 909355) (lf 909355)) (node (lf 3178833) (lf 82467399008278) (lf 3178833) (lf 3178833)))) (node (node (node (lf 188423) (lf 3892543493) (lf 120960238354464) (lf 188423)) (node (lf 95119165653132) (lf 1035945568885194780) (lf 95119165653132) (lf 95119165653132)) (node (lf 12544308436063486509076) (lf 1026932871938080844) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2056439) (lf 666609713886167052) (lf 2056439) (lf 2056439))) (node (node (lf 81604190059559036492267526) (lf 8926167086) (lf 999917877820325958) (lf 81604190059559036492267526)) (node (lf 1414163272303001642) (lf 1117004865827602462) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 9224371956933029609626) (lf 9150621008329054142554) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16712081633) (lf 990876589946519566) (lf 16712081633) (lf 16712081633))) (node (node (lf 1677910037) (lf 131950321729620) (lf 1677910037) (lf 1677910037)) (node (lf 7047159881) (lf 981879285223211052) (lf 7047159881) (lf 7047159881)) (node (lf 131407277777095) (lf 1044959918052671508) (lf 131407277777095) (lf 131407277777095)) (node (lf 3309863) (lf 747678905762365460) (lf 3309863) (lf 3309863))) (node (node (lf 12013838499) (lf 1080958476085461020) (lf 12013838499) (lf 12013838499)) (node (lf 131405666967695) (lf 1116991671688134708) (lf 131405666967695) (lf 131405666967695)) (node (lf 9224444023323630321834) (lf 15234170928) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3539291) (lf 999917874599100438) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1187975) (lf 126450682527749) (lf 91263492030502) (lf 1187975)) (node (lf 62125695688721) (lf 1080989262411497500) (lf 62125695688721) (lf 62125695688721)) (node (lf 135804653068487) (lf 1117005965339295822) (lf 135804653068487) (lf 135804653068487)) (node (lf 958549) (lf 76969035431948) (lf 958549) (lf 958549))) (node (node (lf 5436219409) (lf 1008905279020367879) (lf 5436219409) (lf 5436219409)) (node (lf 5033730115) (lf 1117010363385823262) (lf 5033730115) (lf 5033730115)) (node (lf 123160269340878) (lf 1117019159881777254) (lf 123160269340878) (lf 123160269340878)) (node (lf 3293449) (lf 936826793187737614) (lf 3293449) (lf 3293449))) (node (node (lf 50029859676187) (lf 117656200593415) (lf 50029859676187) (lf 50029859676187)) (node (lf 6107521091) (lf 125351036928046) (lf 6107521091) (lf 6107521091)) (node (lf 66527500755017) (lf 1022407285701640218) (lf 66527500755017) (lf 66527500755017)) (node (lf 3211577) (lf 7305793440084505690132) (lf 3211577) (lf 3211577))) (node (node (lf 8412490009117514285188) (lf 98961684070428) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 62128917192783) (lf 1080962875072053300) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906676909) (lf 16846127160) (lf 15906676909) (lf 15906676909)) (node (lf 3228009) (lf 84666422263834) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 286731) (lf 3424633) (lf 91263223513120) (lf 286731)) (node (lf 7046766629) (lf 927853678659469340) (lf 7046766629) (lf 7046766629)) (node (lf 123709085556881) (lf 136347495596090) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129454063665) (lf 1022435875822960708) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1812062219) (lf 119855827861534) (lf 14899970096) (lf 1812062219)) (node (lf 33538930286613) (lf 113254932529182) (lf 33538930286613) (lf 33538930286613)) (node (lf 103972048137830297449857048) (lf 1080987063388209236) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2023655) (lf 8560172032700990390284) (lf 2023655) (lf 2023655))) (node (node (lf 46731190509587) (lf 131948912001029) (lf 46731190509587) (lf 46731190509587)) (node (lf 8412634141899923931268) (lf 94566456082476) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 811043) (lf 1022401787338113038) (lf 811043) (lf 811043)) (node (lf 3162391) (lf 675621311992741908) (lf 3162391) (lf 3162391))) (node (node (lf 33537319477269) (lf 131949851967495) (lf 33537319477269) (lf 33537319477269)) (node (lf 114912724082829) (lf 123153758814254) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150666052579048063176) (lf 15234203680) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3162439) (lf 82467130441750) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597603) (lf 3506559) (lf 14764441632) (lf 1597603)) (node (lf 1417261) (lf 1117005965339246620) (lf 1417261) (lf 1417261)) (node (lf 14430134467) (lf 1035953265466703930) (lf 14430134467) (lf 14430134467)) (node (lf 974947) (lf 15235530972) (lf 974947) (lf 974947))) (node (node (lf 81000834017453136398098436) (lf 918828890909671468) (lf 120960775290940) (lf 81000834017453136398098436)) (node (lf 1368215) (lf 5637619742) (lf 1368215) (lf 1368215)) (node (lf 1558295504352788506) (lf 8855464093750886432854) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1121531563521933528) (lf 7231799294908138962958) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 47830836387863) (lf 963883579015348302) (lf 47830836387863) (lf 47830836387863)) (node (lf 8486466157489772093574) (lf 94566456180780) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 134705543946405) (lf 1022408384810631188) (lf 134705543946405) (lf 134705543946405)) (node (lf 3244321) (lf 81367887249428) (lf 3244321) (lf 3244321))) (node (node (lf 53328528777241) (lf 8455962652) (lf 53328528777241) (lf 53328528777241)) (node (lf 1695823) (lf 1080962874132086836) (lf 1695823) (lf 1695823)) (node (lf 1958125) (lf 1022431475628900388) (lf 1958125) (lf 1958125)) (node (lf 3424597) (lf 122055857471510) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1237127) (lf 112159246352412) (lf 14899970080) (lf 1237127)) (node (lf 1062944631225090188) (lf 1008926169741606940) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12618104419557713788950) (lf 112158642438220) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2056419) (lf 999880490532110348) (lf 2056419) (lf 2056419))) (node (node (lf 113259362508934) (lf 126452897726510) (lf 8560262142076933308496) (lf 113259362508934)) (node (lf 1414162721943142426) (lf 981897974504865822) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123160135155916) (lf 1117012562812010586) (lf 123160135155916) (lf 123160135155916)) (node (lf 16644964576) (lf 78069352366094) (lf 16644964576) (lf 16644964576))) (node (node (lf 2214797333) (lf 136347495596039) (lf 2214797333) (lf 2214797333)) (node (lf 15638012103) (lf 1080958477025542188) (lf 15638012103) (lf 15638012103)) (node (lf 131407143297191) (lf 124804636540950) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457327) (lf 81367887380500) (lf 3457327) (lf 3457327))) (node (node (lf 55528357404707) (lf 3892690972) (lf 55528357404707) (lf 55528357404707)) (node (lf 131405532684431) (lf 9150548929844295155764) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584194637) (lf 124807723647024) (lf 7584194637) (lf 7584194637)) (node (lf 3440993) (lf 84666153697306) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1187973) (lf 131950455947292) (lf 122056931246118) (lf 1187973)) (node (lf 11216124826914660876304) (lf 1117019159478976540) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 9076798002144061571222) (lf 1026933973194670158) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7852433461) (lf 972854491231813644) (lf 7852433461) (lf 7852433461))) (node (node (lf 1204243) (lf 1116991672560844852) (lf 1204243) (lf 1204243)) (node (lf 13624729795) (lf 1080983764853276702) (lf 13624729795) (lf 13624729795)) (node (lf 193520556769312) (lf 1022399588180606988) (lf 193520556769312) (lf 193520556769312)) (node (lf 3244301) (lf 936826793187835918) (lf 3244301) (lf 3244301))) (node (node (lf 50029859659795) (lf 119855223881735) (lf 50029859659795) (lf 50029859659795)) (node (lf 14698520779) (lf 8456192046) (lf 14698520779) (lf 14698520779)) (node (lf 62129454227497) (lf 124804905009178) (lf 62129454227497) (lf 62129454227497)) (node (lf 3326265) (lf 990906277163565076) (lf 3326265) (lf 3326265))) (node (node (lf 1368103) (lf 1026919677798285340) (lf 1368103) (lf 1368103)) (node (lf 62128917192777) (lf 963882476215304250) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584211047) (lf 124807723647036) (lf 7584211047) (lf 7584211047)) (node (lf 3391851) (lf 936833390257602586) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 548899) (lf 3375485) (lf 4026925088) (lf 548899)) (node (lf 11342766245) (lf 1008918473160097820) (lf 11342766245) (lf 11342766245)) (node (lf 8265082710607389065360) (lf 1080981565829988410) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16175194345) (lf 1022431477910601798) (lf 16175194345) (lf 16175194345))) (node (node (lf 13624254603) (lf 126452897726494) (lf 120960238354488) (lf 13624254603)) (node (lf 93091568025198314593337364) (lf 123151745138718) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 136903762043081) (lf 1080989262411497556) (lf 136903762043081) (lf 136903762043081)) (node (lf 66527500640313) (lf 666610812324053006) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 46732801187861) (lf 136348368306234) (lf 46732801187861) (lf 46732801187861)) (node (lf 1630279) (lf 7896017206044386557996) (lf 1630279) (lf 1630279)) (node (lf 1859747) (lf 78071969841166) (lf 1859747) (lf 1859747)) (node (lf 3293463) (lf 693635708623208468) (lf 3293463) (lf 3293463))) (node (node (lf 10478020867438799962124) (lf 136347898544135) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 114912724033677) (lf 125352782102574) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052579047833768) (lf 124809065988128) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3244363) (lf 936831191234117654) (lf 3244363) (lf 3244363)))) (node (node (node (lf 303109) (lf 94560953008133) (lf 936856480001851424) (lf 303109)) (node (lf 26941055082509) (lf 123151745450012) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933972369477) (lf 1080990361923141690) (lf 48933972369477) (lf 48933972369477)) (node (lf 811059) (lf 639588115048153100) (lf 811059) (lf 811059))) (node (node (lf 774698310208405636) (lf 1026915279751708679) (lf 990900782826569796) (lf 774698310208405636)) (node (lf 135251876954262) (lf 125351036928030) (lf 135251876954262) (lf 135251876954262)) (node (lf 122610379350171) (lf 1035945570495938646) (lf 122610379350171) (lf 122610379350171)) (node (lf 25502318652) (lf 999881590177972238) (lf 25502318652) (lf 25502318652))) (node (node (lf 10256777027746147745798) (lf 113258758389838) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 5436416071) (lf 8412643133699505373228) (lf 5436416071) (lf 5436416071)) (node (lf 9003056068993060733092) (lf 124804502355988) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3195173) (lf 120956211429396) (lf 3195173) (lf 3195173))) (node (node (lf 10625756950164884652056) (lf 918828887084204060) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12322785372643846045710) (lf 8486421107193269551156) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 1958115) (lf 1044959919126413348) (lf 1958115) (lf 1958115)) (node (lf 3211609) (lf 7305793441184017317910) (lf 3211609) (lf 3211609)))) (node (node (node (lf 139271) (lf 5637373959) (lf 90163980402724) (lf 139271)) (node (lf 26941189316623) (lf 1117012562409111580) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311441748119) (lf 8855464088253328293964) (lf 119311441748119) (lf 119311441748119)) (node (lf 1728691) (lf 999881590043754508) (lf 1728691) (lf 1728691))) (node (node (lf 2214731791) (lf 136348368306222) (lf 1044956074325377112) (lf 2214731791)) (node (lf 33539064438813) (lf 117653516222494) (lf 33539064438813) (lf 33539064438813)) (node (lf 15034196172) (lf 8855473106447699329120) (lf 15034196172) (lf 15034196172)) (node (lf 3293443) (lf 120955808776206) (lf 3293443) (lf 3293443))) (node (node (lf 5972959257) (lf 1008923973335646294) (lf 5972959257) (lf 5972959257)) (node (lf 14564335817) (lf 1080962874132037678) (lf 14564335817) (lf 14564335817)) (node (lf 9076843046387410583718) (lf 1022425977131155478) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3260721) (lf 81367887446036) (lf 3260721) (lf 3260721))) (node (node (lf 88255274414891845003001860) (lf 123151745138716) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8781587041621250719886) (lf 8486529193584326639668) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7315693613) (lf 127558583386160) (lf 7315693613) (lf 7315693613)) (node (lf 3391845) (lf 936833390257373210) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1253521) (lf 8455946245) (lf 127550328602672) (lf 1253521)) (node (lf 3959840787) (lf 136347898544156) (lf 3959840787) (lf 3959840787)) (node (lf 1777753) (lf 1008923970718318676) (lf 1777753) (lf 1777753)) (node (lf 136355885383860) (lf 990882087370522636) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 1812127763) (lf 112159112134714) (lf 1812127763) (lf 1812127763)) (node (lf 1613893) (lf 123153758814238) (lf 1613893) (lf 1613893)) (node (lf 15101321437) (lf 124803965386764) (lf 15101321437) (lf 15101321437)) (node (lf 3162383) (lf 990899679691046926) (lf 3162383) (lf 3162383))) (node (node (lf 10403070090) (lf 1080987064931844192) (lf 10403070090) (lf 10403070090)) (node (lf 13893197963) (lf 113258154016814) (lf 13893197963) (lf 13893197963)) (node (lf 66528037642281) (lf 1022435873004388378) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473723) (lf 1044956069761974292) (lf 3473723) (lf 3473723))) (node (node (lf 10847144904496058220550) (lf 98964502642716) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 101553901350691461164236816) (lf 1035940071326974010) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8523735143) (lf 124808529051708) (lf 8523735143) (lf 8523735143)) (node (lf 3408241) (lf 1044919782925107226) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 155653) (lf 3359091) (lf 990910675612794906) (lf 155653)) (node (lf 1384489) (lf 119852807700508) (lf 1384489) (lf 1384489)) (node (lf 123709085573321) (lf 1035941170838618170) (lf 123709085573321) (lf 123709085573321)) (node (lf 7449731119) (lf 16846127164) (lf 7449731119) (lf 7449731119))) (node (node (lf 1646761) (lf 3892559877) (lf 14764441648) (lf 1646761)) (node (lf 1466531) (lf 94563637493790) (lf 1466531) (lf 1466531)) (node (lf 53332287332377) (lf 117656200593492) (lf 53332287332377) (lf 53332287332377)) (node (lf 8523800679) (lf 936825693676208140) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403111059) (lf 9060384826) (lf 10403111059) (lf 10403111059)) (node (lf 55531042086981) (lf 126452293746718) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101305049) (lf 1022425976460066828) (lf 15101305049) (lf 15101305049)) (node (lf 3326223) (lf 990910674807488526) (lf 3326223) (lf 3326223))) (node (node (lf 18143888236565) (lf 125352782102535) (lf 18143888236565) (lf 18143888236565)) (node (lf 44535388872717) (lf 1117010363385823278) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835916005) (lf 1044959918455324698) (lf 136904835916005) (lf 136904835916005)) (node (lf 3547567) (lf 693636810013884438) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204359) (lf 3506557) (lf 118753161838624) (lf 1204359)) (node (lf 3959791659) (lf 112158642372636) (lf 3959791659) (lf 3959791659)) (node (lf 1728595) (lf 1080983764853276730) (lf 1728595) (lf 1728595)) (node (lf 16175177937) (lf 1022435876628267088) (lf 16175177937) (lf 16175177937))) (node (node (lf 13624369291) (lf 8926511134) (lf 127558113624120) (lf 13624369291)) (node (lf 134152566751396) (lf 981883680853491742) (lf 134152566751396) (lf 134152566751396)) (node (lf 1117012018962432152) (lf 126452293746772) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16712130793) (lf 990873291411587086) (lf 16712130793) (lf 16712130793))) (node (node (lf 99516071190675) (lf 1008918475777507404) (lf 99516071190675) (lf 99516071190675)) (node (lf 98531217821735768226848774) (lf 94563637608492) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 107598678076771388835266596) (lf 124809334865934) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440925) (lf 7674539170375017906196) (lf 3440925) (lf 3440925))) (node (node (lf 1288047087694594062) (lf 3892559900) (lf 1288047087694594062) (lf 1288047087694594062)) (node (lf 130306960629901) (lf 136347898544174) (lf 130306960629901) (lf 130306960629901)) (node (lf 892971) (lf 1022408385884373028) (lf 892971) (lf 892971)) (node (lf 3408207) (lf 999889287296352278) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1613957) (lf 98964972404764) (lf 122059078811680) (lf 1613957)) (node (lf 90673421238057828838834188) (lf 8456405020) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12544308436063486623764) (lf 136347898544186) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2007267) (lf 5682263784414951669772) (lf 2007267) (lf 2007267))) (node (node (lf 1171471) (lf 8925954094) (lf 8560262135479863541828) (lf 1171471)) (node (lf 1405189058262794264) (lf 112155823800350) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 122610245001371) (lf 8855464095949909688410) (lf 122610245001371) (lf 122610245001371)) (node (lf 25636626550) (lf 7231817309306648477710) (lf 25636626550) (lf 25636626550))) (node (node (lf 14429642899) (lf 125353251864660) (lf 14429642899) (lf 14429642899)) (node (lf 7047028805) (lf 963864886713696300) (lf 7047028805) (lf 7047028805)) (node (lf 108203214782563847118798886) (lf 1022435872601735188) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211559) (lf 7231862348601457147924) (lf 3211559) (lf 3211559))) (node (node (lf 3422855203) (lf 1008900880973791260) (lf 3422855203) (lf 3422855203)) (node (lf 114912858267791) (lf 1026919677798547508) (lf 114912858267791) (lf 114912858267791)) (node (lf 1859755) (lf 1022431475763118118) (lf 1859755) (lf 1859755)) (node (lf 3440987) (lf 990906277297782806) (lf 3440987) (lf 3440987)))) (node (node (node (lf 598041) (lf 125351036682245) (lf 972867685371576356) (lf 598041)) (node (lf 11142328842320922066958) (lf 1117015860944044060) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 135804250415255) (lf 9150666036628746534988) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121131093) (lf 7969687071156861091852) (lf 8121131093) (lf 8121131093))) (node (node (lf 5435957261) (lf 927840488345157684) (lf 5435957261) (lf 5435957261)) (node (lf 4094009373) (lf 8456405022) (lf 4094009373) (lf 4094009373)) (node (lf 1008928926708973774) (lf 1080989263351119972) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3211529) (lf 7305658328797149446158) (lf 3211529) (lf 3211529))) (node (node (lf 118757524684948) (lf 1117010363385823237) (lf 118757524684948) (lf 118757524684948)) (node (lf 6107537483) (lf 117653516009518) (lf 6107537483) (lf 6107537483)) (node (lf 57731273498697) (lf 138003608682518) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424565) (lf 120956211658772) (lf 3424565) (lf 3424565))) (node (node (lf 125905692598437) (lf 98959939239964) (lf 125905692598437) (lf 125905692598437)) (node (lf 53331750412365) (lf 9150620987438333214772) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175177933) (lf 124808529051704) (lf 16175177933) (lf 16175177933)) (node (lf 3359079) (lf 7969732114849716273178) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 286727) (lf 3252619) (lf 90163711868960) (lf 286727)) (node (lf 7046766631) (lf 131948912001052) (lf 7046766631) (lf 7046766631)) (node (lf 123709085556937) (lf 125351037141050) (lf 123709085556937) (lf 123709085556937)) (node (lf 1974385) (lf 127558583386172) (lf 1974385) (lf 1974385))) (node (node (lf 1812045835) (lf 113258757996574) (lf 122059749982256) (lf 1812045835)) (node (lf 31339638579221) (lf 94566456066078) (lf 31339638579221) (lf 31339638579221)) (node (lf 103971162662587912732344344) (lf 119855223881812) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16712130775) (lf 1044912086343712780) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161240211) (lf 123154362794042) (lf 14161240211) (lf 14161240211)) (node (lf 97926681115943860034904068) (lf 94561892679724) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 827491) (lf 124809469067276) (lf 827491) (lf 827491)) (node (lf 3277077) (lf 1044957168870948878) (lf 3277077) (lf 3277077))) (node (node (lf 33537051025429) (lf 126452897923174) (lf 33537051025429) (lf 33537051025429)) (node (lf 12249124496039062568972) (lf 119855223881774) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 136904835899593) (lf 16844718112) (lf 136904835899593) (lf 136904835899593)) (node (lf 3260741) (lf 990876590483390486) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1597579) (lf 3408255) (lf 108856349261856) (lf 1597579)) (node (lf 11611234467) (lf 1008919572671741980) (lf 11611234467) (lf 11611234467)) (node (lf 5704933395) (lf 1080987063388209210) (lf 5704933395) (lf 5704933395)) (node (lf 958563) (lf 124809335472216) (lf 958563) (lf 958563))) (node (node (lf 42334217805837) (lf 810742499852582956) (lf 120959567183932) (lf 42334217805837)) (node (lf 134152566636692) (lf 98964502642718) (lf 134152566636692) (lf 134152566636692)) (node (lf 190221619183690) (lf 8855419057754612645974) (lf 190221619183690) (lf 190221619183690)) (node (lf 16712114393) (lf 675618012652552206) (lf 16712114393) (lf 16712114393))) (node (node (lf 98966046916740) (lf 1117004865827602437) (lf 98966046916740) (lf 98966046916740)) (node (lf 7896134315035445444742) (lf 1035922479140782124) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 134705812644037) (lf 1022401787740766228) (lf 134705812644037) (lf 134705812644037)) (node (lf 3490079) (lf 738671705165398036) (lf 3490079) (lf 3490079))) (node (node (lf 53328528793629) (lf 125351036698652) (lf 53328528793629) (lf 53328528793629)) (node (lf 8707854109071898132620) (lf 981883680853540916) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 811051) (lf 124805576097828) (lf 811051) (lf 811051)) (node (lf 3244369) (lf 122055857405974) (lf 3244369) (lf 3244369)))) (node (node (node (lf 319495) (lf 8925954076) (lf 122059749982240) (lf 319495)) (node (lf 129753983303844) (lf 1080981565829988380) (lf 129753983303844) (lf 129753983303844)) (node (lf 1761367) (lf 1035940071327039564) (lf 1761367) (lf 1761367)) (node (lf 2023651) (lf 666609714691473420) (lf 2023651) (lf 2023651))) (node (node (lf 81605370651179753903570950) (lf 123154228576302) (lf 122060556255302) (lf 81605370651179753903570950)) (node (lf 1414163272303001626) (lf 112158642372638) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 9224362949183415074970) (lf 1035947769519194202) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2040049) (lf 999883789201260558) (lf 2040049) (lf 2040049))) (node (node (lf 2214797335) (lf 131950455947348) (lf 2214797335) (lf 2214797335)) (node (lf 13490512069) (lf 1026915281496997932) (lf 13490512069) (lf 13490512069)) (node (lf 135805324288199) (lf 1022401787874983958) (lf 135805324288199) (lf 135805324288199)) (node (lf 3326247) (lf 747678906030800916) (lf 3326247) (lf 3326247))) (node (node (lf 11476983971) (lf 1116987273641295900) (lf 11476983971) (lf 11476983971)) (node (lf 122609439695047) (lf 98964502904884) (lf 122609439695047) (lf 122609439695047)) (node (lf 1941613) (lf 6644269104) (lf 1941613) (lf 1941613)) (node (lf 3318163) (lf 122060555862038) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1253511) (lf 126452897726492) (lf 1044926379994775590) (lf 1253511)) (node (lf 11215841098488869093392) (lf 1117018059967332380) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122609976533143) (lf 113258154065998) (lf 122609976533143) (lf 122609976533143)) (node (lf 958517) (lf 76969572302860) (lf 958517) (lf 958517))) (node (node (lf 9731956877) (lf 1035926879402246196) (lf 9731956877) (lf 9731956877)) (node (lf 13356277955) (lf 117656200593438) (lf 13356277955) (lf 13356277955)) (node (lf 1843297) (lf 1117024657439916144) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 122055320535054) (lf 3326217) (lf 3326217))) (node (node (lf 50029725442067) (lf 1008926172358901850) (lf 50029725442067) (lf 50029725442067)) (node (lf 99739700883462732043010058) (lf 126450682773550) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500754985) (lf 124804904910874) (lf 66527500754985) (lf 66527500754985)) (node (lf 3227961) (lf 990899680093700116) (lf 3227961) (lf 3227961))) (node (node (lf 8412526037914533249156) (lf 963869282075574300) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 53331750412305) (lf 1116991672091082804) (lf 53331750412305) (lf 53331750412305)) (node (lf 15906480301) (lf 15235530808) (lf 15906480301) (lf 15906480301)) (node (lf 3309929) (lf 972862187813339162) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 548875) (lf 3449251) (lf 91263491948576) (lf 548875)) (node (lf 3825606697) (lf 112155823800348) (lf 3825606697) (lf 3825606697)) (node (lf 132505178579089) (lf 8456405050) (lf 132505178579089) (lf 132505178579089)) (node (lf 13577312605488510992464) (lf 124809335308356) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9597722763) (lf 123154362794014) (lf 114354578489400) (lf 9597722763)) (node (lf 31339638464533) (lf 5637521438) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709622509769) (lf 1117015860944044116) (lf 123709622509769) (lf 123709622509769)) (node (lf 2023639) (lf 990906276626694156) (lf 2023639) (lf 2023639))) (node (node (lf 46732801122323) (lf 131950321729594) (lf 46732801122323) (lf 46732801122323)) (node (lf 1026930679425286276) (lf 810742494819418156) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876195) (lf 124804099473422) (lf 1876195) (lf 1876195)) (node (lf 3211543) (lf 7674521155976508391444) (lf 3211543) (lf 3211543))) (node (node (lf 33537319477261) (lf 131950456062064) (lf 33537319477261) (lf 33537319477261)) (node (lf 121509793849485) (lf 1035953265466703918) (lf 121509793849485) (lf 121509793849485)) (node (lf 9150666052579048063144) (lf 124807723647008) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3211591) (lf 82467398877206) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7158066364012550996100) (lf 3539327) (lf 14898659360) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 113258154016796) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430134419) (lf 1080989262411497530) (lf 14430134419) (lf 14430134419)) (node (lf 974931) (lf 16846143708) (lf 974931) (lf 974931))) (node (node (lf 95117487743115) (lf 918828887084204039) (lf 14899970108) (lf 95117487743115)) (node (lf 2023591) (lf 117653516009502) (lf 2023591) (lf 2023591)) (node (lf 1558295504352788506) (lf 9150611998930776129622) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 2056411) (lf 7305586271203111387150) (lf 2056411) (lf 2056411))) (node (node (lf 47830836371475) (lf 1008919575289135182) (lf 47830836371475) (lf 47830836371475)) (node (lf 8486466157489704943750) (lf 918828887621337132) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003074085041039229124) (lf 124804502257684) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3277089) (lf 882786895388737556) (lf 3277089) (lf 3277089))) (node (node (lf 53328528777233) (lf 94561087356956) (lf 53328528777233) (lf 53328528777233)) (node (lf 44535523139655) (lf 1116991671687921716) (lf 44535523139655) (lf 44535523139655)) (node (lf 1941731) (lf 1022435873675477028) (lf 1941731) (lf 1941731)) (node (lf 3490133) (lf 936831191234347030) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1368199) (lf 113254932381701) (lf 127558113624096) (lf 1368199)) (node (lf 129753983254668) (lf 1026940568519524380) (lf 129753983254668) (lf 129753983254668)) (node (lf 103367511405016791359471638) (lf 9150548943038434689100) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056403) (lf 8559955859918876213260) (lf 2056403) (lf 2056403))) (node (node (lf 113259295359110) (lf 131950321729582) (lf 122060556337232) (lf 113259295359110)) (node (lf 33539064504365) (lf 1080977167783411742) (lf 33539064504365) (lf 33539064504365)) (node (lf 15034196186) (lf 8486529217773582450784) (lf 15034196186) (lf 15034196186)) (node (lf 3162371) (lf 882783596853854222) (lf 3162371) (lf 3162371))) (node (node (lf 3825410069) (lf 8456404997) (lf 3825410069) (lf 3825410069)) (node (lf 14027399365) (lf 1116987274044571692) (lf 14027399365) (lf 14027399365)) (node (lf 9076870068535266394310) (lf 82470016352278) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178801) (lf 972858889278455828) (lf 3178801) (lf 3178801))) (node (node (lf 55528894341157) (lf 5637521436) (lf 55528894341157) (lf 55528894341157)) (node (lf 131406606491791) (lf 8855419039062914973748) (lf 131406606491791) (lf 131406606491791)) (node (lf 7584194605) (lf 124808529051696) (lf 7584194605) (lf 7584194605)) (node (lf 3490145) (lf 84666422132762) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1253509) (lf 136348368306204) (lf 999913477626265638) (lf 1253509)) (node (lf 1466419) (lf 126452293746716) (lf 1466419) (lf 1466419)) (node (lf 9076770979996205891734) (lf 1035941172449427534) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712114405) (lf 120955674558476) (lf 16712114405) (lf 16712114405))) (node (node (lf 1543675923) (lf 1116991671687872519) (lf 1543675923) (lf 1543675923)) (node (lf 14161600707) (lf 1117012562409111582) (lf 14161600707) (lf 14161600707)) (node (lf 193520556703776) (lf 1022401787203895308) (lf 193520556703776) (lf 193520556703776)) (node (lf 3260685) (lf 120955809005582) (lf 3260685) (lf 3260685))) (node (node (lf 50029859659787) (lf 1026943867054456839) (lf 50029859659787) (lf 50029859659787)) (node (lf 13758980235) (lf 112155823800366) (lf 13758980235) (lf 13758980235)) (node (lf 66527500738633) (lf 1022424877887946778) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359035) (lf 999913476418306068) (lf 3359035) (lf 3359035))) (node (node (lf 56628003282983) (lf 1035926877187244060) (lf 56628003282983) (lf 56628003282983)) (node (lf 101553310987325458780586000) (lf 981896874993221690) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523751535) (lf 108858295500860) (lf 8523751535) (lf 8523751535)) (node (lf 3457387) (lf 972862187813437466) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 114354578391072) (lf 77978150488493595035746308)) (node (lf 15637749927) (lf 1026932871938015260) (lf 15637749927) (lf 15637749927)) (node (lf 8855378520966094717072) (lf 1117010363385823290) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507192074449) (lf 1022435875957178438) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10403045515) (lf 131950455947294) (lf 122059749982264) (lf 10403045515)) (node (lf 93091568025196665124454420) (lf 131948911902750) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 136903762043033) (lf 1117018059967332436) (lf 136903762043033) (lf 136903762043033)) (node (lf 13872496543863466164312) (lf 666610814203101198) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 83417800140907063963435012) (lf 136348502523962) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 47834057990211) (lf 8264952087519248678956) (lf 47834057990211) (lf 47834057990211)) (node (lf 1876069) (lf 1022424877082640398) (lf 1876069) (lf 1876069)) (node (lf 3326231) (lf 693635709696950292) (lf 3326231) (lf 3326231))) (node (node (lf 18144022454295) (lf 136348502573176) (lf 18144022454295) (lf 18144022454295)) (node (lf 130306960662733) (lf 1080990361923141678) (lf 130306960662733) (lf 130306960662733)) (node (lf 9150666052578913616040) (lf 15235514400) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3391821) (lf 972859988789952534) (lf 3391821) (lf 3391821)))) (node (node (node (lf 565253) (lf 94567060045852) (lf 972885277557686304) (lf 565253)) (node (lf 33538393350157) (lf 125351037141020) (lf 33538393350157) (lf 33538393350157)) (node (lf 48933972369429) (lf 1117019159478976570) (lf 48933972369429) (lf 48933972369429)) (node (lf 679987) (lf 639588116121894924) (lf 679987) (lf 679987))) (node (node (lf 918813498284261508) (lf 1080958476085460999) (lf 8560181070686570725444) (lf 918813498284261508)) (node (lf 66524279119913) (lf 126450682773534) (lf 66524279119913) (lf 66524279119913)) (node (lf 121510733439131) (lf 9150666042126304673878) (lf 121510733439131) (lf 121510733439131)) (node (lf 25502253116) (lf 693632410088325134) (lf 25502253116) (lf 25502253116))) (node (node (lf 10256777031044749778950) (lf 117656804573268) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 5973286983) (lf 1008900880974118956) (lf 5973286983) (lf 5973286983)) (node (lf 9003074083391570215076) (lf 1022424877485293588) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227941) (lf 122055723057172) (lf 3227941) (lf 3227941))) (node (node (lf 10625756950164884619280) (lf 927836086473162780) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12322920481182758551566) (lf 9150503893848021368884) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2056431) (lf 124805710217254) (lf 2056431) (lf 2056431)) (node (lf 3277145) (lf 990899680227917846) (lf 3277145) (lf 3277145)))) (node (node (node (lf 204807) (lf 9060384796) (lf 1044925280483147812) (lf 204807)) (node (lf 11142049619144025096206) (lf 119855223881756) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 122610110881991) (lf 9150611993433217990732) (lf 122610110881991) (lf 122610110881991)) (node (lf 9224480056518695862450) (lf 693631310576697356) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288473615) (lf 8926511150) (lf 3288473615) (lf 3288473615)) (node (lf 4094124077) (lf 119852807913502) (lf 4094124077) (lf 4094124077)) (node (lf 123710025195735) (lf 1035951068054077536) (lf 123710025195735) (lf 123710025195735)) (node (lf 3416479) (lf 122055320403982) (lf 3416479) (lf 3416479))) (node (node (lf 5973155865) (lf 1026938371845161046) (lf 5973155865) (lf 5973155865)) (node (lf 15638077641) (lf 98964502642734) (lf 15638077641) (lf 15638077641)) (node (lf 9076870067985174806694) (lf 1022431474689376278) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309873) (lf 936830091722686484) (lf 3309873) (lf 3309873))) (node (node (lf 99517413499043) (lf 125351036829724) (lf 99517413499043) (lf 99517413499043)) (node (lf 8781650092566125297806) (lf 8855464075059188760628) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 893005) (lf 6644269112) (lf 893005) (lf 893005)) (node (lf 3424613) (lf 972862187813208090) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1384593) (lf 8455946247) (lf 107756703416368) (lf 1384593)) (node (lf 11289668610479358230546) (lf 94561087356958) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 53332287348821) (lf 1026938369496236116) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023543) (lf 76969840869388) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 112155286781959) (lf 10134659219) (lf 10134659219)) (node (lf 55531042021443) (lf 1080989262411497502) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025179345) (lf 124803965452300) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211535) (lf 990900779202691086) (lf 3211535) (lf 3211535))) (node (node (lf 119857170497674) (lf 123154363039840) (lf 119857170497674) (lf 119857170497674)) (node (lf 14698504387) (lf 123151745450030) (lf 14698504387) (lf 14698504387)) (node (lf 108807456308923179341512744) (lf 124809334964250) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3506491) (lf 1044957169273602068) (lf 3506491) (lf 3506491))) (node (node (lf 10847144907794660253702) (lf 112155286781980) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 114912858317001) (lf 1080976068271767610) (lf 114912858317001) (lf 114912858317001)) (node (lf 7449927759) (lf 118753900298300) (lf 7449927759) (lf 7449927759)) (node (lf 3441009) (lf 7969876230037792391194) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 548869) (lf 3391859) (lf 999917874867535898) (lf 548869)) (node (lf 2751782949) (lf 123151745237020) (lf 2751782949) (lf 2751782949)) (node (lf 132505178595529) (lf 1080977167783411770) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194343) (lf 14898978876) (lf 16175194343) (lf 16175194343))) (node (node (lf 7379454317793767374980) (lf 3892559879) (lf 14898659376) (lf 7379454317793767374980)) (node (lf 1466515) (lf 963864884028997662) (lf 1466515) (lf 1466515)) (node (lf 66526426865737) (lf 1008926169741606996) (lf 66526426865737) (lf 66526426865737)) (node (lf 8523800663) (lf 972854491232043020) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013723795) (lf 117656804573242) (lf 12013723795) (lf 12013723795)) (node (lf 97926090784102505085681668) (lf 1117024657037197342) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101305041) (lf 1022431474018287628) (lf 15101305041) (lf 15101305041)) (node (lf 3178773) (lf 999917874062229518) (lf 3178773) (lf 3178773))) (node (node (lf 18143888236557) (lf 125353386295396) (lf 18143888236557) (lf 18143888236557)) (node (lf 12249124497688531386436) (lf 117656200593454) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 136905372803303) (lf 124805575901216) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178821) (lf 7231817313704694988822) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597575) (lf 3539325) (lf 14764408864) (lf 1597575)) (node (lf 3154468899) (lf 113255335444508) (lf 3154468899) (lf 3154468899)) (node (lf 5839167571) (lf 119855223881786) (lf 5839167571) (lf 5839167571)) (node (lf 16175145169) (lf 124809335406672) (lf 16175145169) (lf 16175145169))) (node (node (lf 7453250302387237781643) (lf 8455962631) (lf 972885277557686332) (lf 7453250302387237781643)) (node (lf 134152566751380) (lf 1008905279020367902) (lf 134152566751380) (lf 134152566751380)) (node (lf 9150593986187843141784) (lf 1117024657037197396) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16712130777) (lf 999880490666328078) (lf 16712130777) (lf 16712130777))) (node (node (lf 810731505810817156) (lf 1035940073541779532) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 98531217821735768159698950) (lf 981879282807029804) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 134706081112293) (lf 124809469083662) (lf 134706081112293) (lf 134706081112293)) (node (lf 3490077) (lf 990876590349172756) (lf 3490077) (lf 3490077))) (node (node (lf 1288047087694561294) (lf 5637390364) (lf 1288047087694561294) (lf 1288047087694561294)) (node (lf 8707854109071898132676) (lf 918833285130829876) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909411) (lf 124805575999524) (lf 909411) (lf 909411)) (node (lf 3457359) (lf 7305658333195195957270) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1105927) (lf 98959536390151) (lf 1044943972181000224) (lf 1105927)) (node (lf 95119232770189) (lf 1008923970718318620) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974708232082422267924) (lf 963882476215369804) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2007251) (lf 666609712812425228) (lf 2007251) (lf 2007251))) (node (node (lf 25840603766799) (lf 112159112134702) (lf 122060556238916) (lf 25840603766799)) (node (lf 11511308765289616048152) (lf 963882476215304222) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9224371956933029675210) (lf 9150612001129799385178) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 25636626542) (lf 7305604285601620901902) (lf 25636626542) (lf 25636626542))) (node (node (lf 963853893275631750) (lf 126452763508820) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 5973352521) (lf 8412697176895033917484) (lf 5973352521) (lf 5973352521)) (node (lf 108203214782563297027211302) (lf 124809334915092) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227943) (lf 7674584206371291693076) (lf 3227943) (lf 3227943))) (node (node (lf 11208532131) (lf 1026915279751708700) (lf 11208532131) (lf 11208532131)) (node (lf 131406606508239) (lf 1035926877187506228) (lf 131406606508239) (lf 131406606508239)) (node (lf 2056363) (lf 124809335062566) (lf 2056363) (lf 2056363)) (node (lf 3473755) (lf 999913476552523798) (lf 3473755) (lf 3473755)))) (node (node (node (lf 598057) (lf 125351036682247) (lf 990906278237306916) (lf 598057)) (node (lf 26941189365801) (lf 123153758814236) (lf 26941189365801) (lf 26941189365801)) (node (lf 122609976631495) (lf 1080976069211586636) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121131061) (lf 990876589812301836) (lf 8121131061) (lf 8121131061))) (node (node (lf 3288604689) (lf 98964972666932) (lf 3288604689) (lf 3288604689)) (node (lf 11658617006051033448476) (lf 981902372551442462) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 123160269373654) (lf 1117018060370149476) (lf 123160269373654) (lf 123160269373654)) (node (lf 3227913) (lf 990883187016384526) (lf 3227913) (lf 3227913))) (node (node (lf 1269787) (lf 1117010364392734806) (lf 1269787) (lf 1269787)) (node (lf 6107553867) (lf 119852807700526) (lf 6107553867) (lf 6107553867)) (node (lf 57731273498665) (lf 1044959918186889238) (lf 57731273498665) (lf 57731273498665)) (node (lf 3473717) (lf 122055723286548) (lf 3473717) (lf 3473717))) (node (node (lf 125906229502117) (lf 918833285130780700) (lf 125906229502117) (lf 125906229502117)) (node (lf 62127843434573) (lf 1035926878798266420) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175177901) (lf 124809065988152) (lf 16175177901) (lf 16175177901)) (node (lf 3424615) (lf 747682204297248794) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 548871) (lf 3375481) (lf 90163980304416) (lf 548871)) (node (lf 3288670245) (lf 136347495383068) (lf 3288670245) (lf 3288670245)) (node (lf 132505178579145) (lf 126450682986554) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129722695761) (lf 1022425980218163268) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 2885787659) (lf 9060384798) (lf 120960775290928) (lf 2885787659)) (node (lf 33538661834773) (lf 98959536537630) (lf 33538661834773) (lf 33538661834773)) (node (lf 103972048106303450790821912) (lf 1026943867054456916) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2040055) (lf 7969876222341210996748) (lf 2040055) (lf 2040055))) (node (node (lf 7748434236364146507923) (lf 125353251864634) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 125907840344261) (lf 918828887084220460) (lf 125907840344261) (lf 125907840344261)) (node (lf 843875) (lf 1044959917515800588) (lf 843875) (lf 843875)) (node (lf 3293461) (lf 675621310113693716) (lf 3293461) (lf 3293461))) (node (node (lf 33537051025421) (lf 131949851967493) (lf 33537051025421) (lf 33537051025421)) (node (lf 12249124497688531337228) (lf 1080987063388209198) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 136904835899561) (lf 15234170912) (lf 136904835899561) (lf 136904835899561)) (node (lf 3293509) (lf 999883789738131478) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1335443) (lf 3441023) (lf 114354578489376) (lf 1335443)) (node (lf 11611234443) (lf 1026933971449659420) (lf 11611234443) (lf 11611234443)) (node (lf 6107619411) (lf 1117015860944044090) (lf 6107619411) (lf 6107619411)) (node (lf 958547) (lf 124809469689944) (lf 958547) (lf 958547))) (node (node (lf 80999653353768227677749252) (lf 810742494416699399) (lf 120960238354492) (lf 80999653353768227677749252)) (node (lf 1466535) (lf 112155286781982) (lf 1466535) (lf 1466535)) (node (lf 190221619183642) (lf 9150566962934502342742) (lf 190221619183642) (lf 190221619183642)) (node (lf 136905641238745) (lf 675618013189423118) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 98966248267908) (lf 112158642372613) (lf 98966248267908) (lf 98966248267908)) (node (lf 8486430125394151096454) (lf 1080958476085575724) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 134705812644005) (lf 124804502126612) (lf 134705812644005) (lf 134705812644005)) (node (lf 3178785) (lf 81367081943060) (lf 3178785) (lf 3178785))) (node (node (lf 53328528793625) (lf 131948911771676) (lf 53328528793625) (lf 53328528793625)) (node (lf 8707854107422429315212) (lf 1008905279020417076) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 614443) (lf 1022424878559035428) (lf 614443) (lf 614443)) (node (lf 3342673) (lf 972859988790149142) (lf 3342673) (lf 3342673)))) (node (node (node (lf 581639) (lf 3892543495) (lf 120960775290912) (lf 581639)) (node (lf 1062944631225090188) (lf 1117010363385823260) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48934106488855) (lf 1080976068271833164) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023635) (lf 7674512144379207122956) (lf 2023635) (lf 2023635))) (node (node (lf 79174434898054) (lf 123154362794030) (lf 990910679236673616) (lf 79174434898054)) (node (lf 1414163272302936090) (lf 113255335444510) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 9224371956382669815962) (lf 9150666044325327929434) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2040033) (lf 78068547059726) (lf 2040033) (lf 2040033))) (node (node (lf 3825410071) (lf 136347495596037) (lf 3825410071) (lf 3825410071)) (node (lf 14027399367) (lf 8855473077860397006892) (lf 14027399367) (lf 14027399367)) (node (lf 135805324288167) (lf 124804636344342) (lf 135805324288167) (lf 135805324288167)) (node (lf 3457325) (lf 990883187419037716) (lf 3457325) (lf 3457325))) (node (node (lf 8338730055520019054755) (lf 94566456066076) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 113813078204559) (lf 8412679166894570913844) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584194661) (lf 15234203696) (lf 7584194661) (lf 7584194661)) (node (lf 3375457) (lf 1044957169407819798) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1384583) (lf 131950321729564) (lf 1044926379994841126) (lf 1384583)) (node (lf 91882494582086001678942224) (lf 125352782102556) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9076798002144061571270) (lf 8265105228598277226574) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852564565) (lf 76969840738316) (lf 7852564565) (lf 7852564565))) (node (node (lf 14026940559) (lf 1080962875676033076) (lf 14026940559) (lf 14026940559)) (node (lf 13624713411) (lf 1008926169741606942) (lf 13624713411) (lf 13624713411)) (node (lf 53332287299617) (lf 16845135932) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178765) (lf 891790796243009550) (lf 3178765) (lf 3178765))) (node (node (lf 32437539397643) (lf 1035947770123173978) (lf 32437539397643) (lf 32437539397643)) (node (lf 13893214411) (lf 131948912001070) (lf 13893214411) (lf 13893214411)) (node (lf 66528037642341) (lf 124804904976410) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277113) (lf 999906879348441108) (lf 3277113) (lf 3277113))) (node (node (lf 8412526040113556504708) (lf 981883680853491740) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 62128917192781) (lf 927853678659469370) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080994217999302828) (lf 127558583386168) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3342697) (lf 122056125841434) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 286739) (lf 3187075) (lf 120957419438112) (lf 286739)) (node (lf 7046832169) (lf 963882476215304220) (lf 7046832169) (lf 7046832169)) (node (lf 132506252353737) (lf 1026938369496236090) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488510992432) (lf 124809469526084) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10403029131) (lf 125353386082334) (lf 118753161871416) (lf 10403029131)) (node (lf 33538661720085) (lf 117653515911198) (lf 33538661720085) (lf 33538661720085)) (node (lf 136904298930391) (lf 123153758814292) (lf 136904298930391) (lf 136904298930391)) (node (lf 2039929) (lf 122060555780108) (lf 2039929) (lf 2039929))) (node (node (lf 46731190542357) (lf 131948912001031) (lf 46731190542357) (lf 46731190542357)) (node (lf 1026932878448541828) (lf 7527082324569524437036) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892579) (lf 1022408384407977998) (lf 1892579) (lf 1892579)) (node (lf 3227927) (lf 990874391325884436) (lf 3227927) (lf 3227927))) (node (node (lf 33537050976269) (lf 136347898544133) (lf 33537050976269) (lf 33537050976269)) (node (lf 121510062301381) (lf 1080989262411497518) (lf 121510062301381) (lf 121510062301381)) (node (lf 8855486620552901755048) (lf 124807857881120) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3260743) (lf 882787994900365334) (lf 3260743) (lf 3260743)))) (node (node (node (lf 106501) (lf 9059926021) (lf 127550328635424) (lf 106501)) (node (lf 26941055131661) (lf 117653516222492) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569923) (lf 1117018059967332410) (lf 14698569923) (lf 14698569923)) (node (lf 974899) (lf 127558584336488) (lf 974899) (lf 974899))) (node (node (lf 112711552835723) (lf 94566926155820) (lf 127558113624124) (lf 112711552835723)) (node (lf 2023575) (lf 119852807700510) (lf 2023575) (lf 2023575)) (node (lf 122610379350227) (lf 1026938371241181270) (lf 122610379350227) (lf 122610379350227)) (node (lf 25502318700) (lf 7674521152677973508110) (lf 25502318700) (lf 25502318700))) (node (node (lf 10256524826167014998022) (lf 1026933973798649934) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1646665) (lf 8412634126500250615852) (lf 1646665) (lf 1646665)) (node (lf 9003074085041039229092) (lf 124804502323220) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326241) (lf 936830091722489876) (lf 3326241) (lf 3326241))) (node (node (lf 10625473221738958618640) (lf 810742494416699420) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 44535523106831) (lf 98964502691892) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941707) (lf 124809335046180) (lf 1941707) (lf 1941707)) (node (lf 3424599) (lf 120956345876502) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1630343) (lf 113254932381703) (lf 127558247841824) (lf 1630343)) (node (lf 26941189349415) (lf 1035947767908483100) (lf 26941189349415) (lf 26941189349415)) (node (lf 12618104419007622332438) (lf 963882478899740748) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1859795) (lf 5682272791614206427148) (lf 1859795) (lf 1859795))) (node (node (lf 1187857) (lf 131948911902727) (lf 1044956073788506192) (lf 1187857)) (node (lf 33539064504349) (lf 1117005965339246622) (lf 33539064504349) (lf 33539064504349)) (node (lf 123160135155916) (lf 8855464099248444571744) (lf 123160135155916) (lf 123160135155916)) (node (lf 3195139) (lf 891790796242812942) (lf 3195139) (lf 3195139))) (node (node (lf 5972893717) (lf 8456404999) (lf 5972893717) (lf 5972893717)) (node (lf 14564270277) (lf 98959939239982) (lf 14564270277) (lf 14564270277)) (node (lf 9076870068535266394278) (lf 124804636573718) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211569) (lf 120956211560468) (lf 3211569) (lf 3211569))) (node (node (lf 88253503491431971867082756) (lf 117653515911196) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8781650092566125297862) (lf 981883683269722164) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 893029) (lf 124809065988144) (lf 893029) (lf 893029)) (node (lf 3514795) (lf 882790193923620890) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1384581) (lf 136347495137287) (lf 999917875672842278) (lf 1384581)) (node (lf 3959857203) (lf 1117024657037197340) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061472918) (lf 9150666037728258162766) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712114357) (lf 122055186186252) (lf 16712114357) (lf 16712114357))) (node (node (lf 1812111379) (lf 98964973010996) (lf 1812111379) (lf 1812111379)) (node (lf 14161633475) (lf 119855223881758) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401054597152) (lf 124803965255692) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3293453) (lf 122055320633358) (lf 3293453) (lf 3293453))) (node (node (lf 50031738740763) (lf 1026943869403299936) (lf 50031738740763) (lf 50031738740763)) (node (lf 13893198019) (lf 1026932871938015278) (lf 13893198019) (lf 13893198019)) (node (lf 66527500738601) (lf 1022425977399590938) (lf 66527500738601) (lf 66527500738601)) (node (lf 3391803) (lf 990910675210141716) (lf 3391803) (lf 3391803))) (node (node (lf 10846892702916925472774) (lf 1080962874132037660) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 101553901283135817486237712) (lf 1008918473160097850) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7584211023) (lf 124807857881148) (lf 7584211023) (lf 7584211023)) (node (lf 3285391) (lf 120956614311962) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 14764343328) (lf 1138821)) (node (lf 15637749925) (lf 1035940071326973980) (lf 15637749925) (lf 15637749925)) (node (lf 8855446076609906966672) (lf 1008926169741606970) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16175194321) (lf 124809335324742) (lf 16175194321) (lf 16175194321))) (node (node (lf 11476787339) (lf 136347495153669) (lf 120960775290936) (lf 11476787339)) (node (lf 99517816152213) (lf 136347495284766) (lf 99517816152213) (lf 99517816152213)) (node (lf 1117015867454570696) (lf 125352782102612) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 13872496543863466164280) (lf 7231790287708884205582) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 83418980732527781374738436) (lf 8926511162) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 56630687948871) (lf 9150395803058917769260) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731139018789) (lf 1022425976594284558) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244315) (lf 693635710233821204) (lf 3244315) (lf 3244315))) (node (node (lf 18144022454287) (lf 94560953024540) (lf 18144022454287) (lf 18144022454287)) (node (lf 121510062301325) (lf 126452293746734) (lf 121510062301325) (lf 121510062301325)) (node (lf 909421) (lf 16846127136) (lf 909421) (lf 909421)) (node (lf 3457357) (lf 120956345647126) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1155205) (lf 8925855772) (lf 120959432949792) (lf 1155205)) (node (lf 33538124849165) (lf 126450682986524) (lf 33538124849165) (lf 33538124849165)) (node (lf 48933972254741) (lf 126452293746746) (lf 48933972254741) (lf 48933972254741)) (node (lf 13651122103079349665842) (lf 639588116927201292) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 7527046280383705464964) (lf 94566926499884) (lf 7969930296323065118788) (lf 7527046280383705464964)) (node (lf 66524279119897) (lf 131948912001054) (lf 66524279119897) (lf 66524279119897)) (node (lf 121510733373595) (lf 1080981566769725526) (lf 121510733373595) (lf 121510733373595)) (node (lf 208914994790460) (lf 693632411162066958) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 10268893331) (lf 123151745449989) (lf 10268893331) (lf 10268893331)) (node (lf 7047028807) (lf 94566456393772) (lf 7047028807) (lf 7047028807)) (node (lf 1892455) (lf 1130511268542185492) (lf 1892455) (lf 1892455)) (node (lf 3260709) (lf 1044916484389994516) (lf 3260709) (lf 3260709))) (node (node (lf 10625756950164750401552) (lf 94563637493788) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12322920480632667160590) (lf 9150512901047276126260) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1958091) (lf 91266109374502) (lf 1958091) (lf 1958091)) (node (lf 3342681) (lf 999906879482658838) (lf 3342681) (lf 3342681)))) (node (node (node (lf 335889) (lf 117656804573212) (lf 936838887815708708) (lf 335889)) (node (lf 11142328842871013457958) (lf 1026943867054456860) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 122610110881943) (lf 1026932873683042380) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007157) (lf 693631311650439180) (lf 2007157) (lf 2007157))) (node (node (lf 5435957263) (lf 98964972453940) (lf 5435957263) (lf 5435957263)) (node (lf 4094124061) (lf 123151745450014) (lf 4094124061) (lf 4094124061)) (node (lf 123710025195727) (lf 1080987064327864416) (lf 123710025195727) (lf 123710025195727)) (node (lf 3514795) (lf 1044913185855111182) (lf 3514795) (lf 3514795))) (node (node (lf 10268893333) (lf 1035945571099918422) (lf 10268893333) (lf 10268893333)) (node (lf 15638143177) (lf 112155286781998) (lf 15638143177) (lf 15638143177)) (node (lf 1908841) (lf 1022435872735952918) (lf 1908841) (lf 1908841)) (node (lf 3326257) (lf 972858889278521364) (lf 3326257) (lf 3326257))) (node (node (lf 125905692565667) (lf 131948911902748) (lf 125905692565667) (lf 125905692565667)) (node (lf 8781650092566125265038) (lf 9150611980239078457396) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 892973) (lf 15234203704) (lf 892973) (lf 892973)) (node (lf 3457381) (lf 120956614082586) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1646737) (lf 9060728860) (lf 108856349261872) (lf 1646737)) (node (lf 1482931) (lf 810742494416699422) (lf 1482931) (lf 1482931)) (node (lf 66526426882133) (lf 1035945568885194836) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523817079) (lf 120955674689548) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403094675) (lf 112159246352442) (lf 10403094675) (lf 10403094675)) (node (lf 46734412161093) (lf 125352782102558) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321433) (lf 76972458213388) (lf 15101321433) (lf 15101321433)) (node (lf 3244303) (lf 999907978457432078) (lf 3244303) (lf 3244303))) (node (node (lf 14631002258) (lf 1080989262411497479) (lf 14631002258) (lf 14631002258)) (node (lf 14698504331) (lf 125351037141038) (lf 14698504331) (lf 14698504331)) (node (lf 108807751456828358694338600) (lf 138003474497562) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3522875) (lf 693636808134836246) (lf 3522875) (lf 3522875))) (node (node (lf 15503532199) (lf 113254932627484) (lf 15503532199) (lf 15503532199)) (node (lf 123709085573325) (lf 1117004865827602490) (lf 123709085573325) (lf 123709085573325)) (node (lf 7449927727) (lf 124809065988156) (lf 7449927727) (lf 7449927727)) (node (lf 3457393) (lf 990900780007997466) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 90119) (lf 3424627) (lf 122060555894810) (lf 90119)) (node (lf 3288670247) (lf 125351036928028) (lf 3288670247) (lf 3288670247)) (node (lf 123709085573265) (lf 119852807913530) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175194319) (lf 15235530812) (lf 16175194319) (lf 16175194319))) (node (node (lf 1138699) (lf 9060171806) (lf 127550328635440) (lf 1138699)) (node (lf 1482805) (lf 1026915279751708702) (lf 1482805) (lf 1482805)) (node (lf 66526426865689) (lf 1080983764853276756) (lf 66526426865689) (lf 66526426865689)) (node (lf 7986798679) (lf 120955674787852) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161207443) (lf 119855827861562) (lf 14161207443) (lf 14161207443)) (node (lf 97926681079912863791333380) (lf 131949851967518) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101272273) (lf 1022435872064864268) (lf 15101272273) (lf 15101272273)) (node (lf 3195157) (lf 122060555796494) (lf 3195157) (lf 3195157))) (node (node (lf 33537319477275) (lf 126452293746693) (lf 33537319477275) (lf 33537319477275)) (node (lf 12248998395249496195084) (lf 1080983764853276718) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 132506789404841) (lf 124805710135328) (lf 132506789404841) (lf 132506789404841)) (node (lf 3195205) (lf 7305604289999667413014) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1204363) (lf 3359103) (lf 14898626592) (lf 1204363)) (node (lf 3959808043) (lf 963883575726948380) (lf 3959808043) (lf 3959808043)) (node (lf 6107603027) (lf 1026943867054456890) (lf 6107603027) (lf 6107603027)) (node (lf 1085498367919587536) (lf 124809469624400) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1155085) (lf 9060728862) (lf 120959432949820) (lf 1155085)) (node (lf 1098977826827436180) (lf 1080962874132037662) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1117015867454455960) (lf 131949851967572) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 136905775456473) (lf 675618011578810382) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 83572884127876) (lf 1080976068271767559) (lf 83572884127876) (lf 83572884127876)) (node (lf 118211393151171) (lf 1008900880973905964) (lf 118211393151171) (lf 118211393151171)) (node (lf 130307766132933) (lf 1044959917650018318) (lf 130307766132933) (lf 130307766132933)) (node (lf 3522845) (lf 999883789603913748) (lf 3522845) (lf 3522845))) (node (node (lf 18144022470681) (lf 117653515780124) (lf 18144022470681) (lf 18144022470681)) (node (lf 8117504253868195217548) (lf 927840484519788596) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909387) (lf 124805576065060) (lf 909387) (lf 909387)) (node (lf 3490127) (lf 999890386807996438) (lf 3490127) (lf 3490127)))) (node (node (node (lf 122887) (lf 98965106622492) (lf 972891874627551264) (lf 122887)) (node (lf 130303739076749) (lf 1026938369496236060) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544308434414017740820) (lf 1008918473160163404) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007219) (lf 6051198665889813790732) (lf 2007219) (lf 2007219))) (node (node (lf 43433863667727) (lf 113258757996590) (lf 990910678565584966) (lf 43433863667727)) (node (lf 33539064487963) (lf 1080976068271767582) (lf 33539064487963) (lf 33539064487963)) (node (lf 9224371956933029675162) (lf 1026940570264436826) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 210015244697710) (lf 7674539167076483022862) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 1253401) (lf 126452897726548) (lf 1253401) (lf 1253401)) (node (lf 7047094345) (lf 8855419034664868462636) (lf 7047094345) (lf 7047094345)) (node (lf 135805726957799) (lf 124809469132820) (lf 135805726957799) (lf 135805726957799)) (node (lf 3260711) (lf 990882087907393556) (lf 3260711) (lf 3260711))) (node (node (lf 11476967587) (lf 1035922479140667420) (lf 11476967587) (lf 11476967587)) (node (lf 122609573945487) (lf 1080962874132299828) (lf 122609573945487) (lf 122609573945487)) (node (lf 1663147) (lf 1044959919260631078) (lf 1663147) (lf 1663147)) (node (lf 3490139) (lf 990910675344359446) (lf 3490139) (lf 3490139)))) (node (node (node (lf 79791760605869320014184452) (lf 125353386082332) (lf 91263223595046) (lf 79791760605869320014184452)) (node (lf 62125695688749) (lf 1035953265466703900) (lf 62125695688749) (lf 62125695688749)) (node (lf 122609976631447) (lf 1117004866230616140) (lf 122609976631447) (lf 122609976631447)) (node (lf 958565) (lf 999883789067042828) (lf 958565) (lf 958565))) (node (node (lf 5436088337) (lf 98961684070407) (lf 5436088337) (lf 5436088337)) (node (lf 4765294659) (lf 1080981565829988382) (lf 4765294659) (lf 4765294659)) (node (lf 123160269373646) (lf 1080990362862747750) (lf 123160269373646) (lf 123160269373646)) (node (lf 3260681) (lf 78069352497166) (lf 3260681) (lf 3260681))) (node (node (lf 32437673631771) (lf 117656200593413) (lf 32437673631771) (lf 32437673631771)) (node (lf 5302214667) (lf 123151745237038) (lf 5302214667) (lf 5302214667)) (node (lf 66528037642343) (lf 124804904779802) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178809) (lf 1044916484390223892) (lf 3178809) (lf 3178809))) (node (node (lf 6641602578041397330052) (lf 927840484519739420) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 53331750412361) (lf 9150666023434607001652) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906676941) (lf 15235514424) (lf 15906676941) (lf 15906676941)) (node (lf 3457383) (lf 747682204565684250) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 155659) (lf 3408249) (lf 120957285204000) (lf 155659)) (node (lf 3825541157) (lf 8456192028) (lf 3825541157) (lf 3825541157)) (node (lf 132506252353741) (lf 131948912214074) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129722499121) (lf 1022431477776384068) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5033271307) (lf 117656804573214) (lf 122060286918704) (lf 5033271307)) (node (lf 33538930286629) (lf 3892690974) (lf 33538930286629) (lf 33538930286629)) (node (lf 103972048137830297584074776) (lf 1035951066443415636) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16577781975) (lf 990899679556829196) (lf 16577781975) (lf 16577781975))) (node (node (lf 1220629) (lf 125353386082362) (lf 1220629) (lf 1220629)) (node (lf 918844288368394372) (lf 1026915279751725100) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 811075) (lf 1022399588314824718) (lf 811075) (lf 811075)) (node (lf 3326229) (lf 675621311724306452) (lf 3326229) (lf 3326229))) (node (node (lf 18143888187405) (lf 131950321844336) (lf 18143888187405) (lf 18143888187405)) (node (lf 121510062301387) (lf 1117015860944044078) (lf 121510062301387) (lf 121510062301387)) (node (lf 136905372803241) (lf 6644269088) (lf 136905372803241) (lf 136905372803241)) (node (lf 3342661) (lf 82466593570838) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597587) (lf 3473791) (lf 118753161871392) (lf 1597587)) (node (lf 94569476931722) (lf 1080977167783411740) (lf 94569476931722) (lf 94569476931722)) (node (lf 14698602707) (lf 123153758814266) (lf 14698602707) (lf 14698602707)) (node (lf 958515) (lf 1044959922616074328) (lf 958515) (lf 958515))) (node (node (lf 81000833945388945089052676) (lf 94566925942828) (lf 122059749982268) (lf 81000833945388945089052676)) (node (lf 1466519) (lf 113254932627486) (lf 1466519) (lf 1466519)) (node (lf 190221619118106) (lf 981902374967394390) (lf 190221619118106) (lf 190221619118106)) (node (lf 16712016089) (lf 675618013457858574) (lf 16712016089) (lf 16712016089))) (node (node (lf 1237015) (lf 113258758045774) (lf 1237015) (lf 1237015)) (node (lf 8486466154191170060422) (lf 1116987273641410604) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108474179749) (lf 1022407285298987028) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211553) (lf 81367618813972) (lf 3211553) (lf 3211553))) (node (node (lf 53328528793617) (lf 136347495153692) (lf 53328528793617) (lf 53328528793617)) (node (lf 8707854109071898083468) (lf 1035926877187293236) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13355938164704931299370) (lf 1022425978070679588) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3375445) (lf 120956345843734) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1171591) (lf 9060171804) (lf 122060286918688) (lf 1171591)) (node (lf 129753983303820) (lf 117656200593436) (lf 129753983303820) (lf 129753983303820)) (node (lf 12618104419557713788998) (lf 1117004865827668044) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2023603) (lf 990873291277369356) (lf 2023603) (lf 2023603))) (node (node (lf 927820697673220230) (lf 125351036829703) (lf 999917878491414608) (lf 927820697673220230)) (node (lf 11584825526706189451290) (lf 963883575726948382) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 123709890977997) (lf 1080983765792981082) (lf 123709890977997) (lf 123709890977997)) (node (lf 1974497) (lf 78069083930638) (lf 1974497) (lf 1974497))) (node (node (lf 5972893719) (lf 136348368306260) (lf 5972893719) (lf 5972893719)) (node (lf 14564270279) (lf 9150620983040286703660) (lf 14564270279) (lf 14564270279)) (node (lf 128108608413863) (lf 1022408384944848918) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522861) (lf 81367618945044) (lf 3522861) (lf 3522861))) (node (node (lf 1351717) (lf 98959536537628) (lf 1351717) (lf 1351717)) (node (lf 122609439662223) (lf 8486466143189543338036) (lf 122609439662223) (lf 122609439662223)) (node (lf 925805) (lf 16844816432) (lf 925805) (lf 925805)) (node (lf 3408225) (lf 84665616826394) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1646727) (lf 131948911755271) (lf 120957419618342) (lf 1646727)) (node (lf 11216124826914795094032) (lf 1080990361923141660) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8191327264458147414166) (lf 963883578411368526) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7852564533) (lf 936825693675978764) (lf 7852564533) (lf 7852564533))) (node (node (lf 14026940557) (lf 1116991671687872517) (lf 14026940557) (lf 14026940557)) (node (lf 14161584323) (lf 1026940568519524382) (lf 14161584323) (lf 14161584323)) (node (lf 193520556769360) (lf 1022398488668962828) (lf 193520556769360) (lf 193520556769360)) (node (lf 3195149) (lf 122055320600590) (lf 3195149) (lf 3195149))) (node (node (lf 50031738724379) (lf 1080983766396960858) (lf 50031738724379) (lf 50031738724379)) (node (lf 13758980291) (lf 136347495383086) (lf 13758980291) (lf 13758980291)) (node (lf 62129454227529) (lf 84669039607834) (lf 62129454227529) (lf 62129454227529)) (node (lf 3309881) (lf 990900779605344276) (lf 3309881) (lf 3309881))) (node (node (lf 8412526040113757855876) (lf 1008905279020367900) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 62127843418129) (lf 112155823800378) (lf 62127843418129) (lf 62127843418129)) (node (lf 1957999) (lf 107758783856700) (lf 1957999) (lf 1957999)) (node (lf 3359083) (lf 84666422329370) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 548883) (lf 3219847) (lf 122056931065888) (lf 548883)) (node (lf 7046897705) (lf 981896874993221660) (lf 7046897705) (lf 7046897705)) (node (lf 8855446076609906966728) (lf 1035945568885194810) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 13577312605488510795824) (lf 1044959921273897028) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11476770955) (lf 126450682544133) (lf 127550328635448) (lf 11476770955)) (node (lf 93091568025198314593337380) (lf 119852807602206) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709622509721) (lf 1035953265466703956) (lf 123709622509721) (lf 123709622509721)) (node (lf 66528440295513) (lf 1044956069225103372) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 46732801155093) (lf 131950455947322) (lf 46732801155093) (lf 46732801155093)) (node (lf 1026932878649892996) (lf 810742496564248620) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1859779) (lf 124804099604494) (lf 1859779) (lf 1859779)) (node (lf 3277079) (lf 999881590580625428) (lf 3277079) (lf 3277079))) (node (node (lf 10478020867438799962132) (lf 136348368355448) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 130306155323589) (lf 1117018059967332398) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150634525732254580904) (lf 124808529051680) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3342663) (lf 891795194289324054) (lf 3342663) (lf 3342663)))) (node (node (node (lf 172037) (lf 9059942428) (lf 891820483057057824) (lf 172037)) (node (lf 33538393350181) (lf 119852807913500) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698569875) (lf 125352782102586) (lf 14698569875) (lf 14698569875)) (node (lf 811091) (lf 127558584352872) (lf 811091) (lf 811091))) (node (node (lf 112711552868493) (lf 1008900880973791239) (lf 127558247841852) (lf 112711552868493)) (node (lf 16577257623) (lf 123151745237022) (lf 16577257623) (lf 16577257623)) (node (lf 122610379350219) (lf 9150621006130030886998) (lf 122610379350219) (lf 122610379350219)) (node (lf 208914994790460) (lf 990874390923231246) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 84023517438318590189256710) (lf 113258154016775) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4899528773) (lf 8855355984270085161004) (lf 4899528773) (lf 4899528773)) (node (lf 8707908163813707907236) (lf 81370504724500) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3178789) (lf 972858889278324756) (lf 3178789) (lf 3178789))) (node (node (lf 87046200935750735069642768) (lf 94561892663324) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12322920481182758551622) (lf 918833285667848244) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1941675) (lf 124809469263908) (lf 1941675) (lf 1941675)) (node (lf 3178841) (lf 122055857504278) (lf 3178841) (lf 3178841)))) (node (node (node (lf 57349) (lf 113258757996572) (lf 90163711967268) (lf 57349)) (node (lf 26941189349391) (lf 1080983764853276700) (lf 26941189349391) (lf 26941189349391)) (node (lf 122610110882003) (lf 8486529206778466173004) (lf 122610110882003) (lf 122610110882003)) (node (lf 1859763) (lf 675616912067182604) (lf 1859763) (lf 1859763))) (node (node (lf 1140973581) (lf 131950455947310) (lf 122060556402776) (lf 1140973581)) (node (lf 4094124085) (lf 113258154016798) (lf 4094124085) (lf 4094124085)) (node (lf 14832845004) (lf 1026943868799320160) (lf 14832845004) (lf 14832845004)) (node (lf 3227907) (lf 936826793187606542) (lf 3227907) (lf 3227907))) (node (node (lf 3825475609) (lf 9060728916) (lf 3825475609) (lf 3825475609)) (node (lf 15638012101) (lf 918833285130780718) (lf 15638012101) (lf 15638012101)) (node (lf 8781695141208057757862) (lf 1022424877619511318) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3244337) (lf 122055723188244) (lf 3244337) (lf 3244337))) (node (node (lf 88255274378863047984037892) (lf 119852807602204) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8191291231262545068174) (lf 1008905281033994292) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7315693645) (lf 15235514416) (lf 7315693645) (lf 7315693645)) (node (lf 3375461) (lf 891797393312579610) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1646725) (lf 136348502523932) (lf 4026990640) (lf 1646725)) (node (lf 3959840803) (lf 131949851967516) (lf 3959840803) (lf 3959840803)) (node (lf 9076798001593970114710) (lf 1080977168723214414) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443547829) (lf 1044912086343483404) (lf 16443547829) (lf 16443547829))) (node (node (lf 5570207763) (lf 112155286781957) (lf 5570207763) (lf 5570207763)) (node (lf 8338874188302428700867) (lf 1080987063388209182) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025212121) (lf 1022407284762116108) (lf 123710025212121) (lf 123710025212121)) (node (lf 3326221) (lf 7305793436785970806798) (lf 3326221) (lf 3326221))) (node (node (lf 85232590831888008332066826) (lf 1035951068658057312) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14698537163) (lf 112158642372654) (lf 14698537163) (lf 14698537163)) (node (lf 66528037642313) (lf 1022431474957811738) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440955) (lf 122060555845652) (lf 3440955) (lf 3440955))) (node (node (lf 88859811084653856798556166) (lf 1116991671687872540) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 101553901350691461298454544) (lf 1026932871938015290) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7584210991) (lf 114355853721660) (lf 7584210991) (lf 7584210991)) (node (lf 3375473) (lf 122056125939738) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1204357) (lf 3441021) (lf 14898561056) (lf 1204357)) (node (lf 1400875) (lf 1080976068271767580) (lf 1400875) (lf 1400875)) (node (lf 8855446076609906933904) (lf 1026940568519524410) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16175177961) (lf 124809469542470) (lf 16175177961) (lf 16175177961))) (node (node (lf 13624270987) (lf 136348502523934) (lf 122060286918712) (lf 13624270987)) (node (lf 134702322458773) (lf 8456093726) (lf 134702322458773) (lf 134702322458773)) (node (lf 1008925627905540248) (lf 1080990361923141716) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 13872496543863466033208) (lf 7305577264003856629774) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 83418980840614172431630340) (lf 9060728890) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 98530627489893313900199942) (lf 810742499382820908) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076773038304280644) (lf 1022431474152505358) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277083) (lf 693635710502256660) (lf 3277083) (lf 3277083))) (node (node (lf 18144022421519) (lf 3087253532) (lf 18144022421519) (lf 18144022421519)) (node (lf 130306155323533) (lf 1117024657037197358) (lf 130306155323533) (lf 130306155323533)) (node (lf 893027) (lf 15235530784) (lf 893027) (lf 893027)) (node (lf 3490125) (lf 122055857274902) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1220741) (lf 9060073500) (lf 1044942872669356064) (lf 1220741)) (node (lf 90673421238059478307651620) (lf 131948912214044) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 64327403610133) (lf 1117024657037197370) (lf 64327403610133) (lf 64327403610133)) (node (lf 2023669) (lf 7674485122781442850828) (lf 2023669) (lf 2023669))) (node (node (lf 918828891447050372) (lf 98964972404782) (lf 990906280384790596) (lf 918828891447050372)) (node (lf 1405154423310975000) (lf 136347495383070) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 122610245066955) (lf 1117010363788755030) (lf 122610245066955) (lf 122610245066955)) (node (lf 210015244697710) (lf 693632411698937870) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 118207768879251) (lf 123151745449991) (lf 118207768879251) (lf 118207768879251)) (node (lf 5436416069) (lf 8412679162496524402732) (lf 5436416069) (lf 5436416069)) (node (lf 57731273252903) (lf 1022425976996937748) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309861) (lf 738671705970737172) (lf 3309861) (lf 3309861))) (node (node (lf 2617548835) (lf 963864884028997660) (lf 2617548835) (lf 2617548835)) (node (lf 114912858300559) (lf 963869282075836468) (lf 114912858300559) (lf 114912858300559)) (node (lf 1958059) (lf 124805710315558) (lf 1958059) (lf 1958059)) (node (lf 3359067) (lf 990900779739562006) (lf 3359067) (lf 3359067)))) (node (node (node (lf 598033) (lf 123151744991237) (lf 1044925280483213348) (lf 598033)) (node (lf 11142328842871013457934) (lf 1035951066443415580) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 135804250415303) (lf 9150621000632472748108) (lf 135804250415303) (lf 135804250415303)) (node (lf 991349) (lf 693631312187310092) (lf 991349) (lf 991349))) (node (node (lf 2214731789) (lf 918833288956182580) (lf 2214731789) (lf 2214731789)) (node (lf 4094074925) (lf 131948912214046) (lf 4094074925) (lf 4094074925)) (node (lf 123710025162959) (lf 1117015861346893920) (lf 123710025162959) (lf 123710025162959)) (node (lf 3383707) (lf 7305649321597894688782) (lf 3383707) (lf 3383707))) (node (node (lf 14563877015) (lf 1080981565829988359) (lf 14563877015) (lf 14563877015)) (node (lf 8560262142083443769540) (lf 113254932627502) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129454243941) (lf 124809334931478) (lf 62129454243941) (lf 62129454243941)) (node (lf 3162419) (lf 936830091722719252) (lf 3162419) (lf 3162419))) (node (node (lf 125906229436579) (lf 136347495284764) (lf 125906229436579) (lf 125906229436579)) (node (lf 8781650092016033906830) (lf 1026919679543509044) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7315497005) (lf 124807723647032) (lf 7315497005) (lf 7315497005)) (node (lf 3506533) (lf 122056125710362) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1384601) (lf 9060073502) (lf 114354578489392) (lf 1384601)) (node (lf 12148170915) (lf 94561892663326) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769431) (lf 1080981565829988436) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147495) (lf 76969840934924) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013707411) (lf 113258757996602) (lf 12013707411) (lf 12013707411)) (node (lf 55530505183301) (lf 1080990361923141662) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101321425) (lf 124803965485068) (lf 15101321425) (lf 15101321425)) (node (lf 3260687) (lf 990906276760911886) (lf 3260687) (lf 3260687))) (node (node (lf 14631002250) (lf 125352782102533) (lf 14631002250) (lf 14631002250)) (node (lf 1679437) (lf 8456405038) (lf 1679437) (lf 1679437)) (node (lf 108807751488355205487591464) (lf 124809469181978) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3244349) (lf 693636809208578070) (lf 3244349) (lf 3244349))) (node (node (lf 15503515811) (lf 5637619740) (lf 15503515811) (lf 15503515811)) (node (lf 132505178595533) (lf 112158642372666) (lf 132505178595533) (lf 132505178595533)) (node (lf 8523735119) (lf 14764761148) (lf 8523735119) (lf 8523735119)) (node (lf 3482023) (lf 990906277566218266) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p31856 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12428fbd1eb0dc547d639881bca3e7055c8af51f181e604da8abc76b0ead1bbe8ab86ee900f204c403863ca3df1cb437cc8150df147b64058730a3d7205c37751e980a2014c15c48ab85b60b5c45551e585f211028f1c7af0885477624886e780ce1b9c3dd512d8dca202c3d5473b90161cea4c2c981130a02120bfc0ed010905f60bf802702f92f4611182db05992f268728669177b168435a4bbb885e0bcc1954b1d841a0752479d1d50996172421b8435045a08ac01948ef835613ca413c77d0f061f223dfd12d0f7d1ed640987b48fd31f543d347e78f061df23cec7ff0fcd02a65f58bb30b9616cc2d891dd10421ffc3ee879d01522c742f485e50bd62f745f38bbb0a16199c2f991e317a227dc5e482dd0606479428f85ad0aba157c1c28be307ca1a3c5de857f8652154a241c8270ee607468f386c081532fac5d9822305b6477440f88130f6220843ff879d0fba172c47988ef179219a48f285a70b4a17cc2fc85ff17ce178c2f08bbb17ba0c0c1c2851f0a460e2c071834704220744054857f0fd21fac40587cb0f561ba436c83f700ce120c22084290856006a8f2c81910521dcc5d991e523cf18d416451e5904e1afc5f551e3903220a4413918f17d547868988818a3bf10b425651dd8b961ad435d866705b62f742f48b1ca3b705d425751d9903a1f3a3d0c8290f41475e33386b4a3ab170432a84caa3271f4c8c951d381560c0c1c551d187fe0f628e7c36d0749473639991cb8dce019a8e4c7310ed7202c3b551c7a2f21b123b7c7cb0edd47162a78596a2d717cc8b547f38dbe1afa2d7c7f30b5d470e2f291c186ee46b236dc6db103546fe1f286168dbf209c41586df0db620643e09175a2ea46f62d086baa3070d8c2ed9182a3771b7c40c86b6a2d71f4c8c987bf0d7e1b7c314916aa37320a43df5193895e12b42d39192a36f1f3c27951b58bfe1b123e9c82710561b7c36d88190f8246d236ec6dd0fa54576033915d058946d625784ad0b4246ce31686b4a36319a435a51af8d861b14314859d0d69128623d8450893b127404084a088eb176c8d5446f88ea193423751ad8c0e17221bac37906ea00ca8d5c6b522f246a634185f90d8115162868544a34f145430483290d1e156a8d2c6691791468e10d82190a69468628a851904011fbe36f87ef0b5d467e2d7881910521fba3e3c6dd0f8d467620e86b52233206436f87bf104e446220ec3650bfe18a431686bf083a12aa8cdc81d0f8146661be837b0065107620e87c0a32f00bc0bd51958fca20b28c9c6330d7d464628b85190065463e34286bea31b20848c5c7ff0f39462630a9187903620743fc5185a1c21fda8c1c82b0db61f0441386df10321ad431684aaa30317cc360517f8b9e1aea8bec8190dbe209c35f517b8d7245e68b28826a2ef1adc31782c88fcb204c3f25175895618b435c42578b4616b430b8257077545ce212844ea2e3173c35a516f8d7e45b641386df22d7206435a516986ca12aa895d12b0f8112ce1b284b2a2cf1efc8b2c82910311d463ff8750a2c7089c13186c70ea21ffc41751618d1a1ac28afc2c300ce45763b686e78fea1b9a8adc2eb06590aae0208219038a07aa150c2a10c8e0aaa8acc70722af205c3975155885e131a8a9c0df0369454608080ff0cb542563498144824b00fc13e828502490a3601f867502590a26144828b051a4252144cf6105123d722a8c5150aa217228a7c677054945360e281e8a2970a9415086750cee08742cb42f180aa0bc41b6832aa1b7014c1158200a08b0864125503f8bce178c2ca5037a06e411419b903ea06f0cf41a1903687970f2c86d8331065e0f0417583a4a1b70d2c1a683a487970f2c86d5149807a091c1cf80bca28f03f4092514584260afa8a1c3710b91450623484650cb544fe1a683c1083d44f63128420a27701541a88084a27302e405d85eb049502e601e80b88e73205c39c4791902a1e4235ec7730ef61b7c36e88190f8e12b4257862d0b421af289bc63b09611dde3bb86bd10321b7c3b98803059216ac31e47778b3e168c31e82c9100e204c3bb513581f604aa886c6b309ba4432899c079093d43d6212847b089d2bfe87a8afea1d310bc35990e9099a0dec196513190521dca897c6bf220a13ba896c8290f9944ae35f841d8db620aa20bc41700fa1072894c3e306c20e2286ed0dd0999449e1f184f2a1f7177c87d51258c02089c36290ff059943de285866f0bb243da891c4270232110a890c47b09dd447e2898532a23b1a4c32d511b8d660dc426551198bfe0d9488bc6bf0c6612aa88ac685222717fc35f511182ea0b42882d0e10f9943d66738c3921ea4412887c6b3085e1384886c3770989442e359842f09c20ddc26651098cd6177416f86b6a20f05d487e5105a20229ba881c6c30d8a18a42ce86b6a203059c87ed0fd0dbe206435c86290c5e1b0c16590ff90561dd640e8774a1fb1dcc41382cb0c6a1b0a87dc0ab048543e613a82c8a1ef074c29150f585ba29ba879c7bf0f821b7c36d8819105643c635a90ef8b3a1afa876c175044e12b431d82d08f531be440a87a8a1d706ac27850e986ee10bc26647f18b5e20ac40e87f0a1cf197c2ed86b6a1cb109c25550e385d60d2c3398312a1c320a441350df8dba20c286ec435086e00ca86dc2f10665164e1b0831d076d16462c880830b25) (ReplayFast.packedGroup 6 0x23ca946c7cf0f9a4a2e36d90e121e14a2687084ab250f169c35f52858aba0c642a952838f8e12b2940c55d08f21a6a93fc7b3104549f616b82caa4f70bac1955279a4860f8c911d22310450b2e35b91e1059549de0b3923ca4eb156c2a9821b0b3549ce41186b4a12b040c84a527185c21ada937c669248549b6182878100cd49ae23e844ea4d320441ec526781360332932c6db101d498e33085610d39498632f84811792203c34f525f8eb61b8a92ec09b01a5496e2d8911ea4b31b8c3ad826ea1bb175c86e525783ca0a8a92ad1670d6d494e2ee86b68f4f085c10487a68f7f06ac0b487be9793466c36d8bc8a4a31b5437d524f8cea0a92926c13924971c4436c52498136033a923c10302f149161fe836d07a91efe25687bf09e1490e2ed86b4a483459c35c459387c6164a91ec227247948262ed9209247f459c35a523d85ba48ee35b9239a3c20b3291bc0ed01a148d622d84a4a4471b742775209885a47de1b184aaa3e3133c26251638426457a89cc66309021a6a880c0e921d31b8c3ad8270a1cb136c21784c4a1bb0c0c28f4e6188fe1a6a58ec22705a123ce3da844e87af16f41eb483385d60cba414c6d30db1207623e869a902f0d8c8724815806a47da409c6b311e5095e30182569023013c91a480b8a26488a404c6b321b9200e01e91388fff18048b143cb80aa0f2a3fec05521d11fd616e91008b2717ec2c947a78a1a1e9a3f6c1911cc11fae02491f08fc7143490447db8bca094a3ecc0391639147e285851e823700dc08d45418a1a15020ebc03903ad076601c81d883ab00e40ea430780760c1a182c03b06090c2601d8308815b00d405640af806a02ba058c035016104e60248138826f012409b413b809204ea09ac0490269047e01b811e8193011c06440cb808e032a0fbc04b03ed07e602581f883eb012c0fa4121806e0482185c03b061507ee02581fa823b00dc08e4321809a0c8218fc04d063d0c9602683248647013419145438a1a150a3cdc81d0f351f5640e87d88dd720a4375479590521f8a394c8290e511e2e3fa878a8e8f1fd43a3473d8fea1cf2379c7f50de51d663fa87588dff1fd437f47898fea1e5236bc80b0dad1e0e40587888e8b202c3a2471590161c52384c80b0e111d3e3c1874e8e4f1e0c39347b38faa1eca3cfc7d50f3d1cae3ea872a8e4b1f5439245af8ffe16ba3e5c7ff0ff91ef640988108ec7204c3b147b190261ec23c7c8130fb51e063c0878e8f5b1e043f647998f021ef23cbc7810f591e1e3c087968dd31f2c37447618f961faa3adc7cb0eb51d263e587488e7f1f2c39f46d5902e1b523afc8170f0d09ee40a827a8da720543694741902a1d0231ec8090c791bae401863c86d71e641b5427b8ebe09ea374c76104f5019e37580668dc71ba403346e18dc6019a36cc6e100cd006e36c801a8daf1b5c00d46d58daa006a3bec77d0f0620cc36047c182ea0b2c31d82cd0b5a18d42d486c1105620743e084b08a43142c29045238a16148a915c04f2455483628a920ca43b0ffc90e4bbb80aa2eea84ac0512129468e28991a2a2b701548ad51558d6645528a6c2192299451e01f9146a29303bc8a4420180a60802197c055065d0cce02a8332865b0154196432b80aa0caa198c055066107a602081e889931acc26444c78d66131a266c6b30999131635984c489971acc26540bf807a02fa05dc03d0175073628c81cc85ef145c17b412b807e04aa093c03f024d034e02780d28ab714542ad5135807e44d20a2c0510289034602780d0819b013c06640cf809e033a05ec03d0179030601e80c0825300fc094412d807e04b229ac5130a6914e628985388ab314542ac45578a2a155a2aac5150aa9154e28a855283cf01040f341ef808207ba0f5c04103d507b602081ec8623010c188430f80860c3a18ac04306290c4e0218312862f010c18b45378a2614da29dc5130a7548b6027922c8a67178429951d58d6647528d0c0532341438e02190e28da71b4c00d5235819a027404f85c8a467019c08d87070dc548c625c817ca45f0cbc28b82f30cb510c621884330065437e2e190dea3fb055401d91fca1bf170405291908f4f17e42a146c78bfe0eec36390df0f4d48b607683bf2457027c06752298bb2074c11f457f8d16181c28a85850afd489e02a846ea44b17f434186c6a44714642e181eb049948861b083e307753f560a08fd4a43f060c0c78e64a43b181c1b683da9fab126c2374f959eee063c74a4ed39da63e540d08fd4a4373f747ce81a11db14866010802302f51f763be87830fb9476611392149037476440d5217807a010412988ab11ba0b7c45752158c024592909c6670baa1ada7f2c5151fc91d363ff874ca4230d9487250f98312359a808c22721f13f962c2868924193d267f28f49030640428b2c6b70907459424147a58ffe1e928ddce611cda06247e94e618306063c7304773a3761dca8fec43d23f91f7641991a88ecb1f743ff8764a41f08146e351f780ce47dc058520d8c0a1552299c5130ce61624299520b8ffe1f72904c5f90a811b9640586e500cd1cd63d681b70f021cd2903c3f7225b44b4033520585560ae2901c7db1026207a900c7b70e2320543884805903a201431e51ff836e47b68f68714a3fb124408e87b98f721c1e40b8706a3f70b5c59351f9963e0b5c59844918682)) (q (ReplayFast.packedGroup 6 0x128a8e2c21b238950a61758312a84f0ddc1ed54258e6206eaa11c1c503cd4d5e2169356a84307ac155821d0aa9507e2f58250a83b05848a353e38cc24f8a981c6892606196a882c4810cfa4414278541b86e2133c264479f86061e7aa0cd223236150563429414a82f4c044e95415885a4a3aa09c6cf13b9504635a940fa4ca1a6aa06c5410d360c6423c846c8f2b1e5440c540b90421f2c3095409885e11b2a03d17d0d6d5016194868f08d947d637291f4a80715b434d516d8b9e45b2a00c6cd13bd4ffe41687bd0d35455626d9154a7c34f8429053fd89b61c929fdc6f101591f7e36085a905911e7e28f83850f3e1f7a9fcc21d03dd4fde2c186b0a7eb17cc2e883ed0c254fce11182c8a7e319a44e953ef8d22196a9ecc5f30cfa15b49ec86c0a39f0ff48e753ed905e482c29081cf05454fae2e786bb0d6a0b743348b60a7d3193c15153e789b611b23eac7d50ff14f962b6852127c21a729f1c56d0a3d4f863ea880ea7bf094c12781db045a00ca9eec64d0d614f6e33582d70d6d441688286bea5a717a496953d9a30a184a9ebc105020e1ab29ced39d061d1ab635686a70cb546560168027027e46529eac0d9033a06d29e9c29303a94f46197832b05e24cca9e7c107020a196a9e6c09301d6033200bc017001e0ed4065831f075f1e1c38143a7887a03cc08f43a3875e16d41d3439387460e4c2e4473581ce1cd41f953cb82360afc9e4c76f0e194f1e07387ab07e60ec49b553c5806a038c36c53c38a96117c19753c186b61084310861b0b914efe0c7811ca77b03d40c1811ca7771e1c38d43dd887a0b9c18243d787ae0f723adc04d00923f02136c6e30eb609b29dcc07f09494ede03c84a4a76b0e7421053b381de107a9d8c135002a07d29d7c5b10b7a0eaa9d6c08300f6107a8c4c5cf23114eae19e86e484530d1c308825d04c2089411480dd10514ea62da85c704954e9e1c8839f0b914e961078039009205348e553a382aa03cc2268138a743141c210539f8786033a9cec49f07fa0caa9cdc1090cb54e66079811ca72f09f432d53958cb607260e481eaa727140424f429f843a00b48a8829f272314b40f5538f8d4e117c25146f58a5e166a031c06300be01940ea873f0e1a1bd49c6c11b001e02b298fc06300be004400a931ea717141c25353898896127a9c3c0fd024d4c7e056931f02394e162978312a7070e541875381865a160420f537f812a02ea39bc7410e6d4df639f870ca6f71c143a081f8a6f31c4409c537785d620cc2c18312a6eb022406580af23d61bea9b9c28500654dc6312841ea6df4d3c37e471d81f205dc09b87150e394db62958312a6d7024c07580ce83a3438489881d0a6d3195c32582b8a6cf1b049b2d0ff05914d8e04b936181de02ea8c4d1890d694d7e1ba9332a6bb067c0a5935301f21bf438a8136a6b7472c03387170f0e04e400b831ea40f0d1427680e7240d34f601b803b1a794d662978316a6af1a0423f844ea6ab03e409a501b81b6036480d53538122032a9a8c0e701ba3b329a7c71502693a7601b803b1d394d36348855aa6970d14714508d837e07e2844d08d09da42229a3d34726932fac3388ca8a68f198c3328bcaa32b10c423847e38d0646a48ca87e290670d2c41953458f7a20b29a1c1bf03a94d066a482951b714cfe362910509e54cf60b0812ca67745e435d53398cd24ba299bc42508854cd630481ff0ab54cce30485c882f702540bd5331813605ea997c0eb01814cb630086c08533046414c532b8cbe1ae2994c65d0d714c9e17193258cd2494a991c47b09e14c862eb92eca63f1bcc385531ba3964c6a98ec67d0d854c6e3dd848ca633176c35d531782060512255c6330b4e12aa8d7c831104646ba98ac67d25d14c2e3e487c70fce20c4985531380f2049a988c6090d1e0ca42a9530f823229da986c1d30cde1482985c6c50d8616a431a82d0a50f109c33e9286a29f09f48a7530985ae4042983c6010d894c1613e924ea6071aa42a953018cd21ae297fc22722214bf62d182cea5f70b7416b89f4a5f3089c3e487e722214bde2d186b6a5eb09f415152f382ea0b3a5accb6d05ae2d6259bc5db166d4bc60b492ef884e12b2976c3030a454bae1ba85c8a4af19dc92b52e98d6a4b9e8bc86c2a5cb0b7453b52e38d1e196a970c3fd25bf0db494ac60925294b762f392db8cee447a96cc09300654b5e2ee86b4973718045cd52718cd649c23e0c2dd0d7a1f02228c47d08a14b5623e8440a5a7079429a4b378bba2cda968c7d30d854b3e2ae8554a59b0b84965c66b0d71097e063860304bd1dfe3bf870902354b2632f866919494b1e3758818a39b47340da52c58dca1bf2961c08300fe129a250c42509414b0632f9242a57f171c12752bd85c20b745d852bb8bce07a295cc2bf22ae09c295bc07908414ad67e4819f1e0949ae212926aa5671c1c37052b183ca4abe2f4853aa55b19a49219167102d4aae2128440a553441427852a78cd211ec35c92a5903613c2145c7b10f7a201c221828b0d3d4a8e1a38217254344b41fa529f8cfa197c947529d8db61ad28ebc5d523ad4a6e04e80d2a533025c05c529783b6092a8f8c427250d1c961b891f08333208c3928198a52b0ca41ea5293a51a13c2948c2ef061d4a3e87984ab0b42169c8b752878cd22f2487984ab10564a1a479c81f0632) (ReplayFast.packedGroup 6 0xa948a5863f0c8a19d42a7810d20fa1c3c840955308ee420c2819566a7df00b4100828527dd55b612283930175558629785968e1f0b9c03280610e1e0e9c21e851b0e161e2c184470f889a019403083a7087a1c14385870f0f221e2c3cc848b091a1a54ab0556b804e02e2ab4c4ed20fe42141a683c10655539ea738ee6aacf12e42695565837a06ec0c7952d1cf5558e8f681baaac3019410182e7063e0c84182853d07c6165c1ad907eaabf0e8473d955d831254e2aadc357062555669c2907aaaaf0d441975555879e033aaa9c49d0a06420aaa8c1e7285a07aaaa7c3a1017555360c19018aa9741dc10482b120d1456608d9159036955260678ee6aa8f18fc152554586fe0e0c05d8e7aaa87067c0ce8fa902063fa2aa0c43d061e41eaa9fc2eb06960c3aa9ec399083154ee1aa849eaa73022c057553786720c7a8ffc14b033647fc09b55358ede1c62a99c08901ae032aa98d3cf028954be15782b50cb554b60cf93cd1dcd2f7680c81bb0e5a1c445ee552b812603ac05d48a3914e228c0425529812a200aa93c0fd29d94eae02693aaaa4b007c0118084803b00740108084aa474544093538da3d64e32090d3c90241548603c807d094d547e024819b23994e2602481490db21c449c48138aa3b0d641e0845b06550a36094828d22a1546e1d0830eaa331a2c344832eaa2f0134173926ca27b0d6c282913caa2b18242aa445f85d60c3c22f883306561a241fe849ca77b05449de4097812e02642e4551386b2057c22e849ea70b0d5c9c25511876a032aa87c07b010602f4015830eaa1b06849a954c5806e5312a85c03702aa0d14a625509940e0b5c4f8550782be4c5a1e4c0eb01710efe1df83c90b914e861ac93a0aa0b0cdc173831f060a1d7c3c9550385de0c521e6c3cd07a21722a80c33500fa1e141ee837f017553fe2268136a9fb03d4149811aa9f701fc040854f0b311bd61ab86f4a9f3012ca7bc6e329eb1dbc15f54f3810204a2a78c14b01f2066c8ff813488cf119c0838144a9df083c15f54ed82c2049aa75c3cf065544ce03e9132a9d308140df81d8a9cf0f3c92440058f12472c002831ea84b0394a1254e58bc60eb2a71c34b079e49eaa70c03b0682472aa6fc3532705390e04880c88fdb1fb472181871c9552fea5f8193030e33caa6ec5c30a261464a6780bb00f607ac12554db889a3592a6ccd0509da341aa6bc09b2321535606c935ca9a735e42768d76a9a3382c0c38d82a99f170c12754cd89da379269ccd391b4e377414a8d34a99718446cb54c99a5a05546cc4c978ace325aa55c29102a6046a62fc14917bb03cc09a4bdb8abe317a5ecc5130a2a2f645ee856717b5483ea558e17067e38a26d1cda3241e36e2a63c15902a2350aa62d1cb0e160472a61c287052244d46a44cd999b206d2a60c5130a3252c6a5881eaa97f35c40c28cfea96f170c32b85130a32190c127824b287a52daa5ec027024d52d68e58699296952ee6ee81871ad937d606f808b015935d66fa81871ae952e60b084a6a96f0a940f54dbf82ba03ec0934be797ce2f8a69ccdbf1a720a3c6974dbf85220a4c6d54d319b7e0a4469854b58eda0b02a59d0e9009a3652a58c07f03c204b2a57cdf909da37f2a56c39d0175368e108820b1b4552ae1a383431c1d52a6a548191030e34aaa54cd39030635c2a53c6e50dc21bc49c6c7072719287650e8561143552961d0831498f731ec64054a3806e00ec69d54a1a92a33fc0c78d38a92b0644a4a549f804201a405d549da8aa360aa4dd47d024d526671484ed1c5d345602580471a29525e04980cea92b064c677426d8c2209b26ddcdbb1bb2081c6e34dbb842a082c6dd545f869e517aa49cd9f2923389c2768e2ca91f350c2768d409aff060c6bf548d9b26060c6b9548b84b2349aa44ce250c22375a9ecc5cd27b15156289851528a9521e64d855f194152166278c4b0ac23122a41c1372402122aa38c0fd02555156a2a94712903159c2b68a6697cf157c5f34cd98e5a1c4409a4cd59bce1a647154cd399aa334c2b68cd899ab15842b38cd4a8ff378c6ef838319f551f601380baa8f714746c95479829604daa3bc78b0e2d356607290e898fb01340248d58947b28f42b08a3a98f7144c28a8c7d0ac231eaa3ac64b0caa145428b847308e20f04196547386ba165aa38c5130a2a51be537856114d151b66cd946b9c4a13b471554478c96195ca2354698a26146410e81eaa8cf364c21e8d98a8cb0f1c9b554638a26145c189480b80e201ec077880aa8c31d84371545f8a2a145c22d832e84db0964136545d9086211c042483d907a20fc042545b872a0d4c18854598c96195c8f4543d807e50f2a2bcdb91a920a4c6f654558a261454a29ca6b14ea157c538545186a60c4aa27c5130a2a27d44f9855f13e15106a2089e8a89b0d4c077839908411f763ee9010a89734240c78d44a87750ec358544984364da29dac0ef276950963729424a4bf497c135544782860ae2a22c0ef0831510e32586570a2a146403f8201057151066c68d85052634b2a1fce1f1c5a11346b0543d81fa02548c8543b8a261454a1cc08100fe1652a1bc365095d50d62f994338cfa1b02969c67725a547161a891c48dcf1b9c24554318dc61dbc8a2542f86760b9c21e8321091a1e243dd54238556508ca16c5e9223d50ae0af8461069e))) (q (q (ReplayFast.packedGroup 6 0x1740789388822b0dfc18740c5a77e3d42030cf51277e094c062811500c241647a8803700ba008c00f93d107ba42041ae90192296021425180d501d603bc2258ee720fe550ca3e87eb1f52040c2308fe920fa024419c92c52a2151f6388872d036e13ac253514b82be3ea483b829301e2046c3828711229640621eed3d104a604547a8805d01e200bcaa4811d0e0a1c2c3a0878b28fa0dfc2a6907b06820f74185830520fa146c00c8351238a165c834853d03f151f67a88115018a094c01795492a1651f2aa5c6210b35542e02e80f101aa03bca85907ea7a30454030905927a23d42aa4c43d20f6420c1ab951aa7a31a5402e80f127a154b614982c4a9df116c84242539ea2094c9dfc15320ed126e06f901884a73d440309059022a39ec129849a85ff0dfc19a851b05fe0c4483d449b81e20474386876f20ee0a4ca774253818a045403090591ea200dc02e80f1005e094c8408155087a41ec8418357061e0e5483f80e3068a472c38593be818b01240628fa884a7045403090591ea2094c8414463a79e118c251425386ba37346e782531f52057c24d53d1a0ee0a4c08d870d0ede0b02129c149006e03c480c80df04a64efe08d9363852641da129c04906ba017401787050e161c448e593d120fa0cdc19c907b270641fa08ac0611ea20454129454d8742420a08ac115006e01740788027005e37346e790190306063c7f48e7b2106040c085810917ba3ea4024854d2a5a4d8484086ad2a3641ec9b1907f067e472c399871728f2112c24e84eb2ac94d8e077839d26c6200a9b0c43d2a820e8483d425380c241647a88027277e4e8c7d490190306063c7f48e7b2106042c084952d04a642045ee9549068a0d0483f907b072a4d82aa4c1490092547601b950180ba03c49ebd1cb0e2e04d25eec0d501ce4dfc1ce907e84a74064a968149006e0174013802f1b9a373c356951b20f62f7483e93d7017601e412953d7866e0dfc1ce951701ce41fa5eec14901e24f4438990770e0e0a4c08f42538292549425380d509d62f72124c2490b6e094a9dfc54d1f524e8e081954d1fd115361ae908106ae41ec1a8907d05ce0d6c83f833500fa009c226854d0f2254dc1d883b52a9101860309018818b00bc026804b20fa41a40a183510a9e0cba030c02f2ab201847d48023003e4efc062907f06b604f404240c5a77e03140308fa902063fa47a893d72102057c1ae93a2a7af039c0c1815100ba03c4013843d298a0134023907d1dce555484253bf9ea201847d481031fd2060c0a880c500ba03c4017807d00f203549d19081087a5314026804720fa3b9c842846b29d54e8e0308fa91b9a373c24dd3d70946117484240c580c23ea40178335093641f49d1907b06820cfc840907f02be1184a92832b080e127a030c02f00c241f49d1907b018a0d0419f908120fe0bf6a8e908483f702240c7805f23d61c1c05782fd277d0316030907d1ea20524024803700ba03140fd80d50db21c449e841fb8292012401b805d003e00b4017913b20ee4f4438c87170ede472c0fd81eb050e0afa9e8d01906a203c4017908508b64e06a758ee72a8604d20fdd01906a2039c06c907f1dce0f0c195849727010316030907d274641ec7a8802d210203140fd81e72a0214a428d843d06a20524024803700ba03c4013802f1b9a373caa5830b0f0a1d7c38886e12ade091405d93d12ae3112c09c556f9cf6038c06b907f2aa74e7c773554b804e0dfc05d8e7b0706420c89e907eaa0310f40a48049006e017407880d50db25314388901929cf063c73d914baa5a04d20fdc0c50a5a0a0415240c580c241f49d1907b06a23d440a48049025e00dc02e80f1005a07ac1438281074e1c1438587110e82472c06a914b054a14f42a7864520d2043409a81fb018a539c842547781c641fa030c06109370cdc9d1907a80c33d440a48049006e0174030908106ba4e8c83d907709364214a3b908309ee127434a915ea8ef406406f80e701b239ec83f8ee709f60f1ca22942f873a420a24dc2e706ba012402e80f10046007c2258139285e1c4c38b853d0ebe1e248e5831f01aa0ec40428497093640642cb80df01ce146c73d907f060e0dfca22542f82724fbe9dd8320a74700bc9c2470f8d22165a030c02d005e55649d187130e0e052403083a70a360a1c0f5454d8292012402e802706b60d5c83f907b278a540473d405d805a080c032954b1f5241dc107821720b2421c02e835106ba0d5c83e908120f615347a8870f050e07ac28d80608a9b41dc10b9087041e416410490691b9a373c159829e80bb41dc10b9087041e41641049069040637346e7805d02020a7c31f93ee80bb41dc1049069040600b402e820080c310f417393a328ee0c2202ec02f20ee083c82c8217210e4e1483d8f51041241a4aa58fa900c214f42a7907d00ba4204387844d057650ba02ec02f20ee083c82c8217210e4e1483d820920d2153c83e82e7005a080caa981eb0b06153429e93911ea2552c7d4805d1b9a373cab7849d09d64064ab9865b021655c2ab9d54b1f52017408495719fd2060ca78556fa0ee085c843820f20b200b410193912a963ea4032806101e2009c011801f1b9a373c22584310642196c3c381090e363fa409b819b2031554e0179077041e416410b9087270a41ec7a8820920d2552c7d482870502) (ReplayFast.packedGroup 6 0x41eca7f94e10e2d126e185907f01da126c030830b20fe007c84093c320f603ec7d49019029603f47f4819b00920174078802f01be06149eb81b729c21c5c09b94ff089655a483e401f8046007c0b0835901094f5e9e1907b0076018407d8fa92032052c024805d0e621ccc37294e1066a42040b09524a7870c2c83f91fd805e1536a6f90828617406403080fb1f5203f47f4810101fe01740788027005e094c1858e7b23fa00ec83d854d01d64e0a2a6c0612032039c07d8fa9029603f47f4819b01e23b9c2a6907d26de0e9a2a6d1fd007641ec017834b061e47f401d907b01e2017403080fd1fd203ec7d49019005e03fc08082530616153473d51fd805e018407f810104a6406407380fb1f52052c07e8fe903360124a8043a781225442129c335068e0ce4843825320f90c2e01a80e70296066c02493d684a737346e7833f068a41ec840936d2786196a09fd353026e0ec4225832a822b0dfca9c4061874e094c0818fe900c2421c08a9081018a3d440789019030604fc83f84ed061641ec8fe94e78d3241da185c1031fd2060c1a4805d01e20c2ca62804d008e41f4773908508d6538a185c4ed02063fa40c18349006e0174185834b20fa216602691f48617420c27681031fd2060c1a4803700ba00bcaa0936106fe39ec04580af0de21bdc9d5879720fa0fcc1d8832b08d6421209fcf5104a6040c7f4901903060e9c0309087022a42041a480c5006e0174078802f29ce39ec045885906a604fc37094c523d60c2caa0413f8046007c017804d008e41f477383c301da0cac09f808490b30e9c0309087022a42041a480c51ea20174078907b087a2164a6254e79ea2094c0818fe92032060c1d38061210e04548408349018a0174078802701de539c83d843d298a0134023955320f9539e07794e6a8cb039c06c80df20fe3b9ca328e7a893739eca329084874f0e9c24d8e7b210a5194773947781b240629bcc3c721094b1621e907b21060d2ca9f9361072a51dc73d4bdda10a11ac1ee425380c2421c08a9081069203147a8805d01e200bc7d4804904a62f7483d843d298a4b14225844d210a41f41eec3dd069a0e9e1d3907ea58b04749bc870497bb094c7d4804900c2421c08a9081069203147a8803700ba03c4a85901917ba0474962870520fe1c449c487ea97bb0d24a8e950b0092544c5ee551daa16012401b805d01e20d4c83f80e72499544e8418349006e0174017954126c20dfc1ca8e7b20fe037c27693c52756472c3c886f10f561eec05783f9091e004c2b3832097bb420c1a4950b00920174078802f20fa0d2ca9f9361072a39ec5ee907eaa17012401b805d01e200bc225844d210a41f41a5832b07ba0ec41e086e5298a41fc3d5847b2a820dfc1f954ef872a420a3dcc11d0f721232a73c027292d52b625c84d086170dfc05742539f5201240308115210203147a8825320fa11341859018a92f0e6405d539f9cf64e0eaa7908297bb4de49e2430ba10e42041a48027031e4f445ee8e7b21060d7c03e954e84a73ea4013825300fa0d341a5907f20f6551418583a781ce4062185c11521023d4421e804900c2421c1a480c5006e017401691cb0dc21c2c3af83a706160a1c28d851d03d64162962c0e72589094e7d4804900c2421c08a9081069203147a88253089640645eec03700ba009c0178183031e4f447f48e7b210641fc5ee9361258b13b437342539f5200bc9628253210a53ac7739381aa864062962c02f00920184843811521020d240628f51006e017438b91cb210a0f7619583c129d641fc06e8ee684a73ea40628252822b018484383dd20fe0d1c80c80e7022a41f41a780c51ea200dc02e802f29de0cac1d893811f52040c7f493831dce011caa192c526a54e06073907d006e0174078802f00921b64388938121094e0e1e7908487bb045483e802707ba4dd6076939e87bb045483e80c500c20f748435149861e0dfc1cc93751cf50f7680c8ee701b2550c023802f004e3d449e8834f00ba420c1ee8343270641ea1eec037239904560628061210e3d4401b805d022a41fc1ac91491f52057ca9280d527561cc41ee9513210945260138f512032045483f93d1018a03c40168dcd1b9e4e24a5680d501be036473d81351dce1c4c83b870702360a1c14990592292079c12283bf292d52b680c811520fe4e247a88061210e0cf402680c52a394f460c78e7b21064efe07794aca713009caa190851dce0f1c07680cea2971aac35293ce84a703c409a4115809a01740309087067a03147a880372032039c8e5870b27561bc40178253010201e40af8fa920ee452c83d9389022a4efa9c4c18f27114efe80c80e7018a3d44078802d005e046c143829320b2079c11880b1271339eca8d9082a2973d4401b804d00c2421c19e805d018a039c370875f004e0b9caa2914b060d094e7a88037009a0184843833d00ba031480c80e70dc21d7c8e5870b01e2009c01682532a4a0d5483d82e72a8a0c1c28d851d229641647d481eb02060a1c7f481830235452e026805d00c2421c19e80c51ea200dc07391cb0e161b6438880f1005a146c28e905903d60a1ca73811a84a701740309087018a3d4401b901901ce4eac398807d04a613ac1ee95651f510f762759019018a3d449d181bc84a7094c7d48143093d094e0309087067a3d4480c80e7006e)) (q (ReplayFast.packedGroup 6 0x3ea400f80830032112c197853d018a03ec7a8805d01e2086c10e906920b241dc0df829326f6047a00cc0c5022a3ea407d8f51006e007c02e80f1005e006483e80bd00c2421c10d821d20d2416483b804b0526041408f82530e15041600f8061210e086c834804b003241f409f9081017a031408a8fa901f63d4401b81031fd2020c02e802f258a5524aa086e11cf60dfc8f5955c80c3006483e80bd018a04547d480fb1ea200dc0818fe9003e020c02e80f1005e0414840806120f6041c17f821920ee41a434c804b0f724b14aa086e106fe420c8f5955e85ff018483d8107020a420400c907d018a04547d480fb1ea2040c7f4801f010600bc82c82ff258a55041bf9083074239ecaae86f10e1253f483b42ff80c241ec08381052102006483e80bd018a04547d480fb1ea203c4a7387b884a72f748e54107822a3ea407d8f5102063fa400f807b004e06249cf4061822a3ea40a18105210204547d480fb1ea210f403094e719010186017801f0106006483e832b065e18240829081017a031408a8fa901f63d440788dcd1b9e1a54a8c87b9279e018433a905926c62efa082c55d003241f408a8fa901f63d4400f807f010600bc6e68dcf08c241dc251832b065e546430493cf0aaa438c3398675043241ec82c851d05262f3205ec1151f520414083801f00fe020c017825320fe02f484383490686420483d8461273902f601781151f52041c082825320fe017c06280fb1ea2040c7f4801f00f60174078802704360874834905920ee0a4c09f90810b1e047c38586f30e7a4d0ca74823105fe55741a08e7b20f60e6405e413f822a3ea408281071b9a373c356942a803304547d48105020e007c03f8083005e37346e7801906760cdc19e908120f6421c356936d08c5006608a8fa901f63d440818fe92a9a421408a8fa901f63d4401b805d009a031400f801920d2086482c907702063fa4a7e870b23960476a32901880330064773801f00f6009c0664061822a3ea407d8f5102063fa40c4813f1cf5006608a8fa901f63d440818fe900320ec4aa681151f52040c7f4804d018a03ec7a88037003e017480c954301b2472c37287330de21bf403081b6803304547d4804d018a03ec7a8803700ba047400c831f0f2251dc36c411d809a031408a8fa901f63d4401b81031fd2007c03d805d004e1e4c191831f0a7e0b9c843907b043a416483b937923961b8c385873f29fa04740c48e7aa6f3007c03d802701ba035c9bc4793822a3ea40818fe90122013406280fb1ea200dc00f807b00ba03c401387930f221b5436c82e701ba035c83d9379a0fe525c73d40c5822a3ea407d80c4822b04540a6907685830b04a9a813487bb51842be4115822a112c00f808300fe0f74840908509fa127a8fec32b2a2a0cba8a4c10b27350f7608a844b0092007c041805d01e200bc226907d210a0cac1ee94eb07823b9c83f834522923fa407e8f51006e472c38b938102691536044854ca2930454842844d20fa00bc00f808308960caca758ee707620f7407881a126de4d4a08ac1152031163e00f8083005e10f4aa094ef20f5153606b80ae8937179c29a42fd848a17220dcc2e72a6d04fe00f807b004e37346e780b92ada420a08ec293268608c405c411580920174078802f029604547f4810b021203f47a88037023a41fc0738253249904e638b8138823b04547f480fd1ea20424085814b009203c4013938927a251e438987170e0e047409f854d006e007c03f807b0106017421e9081210614049d68419094e0e742c78e7b210e037c1a191ca827f052c01393d10e2e4e2401b8049003e01fc041805d005e37346e783b126f23b9c06c9149239641ec1a083432102421c356947c822b052c02480f1033651e438b87110e5a04fc77382fd022a41fc24d9379037115368fe907a8373037c73d814b0a9a06e29aed3a701751536275801f00f6020ca1784188937045483f8049029603c40cd94790e2e0bf409f8ee7003e020c02e802f23fe13ac8fe907b0076472c19b834320fa421c1e1832d0b0e4eb208ac049029603c40cd94790e2e0bf438991eb003e020c02e802f01ce420c185907b2a3639ec08a830e861700ec19f91ca85fb007c03d805d004e00bc0c181851ea239ec84180ff02024e0c05d907b073a00ec83f80e705f904fe078819b28f21c5c0a58049003e01ec02e8027005e036409f8183030a3d4473d908301fe04049c180bb20f60e7401d907f05fb094c8e5413f81b24d741d880f1033651e438b86ff0e2647ac0a58049003e01ec041805d005e47fc275908500c241f4195845b210213b4a70907f20f6420c1ca841880c313ac048807b01060e9c83f841906fe02bca178e7a803f0174078802f00c203f407d8fe91f52012480c819b02960c2c83f849b1dce036409f9081003e03bc73d803505fa41f49e194790e2e472c19b854d20f54f0e225908509f644ca17ec30b20fe04fc840802f05f904fe9eb901909363b9c06c830b20fe018407d8fa9029603f47f4819b00920174078802f278641f484194df20f600ec1a094e10db21c5c37c813eaa030ec419553c3a032126c77380d900c203ec7d4814b01fa3fa40cd804900ba03c4a7f871729c24f0c83d53d7a032126c77380d9061641fc03080fb1f52052c07e8fe90336012402e80f1069a0d641a9907d2102) (ReplayFast.packedGroup 6 0x102c1d642818b82196a13fc27f050156f63048552ab7741a432d556d8cd21094ab655b986ee1322adbc17502ce296aadad03309f240c2ad9c68d0cea1ac29eec64527b956c60c48e72ab5f157417c911eab5b1a242a955ab82a6110a327c6470c9e1ac2ad4c7590e2d569e30185aea7871a6c21c93c28e8f014c02a855a83eb07d43a38716aa3f17c4a8f55a581060802ad1ca1f27fa292aad0c1c50401567e2f885670cfe150aaced1ef036d2ebe61892dd175d566e61892d3175d566601b803b088d565e2b3867f0d3956565af8b6326222daaab6c50d2ad9564e8a8812aab230ddc26e84c8ab1f0f941c2558da29205e2ac5c37d06f641a401981db0545562633a92f4ab0f19fc2a05585885e196a40ec6631039560e3488558aa17198ca8552d5884a4b52ac0c5f52ae955fe18193c2aafb1c9c0cb557b87063dc240ec681103955e607391feaaef020403f859aaaeb0f9430955738bea15b42e6830307ca4f0c3eac7d50c2555be0b78af4aadb1a1c40352cf8ea21f2c12e861503e24b3aab4c47d08851f0e0be8fd28b571f0c3e488070fce16ac1685565825e0ae2ab0c5b50b8e0942a8ec36d2a39557e015802f02f15566177955888a31a04228440b88160c4aaaed2b125a655661ab830eaaab0db41d551438bc6450aaa9c68f241955367b18e87031e40c2aa4c5df0b5d55160ca9030aa873edcaa0c19f1de93bbe8138eef1f6154d60c58fd08967109c25951bf8bea46faa8fc5670c2954761fe83daa7cb17349f24e538322064c729551b812e02ea176c2ed0629545e2fb8614aa2b3bcc818819f1f695446a889018a32f00ac8cb55139f9e063473455119cf606147f4550d80ce1e5c1f9550b8d0211f434f43dd868e0f72a80c161025153fe0778252a4d316fc2e185c724d152dea5b84c4a9fb159c67054ef814602541d554eb884e12c2987d30f17d1468e8d18200a4b7496c2a954e98cfa1a14640521d8bc6181c1b6921d07aa0f249cf83a8a9cf025405f53e98c7e4fa294bc22b252d537e2ae8614a9bb03ec0a251998baa199c29042818cb20a048cc84cc839b07fc0e654cf886a0dec26254b78caa1722a4bc169232551f6a039389903216a49c441a38c02031c0d186c0a7fb10bc9fe5479a68a50d2914c2df0442099c884922928ef1d3c4125465a7b651868f09308a7e709d416993f2992f15b464b542f8296547a9afc51526bd04e619d813883f705440fd542b866e545a160c14d05814c0e28a9302a85316cca5b4005809a00129e5c1532795481e0ac9206a45f0154917535b82b64d6a8fec34923f94aae33492aa977f06845df51ff81f247fa08ec67d02394f8e2d994dc802f037400b519580e646529eac15727a94f5e0a994fc873f0e741cf43a781ba0e9a9e9c0dd2a21117e1ac845ea7a3053ca7f42ff86f60bfa9e7c20f27a54dde1ab9376a71f0d749c752638cfe498a9b1c21d26c54e461e39236a6c30d449b052c5843a4b121b9c21d272104561b981148deb087437a5343840a4d0a405c5b310154f0e2e693e2a76f16cca6753a382be510a6fac1851be94cd63489334a037037480d535181d24d423d3c6830f4d2cde2e78b368fd705243f543c981260f229cfc34b28514e761aa9462a56319dc958527b869649ea8adc34b22b54536020914c8fe314343f891a89ddf067c7775069850241a29cdc18f1eb14e663f388250d714e2689882c8a70705bc2574bc1992a175464685dd1676173c648859d18121b2c649867d0cbe4dec5e0917b85ae45ec35f53818b3a168c9b3537b84fa495a9bcc0c70c061b0441787510f4a098c2d683bc89370c3c24d8312a6df0d1407486d8a6db03bc0604331869a0f04198536386ae55829adc699058504e6026844d26b600140018138a5b7079c96d81e88a6b19cc29a53618a9e0cb2924c0ed078e49229acc5b507b54c7e1ab9358a58b14bc0f551fd842e056c372514b8bca189a871c127025a009ca9281e101711e0e01d87830dca003418247a98f520fca867d31f00c54326077839d26fd390e0ce8e42a10f16c42df824aa1031a2c23b507f873254fa83ec0a30142172283dc0ef292d41a613f80329f530baca6f4ee781da10626e7c60706da178c2e4438586c20e125eec4810d3e18cc2204bcd869a0cb25dfd50d01f24dba3dcc6f90e22032c00781348f2701f49db473d8a1a17c43f7472b8ce6458237bc4c9099610bc274439f8d660e7c04a91d5012d041608283a48b1f10dc262455583ba0732291c2db14090cae410920b0a45068e19581a288c7145c289808106250cae395883085ff00ac017843502f2132a178c60b0da1094e04a80b8827f173c9ed411d8cbe501a08ac0b5045a0292083cf05219e0ed486441058bd602e41d140c58c0a154a05ed0e1222901860a4939880bb472c3dd848e803f0f5c419953f05e218241ed40199b9a373c00f808300fe04547d4801908960174840914b0945017600c844b018a04547d480fb1ea200dc0818fe9003e020c02e802f017a01842c7954108f641fc1bf908326c239ec071955d0de21bdc3728797009a0fcca80907c817b0cec05e907c80c3031408a8fa901f63d4402e80f100c241f40269085020a0474a624105822a3ea407d93a31ea1018600c802f00c2007c041844b065e07f400f8083005e0064225832f0d2247f2030c02f022a)))) (q (q (q (ReplayFast.packedGroup 6 0x308460b8c3d0d0a300c5fc8baf181930866018bf927fa30846068c3d250e4ec2601cc0d24de20648dc8c03102e3082601cc3d18063034937881921c21b343678c3b286a30e2b42c3d52d030d3c1974c03981a49bc41186dd103e1ec42ed86691852300c60b8425224211ec22083ed18725a0461d868125d230f2601cc29181a49bc41186dd1576300c893c1ab1411300e6149685224e300ab42c37f2bd95a0e04d8178a5a31a2c358523fa4b2084c10a869ca3ef176c3198629247e47da939c7d323264b4436287c70c521674939568185f20c0c2998c30acff0fa42e784ef10361ad25d7c6cd18762ebc3678c38975f11f433484250b9e1ad440f87b10f7a110c220881d2806046417c855d175d566e36d91d6965719a48d891d725ae173c6188b2b18721624acd92cd141159f63628bc9105559ee8bc926ea7631b3461d529d8cc6173c94e881c8e8b1c543a293b096930224064411f82aa03d408f4b4396864ff45a4567986da0ffc1d2567781ce4a82b3ac5f10a8159ce2ae9671a332480c8eb55038cae540ab01c6692c0555160c79544a2871acc8a1535b842e4d6a00bc339002d46560359194a7ab061c9ea55d18bc25742971c6b325c54c8633693208a8b1a0c2a250dd8cda43720e6c28303994c362ec930c845317dc11453ed8cc24fb2145c665051553e601c94f8acdf15742b0855319cd59b603d859a9f2b3e54828441986b21062b35c02d045d59a61ff83d4accf18143134453809a0124229564fac9e475ab32c3032cb1598e2c08536acc320848c59658acbf189ca22824eacbb01e420c564f8ac2593ab2dc4db085e0ddc88794050a024a52b2cc3e30709595e638927918b959563e596538bea0fa430956518ada29b2b27d2652271571eae39138ac9b089c16451bf8ba246fab1bc68f2c6d592e2ae919885d70bac18856498c0e0f62b23c3e90c2d59162f98612aa9317fcaa4564389c2033aae8c6052ba159063028581223e0e54313563f8bb6175450d563da51a13ba945c80f25162032975c60725d5520e0a79482ac770ddc26e84ccac73180411385aea8071984a0151058bfe4412959c6610bae148208fd2b3023d58de1948476ac6b0fa427756339cfe40840c28feea6df1854309936f0d3558c63028556a5c3137c970562f955e4c4455d55af8cc656ba91cc2dd2c06059c91c4bbd8db62ef416386b8ac5b4e04a03562b884e2012a3ec36d28f958a608782a0ac4f059c16552e38a2a4b8ab12c1e525620e841244aed82de2bb2b11c6050d1e16042a95621a2f2475a8b7c77305912016402859f0b4a45ba9e1c5cf0cc61ad49638821103e482c3de93c2ac3f181494255698cc655a2963c50b258e475a971c42f25c558760168178aa6f1e44a9b477da2f24452168c77d05a14a7694e880eac374dac92483aaa787198c2b693c2aa930d84aa44805900a201c4159619903e43c2b0bc5670a8158262f9918ea43b0ffc90e55f39b7e57268a682b8ab7b1a44ade55af884a5722ad3c7bd0f62198c22495af0d351d960e9930d0eca0a6aa3ec60707fe55549cf83a4a64b181434892848dd71a04375444588fa109433187b10f7a4c9422251a3a3460ae29b3c601044e4d9a992d5af1039478e83e81788dd7198c212847d0dd6478a895c601225547b60ce91cc8c07180c1b087ee984f0b6caf9932497230d94ad3413ba3da04ea3efc663184e2e4433e87df1722582440c947d140a4b345d6547da8fa580c4f7560d8b7e093a613c6631722309c54c89a9156e180411382dd0906580a613c663172219f4b0488192c1a309c502560d8cc65832b04d0e122621b042d4860113b258245b34b91985e299416e960317222be440c822702ce44c4166436b8dae0daab0ac6010239584e08c960aac23178488f4c27a64e309ab06d5ff0d72475c16e960d14b9583e32c937306f61332b05c81f0f62110a613d60b184d58369bd89c2ac174dec5934aa58cc6121c15e869e8fbf26a455b8aa505ba4b3413a881921c244c43ef560985ba059c1665281a6224a04a0256078bca093a2a2c5f90a89485616d82230bba48525ded19b0db62ef4a75547d85ae09d49c0947d27b5581691c86b8a863084ca18560385ba1ae2942c68108fa10943da87bd089e4a1440e5601849217a40f555ff85b64c929ccc2d7273157f613a92c727b557ee8dc9210abf3207c8eb55f7a2624bcaa81c6430a264534151425f8446099c12f537385064dca176c2ed2a061332976c5d725d9026605f94e70132132aafaca1906062972af9d1e117a157c63d8881f248557be03e830eabdb136488755eb83063d82af4cdbf08e50aa6020803f05514bb618186630f1e1ec497690dd039e1a64150810f089153760ae94dca25744ac40b55e78b024c42985c175261612b2af2c6072bc70ffc31355e1a1c250d2ae0c691241955561ff95c12aa9577e10c8200abbb17cc2e79406abb7475c52e55d98186098aaebc17526164bba9ccd399202157561aa84a6aba748fc90855d18b02189aaaac5e307fe5552613d1d7184d492e92581369cb7065472d51e58cc61ec43de86a10d3e157431991e5223d573e1be80beaad31094ab44451884a1142ae6c37107553fae0c18feaab97050c219810cab9311f440e95c7ab5e1102ae2c56118c1570e32986551b9d57061e483d8ab7f025c05f440b8756) (ReplayFast.packedGroup 6 0x1974ab986b7103e208c3da86dd28323374374956509e155ce16e8c40aacb2cfc66080050ada33740d58b06a9eb4c4463b5419a7fa32f48e9c68124d5114e2ae85e32cce330400283e1081e114c64a8ae31486203ea7a88ee88a700142ea8b3f0fbe1ba4a0c438b800a175459f91d72ae62084905918b2642073c1b08cc1000a0c0c1c580a72aa6474c66086cf04922d420b6c16d167e3304002863f0d0211f48eb881f0f7a500cb0f8c4082db2cfc002880f2a160a1c2ea84250d0211f432e956523ae4b1c410881f04f209dc90587b10f6a1104ab4959908a60bec0a993e70ece1b4c0b6923caacb20742ba86812a16109461d92c7103e09e43d893cb2ad1203e002959b101d554e3678a7696ef33045658bff0cba2ddc1139239144554de2b685f704ce4622a7ac81b23ad50c633e943096d72dac30a548785b6501aa3cc47d25570c0c937927f255550c6a3c9402a7cf4bdc15f53b1aafe4cde901926ea65315b4aba53278d9e28fa991c24301c208fa97bc575041e4662944d28909e6039406f8240a51303a407182408e3353d438c5287a3724a22374c4810fbd006e374801aa50358848d452758c0a554c2a9906f83e241ba932d0e1222549865fd93fd1831479e2ff860116bd464e322863f27cd2cd626f8b34a31b03f40bc5159890a121c5b5514585c60b6c4ff506f86324de2660c0052c424c7459fc005198241bc8eb881921c244c459f82dd1851449e0b79192967f19d459f8c10a0df00142ea8cc120de46c440c90e10cea1b1430089dea1db1a145264b3f800a17548d8881921c22cfc660506f8cea2902660c675000a175453c8ba30cba310c93b8b08987717548d84c3988f64cda61ad0831de609648374c31865258dc94a933502860dd2614c6c50d8616a48f34b91844e2e4260ad255242116ae2d584b0977b10945de4c01905e4c1a5dec47b08810b2e16e8167280e18d41654b9789d61b4259fc675260e2dba12bc5cd06062cfc9374229818e08a412b8262972b1a148f84b9385ba29d2249c6090cee19d4322863f09be5014194849324e92df62f986c496eb206c9914b4587d246c440d9120967f4634ac74b0f8a162e4441091d6919f05448ac457b8eea1b6c97b82cc800b001433a867719ca19d40028677172e19d40028677186a326c1d98a6a889f1a0c8f84005800a19dc605857b000a19dc5be865d193a113c8ec4771a37244c4876457b800a19dc2ce8c9d181619f4360882b0db64ca4227c2dd1475102e2e78c0d23610016002867718721974227867d08161f7c240881f0f7a1a7c89c87b1290e208c36e80050cee0a1c4678217090213bc1a38c98800b113c300840b0fbe120433e80050a7a0a1c32e8baf0d7e4a34416882b09de1ef436d91390d3e46c410b834702ae173c2bd82bf0f5a1dc2205c40b103243842278677161e102c40c90e1089e2ce633e932c966b19743229280961f50d43678b94901b0ddc266440b881649bc33b880d166a4c9c50d480d8cee0014227867d23e22ce4322872527fa1374587880c96732d149938a528817113c33e86770cba102c59c96030d6a173c61d4b39940e276c5298601177a58aa205c44f24de19dc59c85eb0cee0014227926f16724ff4322872509ba2034267911b06e20bfc205809502f2040c59f480d8cba18fc6008c15101a181412a4b3f8cfa191c31f96031356276c51680c70ffe07c415c4b3997ee286c1d98b74961f113c33e86770c8e18fcaff8b0f150e2ce459f80c7260e1ffc41681f10f6a5594228480da22a4a1441647f1903e1ad22fec5cf236115161b884cc89070ea426c444f8cee197457e8c371732089c93243b38c02089c16e84832c0500165c9867718622e4c33b80050d9e1f7c32e92872352120433f82870cba20bc41688310f3a1ec43de86dd22721a7c2b5856906d2521c64c4369809a012c2a242558d6a173c6194005972617f433f8677000a203c40686db21c21b046148c36800b19d43688369172619dc32e92870bfa19fc33b82870cba1914360882d10561ed436d926f000a113c61940058bfa19fc360882f0f961e742e785672b3e565c34d87e30c2a184c40e81f3090a121c12a8269228a1fc43b683b300090da65c9867706d2307c6608cc70cfe17f4a1886c086d3197433b8b9327620da493086cf224e1f7a1b4c5fd0cfe143421385cf0ace1e545fc86b523124a7402581f3090e208440f82550f3a1f2c5c885af0f621ef42a0861306d25664a9b936ea4c3338c9308c32a90f00dc01d844898633384618867d0c021b0441586db2c06299aa18c82b14a61b6cb0153b1884e3384618867d0c0220145decbbd0d81449e143867f23e2260c4bf9126a50f30dc1138afd24cb48e4536444fac0619fc50d93fd0e4a291c26e842508fa113c18e8a2ca4c319fcb1591a9177b2ef441551278cfe12049308bc90f9e203c89c856b0ad2326627884ef02ae039ca7b4c97a4ca49ba61ec4cf223530ee3678c32972719dc5c98b990cee46a441586db18732da4b0189da9853580c5364c178b9e1ad4606c819180743848c04bf98cfe173c2b394108f2b173cacf87950d692de62fa85f716f12dae0749430965732646528561193d2aee64b948694132aec6068a09185230f45d78c3b16562064870930716d52ebe33484810cfa4a4a55dca091852449c55d4a099412)) (q (ReplayFast.packedGroup 6 0x561221cd3812c5a4e2435b44118dd2337c23d8cbe881f0014151405b8e121b5c02d811a87170db4b34436382ea4bcc17dc63b095908ce8eb81cf1042482c8cc41c385b62f448f09212803705d41b28b910ef21f1489b92fe800b006c6608b7f1826001452185d50cba49dc57141c185ba589a0d2c6811cc105ce2fa932882e3133c1b88363075a1044129416d81d2543200dc00523ae00142ea838b02da330459f82870cba208440f88191046482c3de91b90dba466428f881d00720c04320801b02e226440b98cdd0dd21a8497b8c9882e32cfc00d864102da207c3de881d071619d40b886d10bee07042fb8cc1034a4b845ce41c199822e120b8cb3f10421f2c0b680050baa070cb2987df0c2a184c074920b233208340b886330c82197428f830105f200e440f87bd103a20648dc87b10ea23304285828706ce0bec371873f03821fbc1b2823302da33042074233800a17540b6861307c233049fe8363046617ac5a1423399822cfc002865d2a6e2e120e0c20d046607040ea440f8c2a08341438af51716031c13381d52686070413142fb92d24ff42a141c3967e05c4319801b02da207c3de881d0f6220843e5920b07160014143865d06ce0bec2ea86150c2603a48cc820d0a3e0c0401c81a90dca1eac1f9848103861a821b3c4872b561a8217dccc10cea26244b4893709261b420e1c5d50c2a184c0749199041a25c428f41718036190400285d502da1974410920b0a3e0bec180919900722cfc40f87bd103a1f2c40c81a91982142c143869b0d3a44e4374848708724bdc96381c302e2103c8c4861301d22c3c1b383f30a821eac4b486e486cf1a6c24386e9103a1ca41b393fd12d12c3e2ea861325ee00244b8c30b0eda4f9a2a0c3f30a821eac97089890dc91ca634d848723720d9c2a1d21112e10d9e30980e900724dbc37186d30e7e0d9c0ea82330fdd15061f98937225905c659f881f0f7a19740b6869b0dd2006c320881d103246e41c58cc1197a339c9fe8b3502e1103e1c5816d0cba006c59f881f0f7a1a6c3748641103a20648dc81730bee0e2c6608b850bee06946608493173906966608b7882e7330465e8ce727fa124c0b8c40f199d006e32080050baa05b432e88212416147c17d919900722cfc40f87bd103a20648dc838b19820a1c33f86770d361f7c21c92c7038606942d385f113222c1c65e93fd199e12c40b9817502e2006a0d2c65d000a2cfc40f87bd02da208490585d50cfe147c34d848708f219dc3ef86410602207440c91b90f961e741c58cc10c8a18fc2a08319034a184c65e93fd08da333c26f840e834b2cfc33f816d10421e742a083190a86207c3de865d0d3611e4002920b24c64bdc8cc88190e52330414386450c7e53e406e80e901ce46245838cbd08e604bc0d246778cfe593a320c16d000a475c410920b21ba2dda301c1c7045d15ce0b382ce88a719fca06438b8cba001459f816d0d9e1ba43ef85d52362208440f920b0f621ef48cc9139039e18ccb14844286c70dc426783a483534cdc86e41a7903e49ba0b6cb3f000a15b466081a702da31942b08ce7194e17542ae926f28f2208465e918b262231dcb32838b0fbd069e0028cc1035205b45bb92ad06c6475c40c91b9034e2b8a0d4c16d000a175459f8561198206a46308ccb19461b3c66d86e923624aac4108cb923165994af68c7283531b3c31f855d02da2ddc90680050baa330459f8677035232549608821231615cc63583e32cb2147422985e50c46453426c90648ae72cfc0b68b771982325496088230dba207c3de895512a600142ba85730aba0a1c32e931119061a0423f8c990d3d114e59f816d16ee330496088230dba206433b863f0c0a15742a9939f241a00142ea850b09b2290c2298b3d229a02ac3018e8f0a3a39e2301c6430c8256fa229cc950c0a452c1f0834d09de11fc641931118d6597c10f860316fd06a60b68b77167e00142ea87df2362207c32e87bd06061ec49768bdc834f12bc0b48a4282db069c00285d5167e15842b6855d1982142c31f816d03522bfc6538ccf19ba30ec410881f10321ed48dc9211187a31dcb37931106324d5c65e41a98bc6069c00285d5167e15842ae8cc108a6332c65191b1103246e490895e518e505b636781a9167e3304002856d174231041138cc1167e00142b6855d194e2e840d38ccf0baa05b458794f5197930f63048c7717422e44620440fa42231da0d4c005167e1584660856d081d069e59f80050ac215b466081a70352103e3678ce6835306a40028b3f0ac233040d38cdb14e606ac58141a9967e00146608561034e328c2ea81a9254a336a0d4cb3f000a15b46608561034e339c2f18ca306e219749fe840f099e32e41d2847d084a0be422087b12bf1069e00285d5167e15b42ae8cc10cea191431f94190aa618243028c771742329c0d381a90da2133c583925d018e3b620d4cc3d2ae5069e59f80050ada330431f855d2832154c3028645034e30f40d441a7967e00142b68cc10c7e1574a0c85530c0a069c0d4d56514ed069e6608b3f000a15b431f855d2832154c3028991131a329c5d0860918ee16c41b8837f0aea15cc322872527fa133cb0d8b07197a031c23e8a7709d6069c0d48f030dca13ec3d583f91dfd55ce66e92a58dd24a948d85419967e00142b68cc108a6329c18c8a770baa) (ReplayFast.packedGroup 6 0x122464c873f101e2c22244c3e10a2a15844c38cdb0aea475c41186dd09de13cc34c8489090237246ef8de101ca50aa1c3c1110aba16cc2dc862707c2145463385c30b6614545cc8c3b1042482c8c5830326420e1c6ef8dd11c22073c05382390d3209345a94c67ab8a319a5f2d10927b62cc25cccca30ac232a23fcd47b1b0915cea578d9084f701fc09641b38502135a088c11104f62e6486581b30d9a1abc6df8de50cae190c1528d4328d22f5c161c2931b6506ce5cc827b0d5e15cc5f28b990aba09ec34a81110b9e14546f28d9902ae06cc539887b10f226c42f881af0586184c30a851f87e2458a161c7f90db630ec52141b39b32199c2e785150356475c58188210be2482c3e591890a3e084c28a8d99036206ac0d982c3114a2c0c3b685f10616184a5f2cb9904f604442898a6d17ca335c57e81ab0d5e36625f2c6cd04f52e662b9827b17322f9436681110b9e144c73c901119ae1aec41186dd21d62bf273cc57304f62e645f286cd022214542af8cdb23ae208c36e90eb16052f96289851514e6157c5364b998c86195c5cc8e791b7e0a945f24e79a25a2f964fc8cbb1c152e6632191611b42382c0c894d12a4e352213dc1110ae6144c28a85911cf21b447178e790a0638d2088d137173211e488e85730a26145428c85170c86556ca3191611bda0204041934702b604b40f594571a9236e486e8be517be27e45f5820f022219fc3ca90ff057e4f0c0df82dd04f61d9a89bc6570c8644da5ccc6570c862e6489bc2a51b7e44b62e185b30a2a14649b49503208a080287fc5130a2a1a542c88e0aa023144c16e8c369733144c8088bdf0ae6173c5cc9465186d404623c911d0c86404487f86d122c2432c89a8d3908f24474368864322c2432c89a86670ae6173c28a8bd717ca2f2c2f891b11042482c3e5851f0c2610f42768d2ca197429c9b450118c96195c28981cf28d20aac8cc8e171bda0ae43eb90cb226a44c46a48bcb18262dfc1489010a23b15cc321855d22c239e287fc5130a2a1b342c88e17219643766f68db917960a3c70550cb887a352489a944302590a5e13a82d7052d34ce699843d1ba1429e10d91a09fcb144c28a8e8f80fa01ec2ca4e798a2a39e42b6855f19d139e6289851529fa3392730d4891c69371e6d094cb1b1133ae12781e899cf45349b44cc19b6a1474709498d87560c522b9cc410ae6144c671898d1322145467392e51bba36446e68e0b042e055c07285610ac6457a2b9c5150a26164467185c3188233042ea855d0b662e8458382270496073c8cc920b0ae629da66fc1ab14ed33766d78e210a3a3832666c10329ad332e0b38a76998315742898ce30a322d4432085d92b122fa43378d3904ea0b4c0878764997f522c6e34cbb85ae283a224c7bd0f62110c224863308520c1c34f875f05761b8265cc359083d247e48f873e994b4c3c6534c9994f229b42b08a7299272c245838c758ace2c0a639ca7314f2159c53b4c6581be05440c781b4923f1f7c64a417f86b205fa48dc7df0e7d245e01881ff0659243e2d8935892170b7c171945c920f1ba434f4905a6e64472481c42d253d23f62ed865f0ace502c921455998ca242c47e8559092a4ff448d8903120e243c8f8891e8ab324142ac8917120d318e8698f07076a432a48bc903172a247a2acc8fd0ab2319448587250c9a318a47ecc651216156402a804f18ea31cc48b88fd00d201bc1d8841b07ca319448585590a06434a63bc65f17f131d647f850707ad31ce63286cf12153196275806b00de127c2ac8693173a318e32c91e898c31a2c2534c3da35228223dfc60700aa013c1b691d08ab3156447f84fd121601ac0378479093e240c2708907110e109c3df884e8ab3156433489028ab330f42ac84fd121601540298479109e59fc48b85890a6658c417c8903141231843d787cd1032112427881910d71318687091a9123d30f627e8c3c921f19f448f45598ab2246c487881921c2247c61fc5ff2865243e8eb890e8ab3243c2ac80531fca2824940891e8ab3243c27e890b00aa014c48b891f187e282434486af0ab130fe2ea91a90abe59544174c3d80d601bc2534c2d833e41041da904897bb0ed475b4bd18c0e189a5cfc5852b592e76028805508ed2e4ea6e9304971f49440654b79897213925bbc6c3163b43fc58e4b05817603042f2809684c32e5c1304779a14e3d8c21e90b084c333ac5828c3f0e7e1de466695d71949096e13085a904b52d0e16d8223167f18043944b0fa5fa49c253ac5dd05c61ada3bccb050ef2133c63185db259229d461f9277173d1de6675877909ba31d426d8c3f197617fc3428b050d8220ac5c992c90af6059c53a47798ef229d45878cea966b20ac36d92cc961f059461f8a6385ba43f23bccceb22aa506cac88cbb194a318c63a8675acf644522b9c2dd0ef2208433a85729313001435985c106fa56ea140c6b3050213324b8c1ff269925a613391be926f142c2ea919f24251dce3b982ce8eef18dc31586310c721dda3e2c22705990e36077913c870f0e342d083868f5714542898596837b47240de473f94c62e3c6168cdf0766324a394d1650e5218bc9b247298d8218a48b247098b9e1ada350c2db0bba088c3bd882302de1adc31782ce8ceb18bc35b4641843a07a22a1c685265915062ed92708927025401944878d66))) (q (q (ReplayFast.packedGroup 6 0x1f424e80272c850cae7088dc11c22364c70784ed01ce2efc706833b02b22de402685131ba234ac52e885f23ea08341954d2b809e005469d8d2b19a735cc0c38df0977f364c6fc8e150b7216cc633945f06a20d347088e171c1e13b43138cd296f3364c68d80d91bf2385400a8d3b21f20ec427094dd1aae052c5df8d7316f2384a88ec16106b2129287cc3191c2a13a487c8e0f223a355c22e8e111b8337046ef511d802a34ec3258655025e11cc87fc359297143e670a84e90896364c6fc83b5002a34ec7098dbf0972355ca6a8d72a1d7005469d819b033e35cc1358d1a99a7144c28a8cd2a1bf0124109924ca1bb03ec8c84a1d8a26145450e4e79a97a02e26fec64322c137e62698e129b83144c28a86950d32385c6d6c6250b211c161ce936c84db01fc9c3426b809e34aa0eacdbf1aad018e24586e9091d005670a81d500c60054a4695671c25075670980d589f23852031c26b1bbd00560318e0f1bbe054c00a8d5701e639e408d8df901e601247078ddf02a600dc28a85170e0a1c2c38891cb066a0ce47069571065d00560318e0f1bbe054c01b805101aa43743858df91bfa346c02386e10e7209b46d6829327ae046c6b980f1002a07542498d0104723742249c5190a2e00f4249426d80c6383c6fc803701aa377c0a98dfd1a36011c37091eb21ba1c2c02885b90a2616cc28c8517008237441368287023603c400780f5006635cc04a8d01015a08c4320914d1c2e189c6e0861104b22772136cdd1008e377c0a980370a261464155946903da370470b823104d937f686e870b00a2377c0a990df1b5a01046668d7301ea37f408d50dfa1ba1c2c6e880631c1e37e406a80511bbe054c01b829327ae046c6b98009002a3334370803d0e72340411c81d4a1bb018c7078df9006e018c70780d51bbe054c8e5804b1b8200246ef851321ba0aac6d682931089035619a83450672035470850dd850e4f2a386c07f03d1018e0318d7301ea377c0a98e7902361c343b7826b057d404604580e1015939e66fe8dde80c7364c03180d91cf1018e6ef826b00c637f61488df084d7084c6e84063a0221bc43ab826b021e195c32182a71b5a377c0a98dd11bfa018ca7f8d0080c700dc11c80ad271a22b400880630dc137f62e185b31bfa0932135c5130a32374486e81ed055608c44058dc104d609649338d1aa1bb043c32b8643054940466ef876b02a60afa73cce152492346a6fed0c91c2537e60748dd081ab03547064ddd8ece0afa6eac0f32465370e06c80e51a2d34ce2b0855f04c1343e699819b033a343a6b4c615230e1c226a5c5130a2a1b3436785909a6735340d08d129a5700fc28c8517013603f40194d118b9e17546714ce9ab6e55bc4d84ce5844645ba670c72d0369336e65d8bb505ba27e265dc2e119752c7e58f89cc98e331c470c4cd799ae0d241a38e2299af4d2c7174cd58a26145ca2d4c719c5214fc6e1432b8baa199c19591d698cf145428b832f09c20cb262ecd011a0e10f46774c37a8ce34b23fcc7f91b412f7e6998dd497332c7c4e68b5385ba2cc258fc2db05c6283a27ac4f51623063c0c28d2a932b362411b8d909307260c8fc49858b8616cc125498385be0b6c5da498180fa103405d497f99fe37c41c18df88bf7352c688819f1acd164e10d82008aeb35a46b5823919e5158e6c28d8d051e364227ad0f91a5910561ae87aa854706744d8423380fa01ec3d541c3841e084c6d240c38b86190c06186570546144c2d9824b046610545ef8bb51556070c0b389f8882b144c88482df103236ac89881d327e630da119cb4b163e2c4459881118baa5192061c0c30222182c32586570a26146411981eb03da0aaca34820304620ae46f68dd91c16368420a81570eae1daca6182be8467030c2b18e0b0466144c27a45638cae190c15284899b7e432a230c64b0c86189435844158426039413840c382221b2c061438787320c4206ac5150a2e118419740c38aba04442dc85130b660e1c672865f0c4e158c061847906b2141c66b80d52746261206ac4130812595a061c55d0b6604442dc86270a260e1c672865f0a2a33844c094590c96195406a8415069a10142068cd718e231742fd85db24863354410918b0f4a44a42c980a7196a11cc236814309ce12e491080c321bd03562b1855d0b6604442dc86270a260e1c672898128b21b3c66b80d50d3211fc65a9475028605046f3898501de03b42048deb21be12e427340d5822215742d985b90a26189c6ea848901aa2612244c5130a2a33842b58569130625fc088860b028e36642448d5881ab37941f085150a2633842b58569130625fc088860b01aa03bc2098d991a0e31740ab8d590aea02ac8e645638222144c1c38ce5010601fc3678cd7094e327424081110d9e158a2bac51302221b3c66b865f0a2a33842b58569130625fc30581ad1ab2488c96b45638a262bf466b8a6d0356366227ad01114d912262898c3705b637f434c8ddc870f14542ae81110b72144c2d9862707c21b3c1c3847923ae208c36e85630ac21cfc584848909e9158e289851519b613d45818489835632621c3c1110aba16cc2dc86270a26145c1c3835306220e541cc8cd50a2a33a44ca89990aca158c6f38d091c56375c0ad80e122bd0e1e088855d0b6616e4367862707c2144c28a8517070e0dfc1ff840d065a) (ReplayFast.packedGroup 6 0x49ac228950b154a207418e831b025e04cc15d8a090572587c0f889d10452282a38ec67d09b61c1e8f88a028baf175c3cf454589b2151426946ef81f6183407d848d0dde03ec24681771a26036c6c4432b87820caa377c027277e366a306cd9701d236220bbc03d0a32145c0bb44e38c9619542718472891b123407080fb1b11138e1a69474891b03ec67a43f3a7de1faa1c3c7390ed20afa195c5150a2e2f32161c2e7063d07d60fa813481f703940738dc31be2374c04993bf1bad017628985151b59005600a939d002a144c28b955b00b9035637091eb030a54e2030c18303d1017600a80fb0a26145c06a806100ba529468641e981ea531202ec01501f60354030864b0c861ac46c98daf19aa335c2898517062a4e7c1bf83a11a06341c6828cfb009a1a6427680e70e7e133c02e8dbf19de00dc0f4949506550176681804d1a0e192c32a847319e211344b1805c81ab035408dc215042e372206acded04263762030c0611b2636bc00a80fb19aa335c08d80d51b26037c01a80150a264e7c42c8e2081ab364c00a818f030a352406a8d828237364c00a811b0586063c0c28d3501aa35b2161c01501f6335408d80611b26037c01a8daf19ae319c42c8de0823701846c980df006a192c32186b11b5e005407d8cd519ae144c28b811b0586350ca318315273e02041bf8e1b270e4eac6bc86f1030a0e1a161cd9301be00d400a85130d3207a40c28193273e1cfc66a85130a2e518c18a808106fe133c161832b009a31f46df8d3e8657144c28a806723ba1e5c3d683f907e61834195857d1992199cae9432b8abe19a460a8cc4858735049c38d7683d31a640f48d92823701846c980df006a192c32186b11b5e005407d8cd519ae063c633811b0d3207a643a91f48237046c70d40619b2636bc00a80fb19aa335c28994990656523c0308de502364e7c70d411b842e364c0c780df006a005402693ab0de200d437087070a26146428b9463062a020c1bf80af102a003c118811b03d20b0a030cd93002a03ec66a94990656523c0c7949109d6037c01a864b0c861ac46d78cd70086195428a84ed1bc61a6410b86ef09721c7470c804d27561b8403386f10e0e1e64030847b1aae518c68f806f010633348d0847318e232da030c5b90b8201842468d5b0896014466683d909c51c7663380148ddf364c0c7801501f6335406f94d30dde319c70c46ef811600d4289851727561bc46e080ae8657364c06f80351b5e005407d8cd50a26145ca318315273e02041bf938729a6022c0c280af0de20cac9d58e1b09da3862195c32b042e533207dc0150e3a03ea231c5130a2a118c3d540b18dde02c22a6c215042637b2231c4610b290e1e057854d011634841358d7881f7005428985170b6603ec2e0898c8657085c6f140fb9b2600541c380fb01ce389207dc32b1c6a118c28980150caa03ec9cf8d93298e0e1c1958cd728d6192c7158d451c3a00dc02687351af6124c2398d2b14911cd6289801501f64e7c70e804d1a8a00dc71583871c4a118c5df837f1b26531c1958cd728d61cd469193c723fa379a39ac19d0e692926289851514922f9c523446381f6118c6c94cbf9af6060c6a24be78aca158402e44639a8a064470040fb88c64e1c07d473380a2437207dc015070e0cac66b8d9328d6010c32585150a32145c32186b11b5e38347078be728aa014407d8d830066024c6938dd10e663764aef8cbe9c1f00541c385b90b66189a706cd931acb35ec0c38e0097cf5274a2a8d93002a14546b28be723fe112c419446388c600526fcc19d074d37c607280df19f1377e6958e1c9b5f05646d1c1571bc91cce0238d93002a14540ce81b70e5a1ccc37c93530762456c6d191cb007236c41d38dae9b47080c8d08da29ba30674ace8e428e6b0ed439a4c8f991e15846464be79b0638a46b2957917c338bca6d8e2097b314545ec8be71a6615b45f0432b865600526c9c0150a26145caad8d929b830dfc18a4d939b42363438e864b0c864e746cc86b10d3216e42d98dc70c4e09825f3c51517ce2f626b9ce29076a38826abc5130a2e0c54712837f074215346824d3b8e921c02695ce2b089a357a68dc2db0d6d3406212844699a7359c67a818d1b21319e289939e977f144c28b8314870f144c28b8353070d1c7e71383b51c3d124e028810309251c761a994628657144c28b955a81ab03f4a318081024d005670980d500290b06325865500a2015423941d581f204da0bbc04f25b100566c980151a7607540bb8e1102b238546fc8e13097235cc5df84a921d60cac1608c671c1a1134522871d09da021c0458e0f277e3402195c4a908961c7c38e80911a350b060bb832b05820d6c6fe42c1a1d605dc7088bbf1c1e13b44d441779c2a37e470984b91ae62efc00a8d3b02c236fc6ab814b21d605dc68d871f0582127a38fc4a90896138438e936b01163402160c0151a7636fc6ab90eb267a0a1ca7680f106561a541ae8e171bbe085c1604177802a34ec70994ed01e236fc6ab8e1528be38340b08df9097235cc5df84a9012205dc38e871f08961bfc24f83a706b2383a5dfcd931c2638545df8df896f3189c368432b8656364c70a8df901862de47098bbf8972334a5bcc51514e246a441586db0a26475c535485f873a1362195cbbf1c1a37e470a80151a762de419594b929da)) (q (ReplayFast.packedGroup 6 0x22d416f867d0c02501a055c86d119222c443688b500b621b44a1807300e201d403b890b04421804439807300e201d403b9213126e208490588b301560e0487b945c9167484c410874d10e608842ed886d0486074c47248ab91564762458c05b0bca21cc2ed886d116222ec459921723b122ce4368900916321cc45f866b0bca176c01e8041242e230c1268275043e45ba439c86d10e6016c46a88b111e2175447288c9128622cc4a291a910561dd4984890091e3239446494651201237e3028b9e91ab21b44a448d3844e2cfa439c05b10e621b446988c9242a2402469c65f0cd623c245dc66b11c921ce43686cb129121b643686cb10e522e63348c1490e722e4361867d10e6236245cc82b0eea1b6c93788b900b6231446f930911f122e641586db00b6178c90b930090e724641d9887290db234c48983b310d922ce02080432cc522c62f185e51161205e33485db24aa205a3ffc3030ffd21d689890e1185121be36684d890b320bc3e596448a77010402185e70a7518562f986148fff442490190f68f3f199c921477d80b6237a01fc03f007a010c727957b1ed51da621e90c48eb7442435b82db11b91cd6024924c8e4b30fc8bc92c08e3b17fca0345518aa20eb21b1d1db0b5a0d8a383c1a11f3d18868058295204116962e78b448b2b3ce4ad88fdc8aa30db420f45279c963cc40c28f1e8837055c7ae43d1863a45ca1e6c5dd19c90d2e64b881c85d71ba45fc42a984ea19c42ed927c83971a4c002827d090d027e2e791aa80b7001413e82a880af012c3ad8fa700ae027c72c834b00b6178c2f3914d079a3e8c7e68fab047222ec45c871d0a3a3f141cb8fbc80b7015c3ad81cb0bc2016c1758fc500963e9c1a58057039617848a68fa3013e106c72c42eb80963e9c1a58057039617848a68fa3013e39643ad834d0c420bac7d58fcd1f7a08e428e88b88397011c75c875b03963f1407685a48397072c7e6871d07a1072e0e5834b013e396402b85270a523ef47d1841b870622cc11c8faa87a30d2c04f8e591176249c055886e83970d2c04f8e5900963e9c3ad914d079a3e8c7e6871d12fa249c28e81cb05d63ef21a5c09f1cb2015c0258fa70eb617ac2f285e9079a3f341a5834d03963f1438e89268697015c2f485e50bd6011c75c875b05d63ef41a58fc501da106a1a5c75b00963e9c02b85e50bd20f347e685eb013e396438e8383124d027e02b80471d72012c7d3875b26d60f0c7e2834b0bd6091c2f285e91f460f347e6871d013e25f21e6c21b06a2153c2ca434b808e0f2475c41cb869a0d2c7e283831f79027e28e805b9f7a01661a582ea80af011c75c805700f601f40258fa70eb6358c6b08059079a245c1008551013e034a02cc0471d72015c0258fa701da3f1403d875b0b7e072c100854f1f9a189c38e88d5253624544c883290ffe1a144af4057808e3ae40258fa70eb6358c6b0870707a22042004c057001a002c004800700b20a540ca805b27f51c763088faa8e0f033c0158029013a027c2a895a5065916961a6841b8786106a2c2d3cf26fa4f5a185c0dd061515a699e80052a4511262ee94868637066c0a58cd8857b246c51c4133863627f415e8a0b0c0e00144f1865d089220ac09986db0aba442492189b713f61794af14449941e1124506867d0d7e18044e84133826628145078449141a19f42b442bd826628145078449141a19f42f982bd1412159c2c242bd857a280418d89fd2622157450785f3026628142248a0d0cfa161635f8569905a1ef489c89fe8893283c3398a0713fe30ec40c90e1260e274215ec133140a0af423d89fe857b283c342831b13fa197415e8a0b2c1220b441587bd0db615a4506869b0ace282430484488ad319cc4ff8c3b140d0af65078685063627f430382bd141a19cc2d289ff140e28242128c3b11e62e7a15ec60b141e1a140998a05063600144f18849109a19742c28a09235220b441588310f7a1b6c36e869b0d3e15ac2b482bd13fe490c8909677175d161618d89fd0c0e112650786850c7e27fc942881f105a43bc8d8431b8266281418d8a010b0a283423f871d0892282c3838a088e3b04cc5028a0f0b0a283461f88310dba0c6c50083e9224227fa383c65d0b0a2834507831b14021a140998a0508fe30fc41687bd0d3615744e8863f0c0a48342a981f106324de44d1458586362804507867313fe281c3be8c3a863704cc502865d063611245048707141a19cc4ff8a0724f259fc61d89fb1416208c30285850bc61b7427783e10c4d1c1e18d8449141204cc5028a0f0cba18fc33e8c3f105a20c43de86dd0d3615744e889a324ea58d4505444982662814507800513c62124426865d0d0616945068c3f105a20ac41887bd0db61b7434f869b057a15842b489ff175e49e498084ef01ce0a4422445a5941e19cc4ff8a07235245e461d431b941e0c6c506867313fe281c61d881921c246d218dc1330dd227fa15dd311141104ce50781330d9a2832099c9ff0cfa1c1c15d89fd0266280432e93fd2cb627ec23a8c20857704cc500867d0cba47c450193fd13f6490c114d265103104ce23e8425026619f400289e30cba19145ca8a030e4a27ec921881f10320a2c87085a50d8104ce33e800513c6212442686470c7e1c7450091f1140613744d189fd222617fc417882d0ea21e943e587b50f7a) (q (ReplayFast.packedGroup 6 0x44e08986290332460441586db004a17f449d41138c52015402780a707ae06648c088310dba20b401284e5022618bc0d1805500a206ac8208f9d089a13c20d1d56d10b5044e02a804f06ee0f64303888f1136582441586db0bfa2232012c199014e443c0898025111222448fb918323521afc44c85ef07d50096012811300de0c3c18880a7221e14cc02780512432527c42881a32436129c7ff83831cc914ce02780510356486490d44a7809e01440cd844f833a3ada188c113014e0664188892287d71a3c3a34311a21e25ac02988cd0622469c4bb43118d0644ac4a04113814e0154027836d07b218243df910f0332044c4b7889b11ae2bfc4a592251056466c97888708227044c4488899089e2232089c311022625b44688947260e20ac8cd92f110d5044e8d4882b0db617f402780512432044c42d4311912625ac46689771282109c912882b233612b40b48860833325ec453804f0332008c010805102f2486a0ccc1ab10f9044e0d5921a820f16c42da83d8814f029c49c88a70226029c02a810712f624e41f4899311be262c45388a900a6013c425883f09d2222c4588efb1dca1abc29f8f08820f029c49c88a700d6013c037899b12ae129c3748113107e222c78140a7814e041c012806f03320fac44a883511120c441f1888d060642fa1f5c0a711520fac1b8853287d7066441b83eb107f0154027805117ba3efa1f5c3eb020e066402788510356222c76c48378226066241ac8a906e2029c299c06900420094037831302090fae083819907c6044a0f9c63f0c8a11ca089c04f00a2044a0ccc0a7033224d20d1c04f00a240f477c819f1f750666b108198814f14cc05388e3033220ac36d892f10ae0b849804199a60e231a053c837113e041c29988a9009e014442584e9014e044e7e1888b1dfd029e217806b00d20154036806f07d2029c47088ed2236588c0b288eb0d06517446081ab0345029e1f48055014e24a4b118925235220ac36d92cd10a1029e217806b0046179cae6911b0252029c0b2811305c206ac0cc92cc822710bc88d816507ce0fa41f5844b00aa014c022804f00a220d442d88712c4621ac41f8683018e068c75b8ee51d4606b40f98113249920de083853300d6015401188810252223442584e911660fa444d9623113246a441586db259a20da459c8811ee2046441b489f820e14cc454804f00a20f8c4258fc31dfe13a444588810cd649e49218479103222c48708c3f113d222e02a8c2c8a6714cc44588ff0fea215a299c8a90a66144c0e548b180aa014421788ae8a6713a44254107915224cc08384e90a662502457c68b08e522ae0ac81570d3d14ce2178893123622ac299911b10db008c01081788a670094027805100de248c187886d060625d4299897907ca3bfc0cf8fc29157224c02a804f00a23b646168f9c90db015402790bf1df20ed485c4107912621b4455804f00a23ae402a8efd00d601bc4a0891b115e256424f844d020d22be02a8051085e4202454c4e7115122ae02a8051033e3f041da8fc49153212c0278051111621ce7838fcb033e4142436c055009e412c76d83b52085212e02a804f18c5210e1fe924507ae4f349d7483d8bfa20068bc96088b0b06fc2c247e9831652aa153c005054d1f863f086e90e7e11ec57447e195ba2b6423f8ae08faf1fa440047898476063480840d5806a035237fc19b026d0c7e37f87890196004c18f477d867e00ec07381570dc11d9603e807b0b311d3e32f8669191119be32f866b2349176619f8347217515a60b0856885371a0423f9402852f0d842fa83b683d3174c1108267047d074e64e81d30cde176413a822305a607a498687650fae1f84898874f059e090c0c48a4283d332742ec823112aa2f94169822304ea074c33785d91042207c40c920b0e9a1d8c89890f7047e4c8c121829705360b3c1a182130312054c0f4477b829e053484e4077830a01da3adc14f026d12c63bd87e70f8e20948de84b08a77092412781c703d50e06334925529d502aea2883ac80ef00d406f942e80b700ec1c1833f24d900f602d803c80e31d3441086ba807f19ac8b8403d80e200f401f898f123a04fc01f88db123a518403840418b9e519201ec6cb007e265c01f88f5007a01043ed803f117a0b7c332891d04ea00fc46d82210bba45ba038c03f11e9010e13a9366807f00fc03880ab0b9e010c03b805b070222ac4574381807a0104124421f85ae234a03bc07700b622fa03bc8c3015604fc40c913104ea0b5c01f8043115200f402082c9043e507a021c0ab0b9e17cc02188c300e70b6c1118728808700fc03880ab0b9e17cc0208043242a099c02d88dd0eb648a4410890d0f96179ca6f853680e3197433486670a76250a01fc03f0156173c2f980711196230c02d88bf05ae1b3408e88d880e302ac2e7805b00e2234ca3282dd108501c6038803f00e6242203ac1192ad101ce055890124de206487094350d9a2462038c0ab0b9e01c201fc0ab0b9e00fc462807191f251943be403f81560e0403880770c1613ac210807300ea212c02d88bf09b200fc41e484b80b602ac1c0866900e201dc30584eb084221b446e84d9109600fe08c803e90db02ac2e7803d0082092445543818156173c464890128ca016c47240ab91aa21cc2ed886d008622c402d88bb015614cc472894f1192) (ReplayFast.packedGroup 6 0x40040cd8fc497cb40743089052968701245a14bdd9d86067c7c24b4b8076039c5a54b4580922d12543c0e5150d2d265a48f34979b264c5434aed82a22bb24c9c0e913252f2e10a820d04262e7c82f4b9b973e2e6a5dfc5190cb52e7e101942303692e6e107821720b52d2e19f91f496933cb43088f3c8243083c1498120968b01340258fa49687012c0238ea8967f012459f46218c420a44149900c967f011c7534a49842e02b220dc155083505260a9815102923e4206bca491d9a035c7344b3d967a2cfc07180dd1c712cfe73780d71dad2cf606f80e701b238fa594c19f1dd52bb60ab814b1e1d2a1e80d93511dd1292606f80d91c7527161ae84a49337173c32f8d688aa3154421049979e6a3c4c0cf8ea0923b053448e412182a60484162499381b63b5a4c8c19f1f11263e86a84ed21b126360238eb2920b08e4482498b81b6038471c4989833e3f324c3c19f1e2d25f60cf8e5892f7032c37c8ce0815b0d24a5a4007a3d6001c056478b81de1082182c5e32cf101862f48673223d00360a893bd00c21c2c006878b060925e60af84a492ef13ac35984d31c650c2e185871692eb1acc27242c388960b0a1d7c5b30b820ea2161c3b5074e0ebc161496f9ce206347ed496d9cea3f7c0c690328417001414e865a836b06d41058215040e41b2105c1b520ce082c83c41b58412085c109906a819306d48f780c892d7083ca964323889a4f449dd83228e33052438c8c5e8fdb149c0c987ec92c31a3c239495f9da23f4c0d08f9292b3062c0c68e448a4f46ec293400f84b2003a383c9570e0e066c75c49579fbe1c1c76d4013867e004a4a7d3111465252e0778b0492930b6c11185dd22ed114e2b38452928f001428a8691272d251628985e90b91250e2ee8b42928303f40bd493b838e079a0aac15502b2056c79749398b8216e41ec4937806e529a49ac0490f72032c00086d8925f0e849bf492981de0d4ca9e492786b64dc2492c42706f3198c1bc4707833a1c1a491cebd1f9e067c7bf412f825e486c0cd819f1d9124760a981571e19246e6748ac09233245c4d48aed156d245e48b8a0502d2307248bc16702ea294248ac053043602123e4c1ab25e205a4abe87c8922706540c98f3a880f03b49334403880e100c04246c7818e1b1a486c3ed07c628ba485ca6114320f9451541bd842e055c0de82c4921319b429049079d123d940c79032847b08f4482c51d11e9074e5e58b3d03a6304a29ac745141106060b78534803b0074a92818092033e340cf8eca91ff181ca1348f596522a1c47a8b4a91f30b5402148f58fea2712479c17524e5230e1bd88c291e313cc40d86ba91db001403f9523054923ae331890691cb19843c78521039e103a471c081256d23862c0961091bf11fc0d285670c5123762fc85f317351556115855491b708e46fa48d987320c3a447c0ef048a025c9ae448f829e123c900875a814f0b5c0534745885e13840a1462981ce1a7c34d88ab254514d694191ae895718a4319888e83eb46bc36186c50f8e12aa008c5e90a69003e10387450dfa0324007801103e9235e0b0953a91ab0d341e18ee68aff18048f38b6316de15fc5b648bf82b653da2c3c10f05490de624095c684330864ad041fd83fa161cae041ff86b610820bfc6910c121d1c8d38329262207fc10d81430ca610c41bc929507be0d6c076809d010a20449e08fd50bce552a0a1d311234e086c0ff83290d2218243a388bf08da58dc0a1815f06ea05fc1ef40718bb60b8c03890fa86df099ca8b42f786de0bda468c0bf0182009c98948cd806a00ec7488e810d323a32465c035007200ec01b8f471c8e0e847a148c98b9e4cecb0448c7812a05e20d3c669118e1ec40d348c7807600dc680489785ba0faa434c897130e21a43fa8a08918b0b74504473381ca0c6a01ec03d0e6505fe01e817e918700f44c448c1807a241245fc03d186122f601e92ea917700f49b948b5807a583a459c03d2b1509fe01e827e915300f483448a7807a4d7a218c03d0861204e01e881286eb00f41ba489f807a4642404c03d1011226e01e913a806700f40194085807a021244ac6b302f9224e01e85e527bd2246127822d02f1223e92084ac9117471c3844135829a04d2444c0830732543c0f1831690c319a491c431b81f20c6a0b9c5cd02e5215e33495d28de3181c378453f8b8a14fa428c6530ad10a5e1f282968617011c185446386b6118a425c5dd1a3520fe33192d48f2b197c3ca47e981ea1fa2161c3370585002611e8008906f035c5a44835850a572a3e2c00525e90a9600282a48cf3001433c40578092015a1b9c00506e51e0e00293ec8de30db4aaa46718bc651f229fc5b724d114ce2f19640853319c414c44a78cd64e62188c66127c90bbe35994b68273053c09c40af807650aa02dc5d12b1d004e1c187830de202bc003801300b50666177955a82270b74b0240a78db61dd413a93db0b460b22012c04f00aa029c1eb810703320094272837707b2181c304811312f2235c4b08aff244a20b441587b10db60c421f5c1670f890c46188866912950c469218929074a0be45de894a8227044c0cc809f0332044c053802500aa013c1eb84e506ee0f64304895d034745b4b044113814e06640128055009e0f5c272837707b218243148113230220ac36d85fd128d044e08986691281)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11d48d58e730bba2c825e2c411130642c25dcca0905ae2f145dc8be306962f3a589c2e31625278e16d82df13c52ca63118e331cd241f4b3540a98b9639dc59480a89cef197c98a4e7385ae0b6c58a4e71a7c602549db4e6fa8e2539c6444e6989d2181c8f14e659f3a4104226904c83ff3a3c0ff4b93972609f4ac4868d2b9110462088c8308fe11ec6544e5b8996131c1bb84e89cb342ac2268fb49a571dd436d89488ef734ac3bd8f9c9ca742c481884ed2159392672490509c9f104c20680849c9b0204b2e4e4b845600ca724d0d309da435a327c64f0d1a56cc9024e4781fa478a722c6b32385390e35983772b72181c262810b23c538e60ed840e92f703644bd4bc18e7e1f7c48f8bc11c72302220cc0ed083138ce30e8e329c7f17948d64e3da55230fa71dcf01211641cc0078fc4831338ec79d8e7503123f7a71dce3b1e4e06147284e3b831e060c7334e3991a62dea719c6230b9138a67c08ebf033e3f42710c35d06b2189a70cc1612ba9385e00a8343066e388270ac01500761bbc6af8049029a03e49254e139e0e06748034a7bac9a0b241118a7a903706ac40d84f0946f1fd451b481b90364b32708c5e32bc90e2e193838a883b107488c86b8961f27fc4e9894313791c9e014961c8e4309d40cb87210e4e44c44128b0e9c1f173c4694e0d8b9e45aa701c5f30be22c0a6fac33907e5311e39f87df188d37c617383370641255e3f5813701f23c6245ac4cd06fa22d2480c9011daa3e5c0d08fd692032404762819f1f0d24060ce819b1d651c1e383890112ad37863978c648dff03e437f4b3184ce2cc26e8c42f2235038e39f87df15b9004e0718012911717cc4454dc3aa8640ca20dc15108351c1e0b2870692d7054c4b5436f8ba60dba37fc14b0dfd37062e79652840b0814846493992722e7a4c9c0e5132523661a988d88717181c1c548518c9a2142008c58d002136be2fb92ce86cf198c1b3411f806e047a06ac0df01a90bae33182ea9b5b19ac8bd48fd8be223f2459c005116536960c28d0897b71aec334960a973f17042dc83da84232e7c10847d586ba1a9c25145218faa1482576caed17b518568c091850c29364e28b85150b8216e4b424d7d82ae052c7d84d79a0aa307480f4c5b8b9e316a6bbd0b3200e061c8284d059aee341479c81871e4934166bb81911a0935de7b1903103063fd26b9cf571ef618447b94d6da10a42dc30890ae9a57055c0a58fae9a4f401c7bb818320a133566958d270c2233526b4c0d901be38f26b1ce03030e35f26aac8c7191100460f180109a1f17342e988f499f32aac53e8aa112862a3262dca6513b2281410f89ee986333e47b84c159aaa41425edcbdb18b52ca616f8c308b1f02540be858f02f126264c490549503305482a42d995020b64556498b9652407a06bc98b01ad2ca65948faa98c73bc40cf8fb2852b0a54631493b927617225a5c01523ea2d2c19b8e1899f342640909064852b0a547a7828f1e7d17ee68785fa931703944c54bcd8bd6093a543ca8717992f2e06d8cf893232f2c6b1819d1321358e763819b1d6933c676e8fe103423e825a4cb4919e240c26abc18703063d9a252c06f00d6129267dc21323992f767698bdd033a066c7584923924633ec0ce819b1d5533ee76681a11f1d2f2e7cc8ed703423f622caccfb0b29113e7ff8f7103064122097cbcb025e113c90d4d55a00e066c7e54d439de6061c764428d82520a3401380b91a6935064d189a5184e2672693d0831a4e4072679cd4119e639240c98f509a83406473481951e5926264c48f0a99f305340074cf3831e064473d4cef973632da5a4cb491d0e06147fa4b49830e33e23f6ccef0fda2d2262bccf318ad34fe2d985c1074934d62d985c1075932de65b90349a57412485681931d25349e0c98e7c9a3709f41524cd98a5614b49d48cd89a0f08ac4044d0583163f72681c8a9054934069d483da852b318c14a829120ad2f9e15282a10cae0bf24c6c04913192f2e0978f8a973730545f38fab03363fb2108cb9b1796415c108907897cb2f948244cfba43e3c940c28e4e92b335cc69347ed832a39ba293c7ed0a4e256472d8f1899e7394c745818f1ecd33be0c881931c992c4604193b889eb13d467a8b1119de060c6794cf983263992678ce73031a3f72058c0b122a533964f782d71409338650682d713ed24e6a2f893899b302d405b810499af055c8ae42518b66170c1284cd5a0a63a5c0c990b4999b041405d4cc99ebe060c7f84cc5a0a642d40c88f78996f4064308902c993b16d495f4c978b625832644cc9719123ce264bd54d032606447274c89aa8a39ca62bd0351e7a065473b4aed8ada159c62b490d8c1632220a4caed0291242e305890b121a0fa45084c89a902514a638c5eb0755319e2e6866127c2500a631d05920ee0a4c7a842fd848e0bf2618c2d7165d18863108f2b1e5e0a3c7984c2d986230b47af829320c130c66168291051e3d12384c66b0e1130b682e8f5b052a424a5dfc04d0096011c77141c9aaa207245df41dd83ba00ca4c6c04d131930a619c833f1f7105260a48f0d029a3cba5a7c56d169d30861ba83d497372f2c5cd4c1d8c22412a60ad00903363f325f3c61117cd304eaa08d5497f300541248cf91b9a376411e8da4869f0d3c91a436d86da0f622ecc3390bb125ee048897a97cf) (ReplayFast.packedGroup 6 0xa944d089a7135a26c433581a286df19a43ed40a9a0a206447bb4011808602a4368801106dd10069e6809b231a32221b7ce490982130c72986b30d1a126c4c181dd16fa20ac200867322c256342ae858b0b1a160c04a836f207e0eaa200ce531a1e152a054c043002202a420086d1000a453c13e95b32b121a34a6e81df8b0614a40ef91a288030f84368867322c2157420090b303ba173c0e940a98022010c1f086d1172602a42ae84012166077468781d288031b4434686b30d5245240bc809b0aba0f840b284c10506478c18a85cb055e51c46aa8d412a2a074e4c1885903b902a63688b930d1a04449ee916101521312088c37106ee105a054d47102ca1acc261828309d20f042a98111080216dc2f693a7191204cc05489cd184e074a200d1e320fa10421ecccbb05ba2ed2141c3c509d1004602186b30da200442f486730d1a452432e4011808600441418e49098617ac1d286b318e24f34a7784e909821b449cf83d9210e491c2094283808600443688e4909820a0ca6e86b3101e0a0c1fdc0fd118d0c5635486a30cb50a0e02186d105064c5c081807f260a05e4463802903d60922141c0111c920fec02186d109d2130426186b3101e557c18a85b10da21a54729952b118e4dfc1238be707b201f414143fb8086004472484e90982130c35986d107f60924448810308250feeaaf83150da21a54729952b118e4dfc04a802d00fa01ec68181eb210e0f64141d51922921aa40ee828305ba0b845f281ab15410a0e23a8be52112184420241dda57a27d416b8a0a8023010c14185e90da219cc008858f03ba03f4a388891289a4ac20eec3710bd21acc1fd94cf098a10dc448944d012a077495743fb89d20f141fd840123c6021408181628b1f19cc2f486b311ba2244346914885070a0c2f5858f0ce303f432ec8c71121163e14185eb06e2197426084370b1e224232ec0430d660a0c36885eb06e20f8426284e9078a0f048f183fb080241f4017802d01e204240818d032606058c34682b92a4a45242c98203022202a440290b521463de46628cbb279502a632e916d0151044632e8aff022246a441586db0ce24af435c46718266029c4fa428380861acc4718671270e23741248a49192e191432c864d27ba54c415281ff05560a0ca104a4991ba238c3599317101d263eb388a6c90b321645be4981ace229a246ec0ef26fd203e2098248900b2014581855f15f920164028a6d196a06ac73248058abe203c539467180861b42327c07d2cd9152e36d91b117522c5c0538b22898f0b6c560436f93062df441787cb27ea131c1b782df16ad131e5868b1500822c82046c08f011a16ba209c68d0936104c327449b800a4e5a23ac98f20a5104e354821d2729101686690bf186210f47b8411197d2338c5d0811118810f2e3dc872c85071a3414182b88513056c52441c7829a3e6a0e2c6690cce19ac5e140a991ba1b12021c1c71c92010c05484e90bc619c40e286f081530a240e380a88513071c02185e32b9a39249e683710bc60e94aaf84e90c0e38441ec955b038b57441e540438086071c0e28d05015223445a441c58086071c05486cb0d66396c32284230cb2193414488ed081e0a946df82b9038a4534ae882008513394c58f8ce12b2619f4449866f0902201473b900305120b1c2ed8ba4815339245dc84e88087071c724804329ce02a47378c89270e03f4040807909d2130435986072abe478c9338107128e0cba054ce4909d202a47298b1f1c9213043598607112619a420240a99c9213a472484c109861acc30380a8880b001413e82a50cb603f433d91e30b964ba2054c6cb1ca6260c054907d08e9010e0e386cb1c92010c27485e509861acc303914b2abe478c07e8c892a560f64aab854b2ba2078e33c91488087071c72484e90bca1b2c72986b30c0e41f48a5955f23c6157407e8d0319c2390c337867d00864a2c89c41c783c60ffc0e383710ded071e0f18405081a104c2f183710d66533c262861d0c4a38cc322843720fa00cc11581c704a6126ca72440587fe13a20f1c3e10d66078c2028e4d1ce6533c26490b3098e1b2c1be86450c9a2604a918bc51a0a2ca2739c40509d12f162f28c9d192e204a202c1e306ee1014adc8bb909960bfc18784370c9a196432286cb178a103c31282a52c2257ca5e2c64507820f840958d050c4a56f4b08866f178a58fc8d580430fb629c2594c8931a0619a44c187db19c1224e8a289bc83c7078c726938702ca0f843598b29299e42cc36586230c3a41f44c08c891a06224c721ccbb13f126064c094449653078c27448938cde010c3ed8ce113be449450647db8cfa1204b1e4043a9d2274c4f489ff05ae010a0f1c40926fe181c1bb86b303c61f6ca6784c50c4638cc32c8437112641f4301840e8fb7078c204937f0c0e0ddc359955f16521794448907d0aaf03f468141e383c6188c72141e38c0e0ddc35981e316511046b3585c883c71014204937f28e21acc2f288910fb6390c08183c10822078c0b1952488231794204937f112200b4303907d0fb651c464481eb055608742ab86cb0cf2563433d866f2c7e4ba42088c9921b12ea616d82df175139a620793e90cb2230c2654be38b92025c3014bb98c0e0ddc2f2881288eb19bc4c180a90b92189c117855d050611d45dc8bcfaba21a4433c865a88eb)) (q (ReplayFast.packedGroup 6 0x2eaa3b9c6b7103246e40b784af095a16b431d87728f7317ac17e83a88f531b2c15e478981ba1ea49a945d78cda175a3c1c56713351dee33595fc8ef31a2433993f68e670e3c71947198e32061c0c58f3c8e333ca40c88fe0869f3fe46ab9034820f041c0b0834e8e1b32fc6cd465da952364232cc59d0d7517b63f3882522fd16c66cf8d47031e342a2c7c7bf293d163648389131cea0644728458b8aae132a2adc2170e31155e35985b50b7a0dc4a8d43d3806a084c11d83d28a9745fc9808ade8a530d44a7d8914875f005417c83ae8a47084c10a9096899318842768c2c85070a0c622848118a511d68cb8d0287a703a41e983ed21d1119e1a99290880316d42de862687a703a41098814879b499c1eb43cb8d1a126a1d6c35712290e4e8428ef504b241c2177c97707250b7e64b914a854716dc2df8626850711fc23d8c4e837b06744bd41a9833a066c757417b8d660ddc6838e3e8157261c7524011802202ac2728e30815700448ea80ab035205ec2028e008353059400a82f91a6a50f41e684130ef20a8a0bdce71079a4eda055c0110b8617042d985b905de4754274801505f202ac0bd8d3f29fe34d20bdd1d50cae190c32a864b0a26145428c8099035205ec6cd946b0d9607fc35841a9991239bc9c3870d081d05ee1418e2a8157475400a82f90c8616cc32585c30cae02ac69a8305287a1b4492786b128d2092a055d1d50cae190c3258e7101561b44927943b270d02ae73885c30b66092c0f085b90d96581c46e937f0c4e01f43d540a99cea25f4720401185be42cc00880a905be104c6bb89a9200e305448b94dd04fe0a92054c2df216602ac16f8011015229945228a51172a28e2054d0510152064c07e817b1d2902ae00880ab05be101485940ab875a0b7c00886d10d2a0f2c14383cd0156079412440aba99e06a41b885eb015631c20d4d05121663a54850819301be06f451c8a5d035228621e5c01105be104c85943ad82ca0044365873f123e1f7c6048a6305790e7e2b6878285bf00441cf83ad080a0f2c1e48b4914ca0af451c86cb05bd0f2e2029031216205647fa8ef3033a03640dd872d0df24d4c1d884e8875b13941cf83ad0022396c27493cd097e0f4c5a4881314ca291451c85cb0d0a4ce21d6c39f0022139472d84e9177219641d883cb29ba341415283ac879704bc23a83ca873f0044233839f09d20f3c20084c9080a291472c90b0873f119c00884c9073d101620282e305ba2c9a264c165020653746aa8a051386309c51c439f89d20ec427284c1112a05941e582d309361a3439f87df073d119e233924909ca4f342618c710022026caaf8179080203f45028a190bb62764a328d0313dd119e008846688eb26a416e8ab688cf059423384e5020613a4a6e81791aaa02845328a45140a2764722868516ee0eb413982a488cf139427484c108cd0f2e858903102b20f2a233c3b1112a1dec1e5841304fa126c152868d01fa05e40508e450da10f2e8188fb51de6545406c83cb0375104e67282dd05c22eb2208c1db0f89101629189c2879b0254463955f0aad0b7e16f8a60875b316c530439f98122cec16d82a285bf19a444542d385a60b7c8fd42d3975a0b6c58d42a3981243f464a428383be1204123c47b1499077e0ef8a40820b053c08240038f7224d436c86fd00064d3a0efc47f1469044617e80ef02224db2082c15b1f2104060ab814b1f5900460088101020a35dca6e90b32122401c8288f772142039407a87e905221c2c46786f3033a1e2478393cd1d29044694c93a6820b00440808d772122401c82887331f950046008817c82030044272405980b2574441940b182b2052c7e3404381be02c2008c1010022010c35981110da2077c6828b4911a20dc488d86450cb2193421a95932a461ac4476840f00f24e1408283a500524aea0efc04302221b44729810100222c7c0e982471cd22c7c1238e5b0cb219349ee924f1b7e00140ef8b92848f224c33481a3140226fc16989ea83a7282c16d89c88223040400880430d66044426584c90c8a19340e98d052a46020403c88e3083e0f141238b4883a70044021810103a60444265864d0cb21acc20788ed086a191426482a52a46020403c88e3227e107c1e282470da21ac49c283ad207e179c8a6855a83a70044021810102221bdc08884cb0c9a191436886b10aba13241f083c70506173c0e988591fea3bcc1519030850707745058a3f139227d433482750799091e1cf80b8827f04b403c951a8203010c008813f1a0a0a0c36886b302020dc488d85eb074a1914326843527ba564c9c28e688203004409f80431a0a0a0c5a486d11c920404734829d1cb613a421b824727b90406359812b025a00bc0168027020203fc040807f00f2132c18a830f0176558403081ea85071acc08884cb099219143269523010201e4471841f0bd60f14409413f8506392402186d11ca6004472d84e90cb212fc9ee855d080a31c409f8e6924ae073c4c085cf131e17cc3628859105e0fb49058a131212286a202d3dd086e392425f865905fe394c12384050bd60e944099385210d10162ae813e848f1acc734924f1c72495c1228247024e229ca1c413f83ba390c2f986c5105e20ac3e586db27ea27ec09f89e4850700440218111099610dc32c84c909d20a0c1e388130bd6238c2338127025e) (ReplayFast.packedGroup 6 0x182c11880010c32071c465811500160cfc5ee4001a6a20494138875d0f2e0d3c2ec800107f1071e30c8c1080034d4409282710ea61be48748c0b006e00ec0008e9d03562f12092c12514c6061c0c88f1a801709c487487570e760134023800b13b22d5c74f4115931a1c52071c0cd02a60db4274842f0896270c2938d0516364dac25b84d926a20dfc1d080e308d60bdc08a89351632049410986e709da3b4481590291e620ed421e9504824b40647a881831fd1045608a81250b722c32092c051085e1acca9786470cf220d4158855481c7341429384d907422c6c9a889c302a6112c0718213024a24d458c86e709da06347c98ed120520c2c4ab41259386084c0b18d050a4e0e842f1837f16364d440a9860b085e1acc1188115016e1a4c239831904e21d5c3b582bf024a157430c8c1106a2245444d88cb0c422d0c0fe8d59118a2c8a092c23116364d44109860b04e21d743cb87570ed6149c1a7815518420fe49ad8b43184e2c62071c92301c604945319018824b13b4092400f926a270c0a4800f19f230b45898294824b3fac7a940cda8e20332080c1050202071c81140cd819a049426c8b48845f165c03e83510a7d04d633c92e2819b51c43688125226a0db4095812d005a009c07f807f019a24d458b81350c0a08bc8a1413586da1acc09a418d8356257a09ac22f19c6373c27440cd825a01e403f8081025603fc016802f0da2049489a827b024a0db40958027025a01e403f80cd01ae08c40a380f113064cf430591350a7625bc12485332ba2160429883ff09d2112c09a892317ba00ec1a0818d164a148c874418d9852437c0c6413592de035c09a9511164a307c29190e9119a227209acc291226063409a821318a509ee3689607162a338c1ff832f0a7d04fe28a86b306ee4cca092c36d07f630c4368827b0bca1acc09285150c0a04fc28a86b3130604ac25a839d01fe2f3a092c5e51a02527c09283770c0e1364409412589d2194c89a8693024a4cf42394125a26a2e4c6718125010201e449e4d01a26a0dc405a8983025604b49df802f005a03fc0408b1509c20cbc9e69648962b338c274496f962a25bc0c981871cc5339630384e699c7080434982b886db0db42724cc989a61c3265fc32912c12c368a59469130923e65838a9b154e23e455e436d82fa134c5a484d302fa3414618812b025a020403c86d1004e02ec2f5802f09ce0c1470883ff28c64e14aad852b06da092c2e29150918b0f643f188c486db181c324864b08d24f341b68b0493872c344e14cb5a26a51c499e812d01021ff2638cf5f1d06063c8164c67a6922e8c91e8c4298b70fa43ed4b3196622dc2329c6450ca6193432a9592831b06340c981871ca9063672b818d1ef9164e2a7859298a756a41384c31825a04ac03c956a9297187427193a712951ff6217846f08e21a3c3fe4c29986230a47354c31830e064c72f4b1383062c4a616cf111e963a6c5e58f50961b2c340c89534985306347e8441b88360cfc0c381911e41309e60590e909da061c01d8ffa98430a8c8a58803208a1814ad04c1f86920d048544c11a8d20bf2465d4a3119634f417e4ba784262e9a605cc0b14c62ddc8744c0ba0323cc401b90e88e2b09c4874875706720cfc61487150fd63da250cc60b206e43a46c58d891c65242650c869912112f9e2e08556978b4f4c7b4463f8c7e191423847699eee1da486b493d817600ac19646e78e7e1f7c49e893f0dcd2f0e7ba818320052ee61a28339218d2ed67b781831ff9107e076841e96773e7c80f9027202e2f2c76d415582aa2cec868834321790fe630883f88a5314a42a78764975308e40eb4ba7840e3d225bbc03700763cca531ca631f9d2c6e38c8b1a8837106c82383412071106e1a2833f207505561a28b7682a7106c0aa81529743421c6804b19963240ba5cac03700723d0249ac2e1126904160ac8104962b40bc58a8ff2972700c401694f30659107e1e1841e964f2c9c6b64153a046054c0ab8f3696ef0cfc1a390c296af4f3c76f4b3b86820d248604b29806e00ec7b64b279ae606446bc4a19943240ba0bfc51502fd2c9602480471d5d2c8e1a2833f21492c8602580471dc12c6e664902c963357ac7f94b17a97e364258ac1851d092c4e7c18ec117963f9a586cf1d030e3cba531c18b1e59292610e81e69277132449d4a199ec2063c742400f9da23e4c809800f20311c6638c818703223c8a38ccfd903163cd21a7c719069d276602680471dd91b9e1a286e693873fbc7ac81832041263e74d81831d81261e096812b267a465220fc34d083d24ee7b0829320c514ee2f5853a8d0f4fe410e85e7127515562aa803287a31a1c1e84983a8e204ac21b911a9303085ca7b497d8cfa25ee32f8c16926b0b7458946598cfa305a216c42d250e206432c47f385c20b745aa46598cb21fca2e6c5cd0a41247e2f582ef049d244ea89818703263972484ce7f27364082483c403184123b632f91708c7b0b841718b188b3f208c33592710b3e18f2471c79707ed09062e9826704420902453c56d18cd2246aab83d68d37197c34d48598cfa1a1460d48338cd2197c6084825901e30fa08cc2750231205693f883e901f20ac36d932a900b20ac36d93ea8fd32c940f28c1e8dd749fcab4411982321baa3f3c6690cce302a3edc2e105ba2e9a3dfc2e105ba))) (q (q (ReplayFast.packedGroup 6 0x11da24cc19f0375078e06d8d12820f000c185827b219238046cd81911a89000e1fb80032a4e11dc1fb86cd020e000ca93813902c204b424c8621002a0be432b85b30a32103c871807b03c64b6a27ad527027111de6b28d9a820f195c3218655020e192c1fb80032a4e0a0436684d31c61041e1fb800308ee005417c85c10b660ea436684d9020e09ac49c84e888ef0fdc00194dd0a7e145428b968118fa1bbc0b0801505f2188490786cd0d2a00ec30182872a4e44cc73c82310836153437190e90ede371c16294ba883737346b581871b11000e1fb864b0caa145428b841b00061264185827b092611dc19693cd1271000e20d85b107ee106c6c985150a2e5a04310936b09ea124c63e853f0dde005417c920f1b3e389c6f58e1f1c6e34946b083b5042e067c00144f58836367c6bf8d4688371b3400a82f90cae13d413d82a52ace34fc738841a89eb005417c85c10b660bdc27a83a92959188e36695668c431abc1fb4603a67a0fda2aad52b1271095616e87e723ae095229bc26d08c5148e6c28d9119ea08f46d04489804a50f2107c6ef002a145428b8e2b1b3635ec6da8de71abe0d0410793a501f2066c38b8e1527a2112caab8e1c87ef37f424483f6880344d4865438d873a0e321fbc3f71c620c2c20083f70d9a192c32a85150a2e190c42f849308e210c4aab86b088631954325849308e2524c2dc85c107aa50fc9b582ff18d910061fb86cd0c96195432b8643050233221fbcdfd07ee0bdc386849308025124231440187ee0bdc386801505f202542e08ccd0c96190c35886cb1fc90fde366956704f50cc60ad81591b190c9e0e18dc885ff1c7c69242bf809601246a7427b8cba52a46b3818b1a5904e6a5f8cd2820f15546cd40cb801600046df8d1a8133040c46340598e7e1f7c6474025804601ac093400b8196002c359800f89a60412005c0010016134c0e5800b004a000426c85e309a612dc42f84e9001e181c5f187c4801f181c1d087b90f89002e012805901963414000800b09ce339400785e31b9e0ffc19382450f89003e2c788d1160a179494b802900fa01ec03c80ef2a4210c40938627197e00bcaae85968017374417f842f0132527caae84cb0016003c461840100fa01ec3478596820b358c6ce405989d2163c02c40cb804a0254000923102fa05e401181cb00b1009601286211692000400284d90bc6134c1b880cb07521acc3e2829d020a4b8c9b182a30a4504160128b49000213642f184d306e2032c1d484c90f8a1acc4a384e926c62f42065c0010c1600941fb86211692132426986b309b20e5487f896f07ea041439981070196082a083c7c50001032e3598213050e072c1598947057e13a419887670eda0ec41e38b450df21d6406b827129c208c45ee8603010e032c75881391ded0096918862101fa225413d800102fa072c07e8179013600940088537020e13a2310c5272ace32222ecc5d9092636fc386432f8b7216cc19745d99b7e0bda2c5c06f00da1eaa2aacda51af514fe29f8d8d029a353229fc14b02ae354229dc9470b310c9e002802509ce339429d809722820c9c4544099885e026229dc4e719ca1bc4adf4099a236026229bc53106d914ce38b875a8a4714cc2f1852286db25d41b6453389aa373c27345318b7e17142db8e4684df084c1379157057d0cbe22e832e8a47072c1b644c9896a134a20dc01505f2539ca7f8d3e87f3020403f859887ef244ca8843f5985258ca1b6c4e5238213a2197ce2112f10686714832f1d9e06847c8432f833a066c756430ba94233d46c881951a590bdea258d9a852b0b841718a7c84f7187431191e2805300a40108027045a22f2129c34d026907f629384b91911079e4c78ed083c702dc26c41c79f06067c7604135873a511208ac3370682386a066c2e105ba2a82007c6b323aa155c37b84cb0c0e2c142f195c310264a62000c0cd06da003c25c8c8906da000400788c7004612e42708059893a0042007c0cd0a4e1b441b680010d66181c00783ff08122c1432a800a801f033468280010c0e182c1b6837709c20ec406686b3001e0f2449a8a871386049458d865d042601641bf83a11c221a1c24e8b9502a62c8c9508b2105622c9202cc65d13860f2430580bf018256fc014802700f21e4c30f85e103da051458c834f172a2c9414492070c41003e000836d09c20334303914b06ee1acc60882310c160ec44e181251636261410980e9279a09c4b2487570eba1dac3cb800f06fe0e841fa849d08362c8a007c125163603a44e182130c162c1402c879302a60afc007841316460fda007c621138624ec2648187051e3f8a000c6d106da000425c80cd19120db400084b9098613a4007892929fe18743128623118e040c01186b30d260454122888f12964b0ca144115930a14dc0f140e3848a2514155400f918e04240718103005a003c08a8252801f231c08480e3020600b4007937f022b01ec67140e3aba204d2007c5e5118e040c08480950d6602dc1d2869305f200548a486790572336461040018da203340078000801703bc42f800a801f149c42f8d04801747542c5400189d2038c22d92c32a42117422580cd06da1acc2938d0516364dac25b84d926a2178c000893501721974014809703ce18145e08201031a003a000c9c3024a084c682852707420dfc4c693510292) (ReplayFast.packedGroup 6 0x2d405b889f024654941af8333279a5472086c6550c9611c432b86430502145428b83c90bf62e7c199943f150a269c5728ab305c605bc6b8400d8c96195432b8643021a124c27c828109ae0dfc249827b09ea000c00a82f90b72195c2d986430c060a946a58627042251547178da11a9200346c1410d8caa192c08684f908e2025437783f709ea13ac00a803b05f216e42e086570ca2144c28a85190c86352c1528211036607ac1558083057e48bc37283d51b3e351c5a58731037606449b58c128367005417c8657054a190c10885b30b72189c37780030076192c2e186510a2a200c69c807d17b248bc7058da11a9231f40c88b4a82ef000c28985151655043632586550cae145428b827b021a05dc2fd84f908e22e7c19985b0823f195432586570c8606ca071ce07002a144c71b8d0b047a36da012c0151b561474705401389fa38c2001c013002a0be432b811f004a34fc69a835901de000c152840f02c2438a001c5130a32000c07194b103d9038e012801505f2047c69a80030026058469f80ef0b66192c2e1865104960a32001c0251b360094009801505f2190c357821101f61b2c11c8002804b047c00985c30cae16cc012839d049e038c15295030a020d640b0849f288e53b2071c013267a1b2c28c85c30b66047c012839d049e144c0f68d39002a0be432180130d5e0844246800380060054289832713e20c044f440258b6616e400980e30cae1abc3138503054a36fca93828700061a5432a85130a2a1514a2f8c7d004a29bc5348a3f0cd21182012c02506b6153410b8dd881c7047c1d786030026000c00a82f90b72170432885130b66145428c86430d5e189c9078211071a07b4071933d064e0f4c5378a69038a11862ea91ab01850f4e00a82f900261abc90786030d2a00ec6e380251a62012c8f9438d802a0be432180130d5e084490785b30b72189c301811f0b86092c1c68d39064d0e3661883ae86b7005417c920f0c0600ec6e38cd700490c9e0018695002a00eca2788451bda335c6d041ef802a00ec193411f90de004c3668657023e07bc99e840f0d960d642e185130b6614649d0878b00f633aa0f7c0130d5e195c15286cb03dd08e67008de7052235120f7c3590a264e843c5807b101607bc11c8e00864f366c66b8de6823f16cc2dc80130d5e189c4378003023d08e600a85131c6a36d411e8d08846f43a4107c237047633da0aec151029634a2090c01505f2144c0268cdd10c9047e73080150a2628fc5348303143d01de41588310db61b7427795da804b378c6e486111bd9004e03b80131bfa1b34001801505f217042d9811f270e009403f943d08c60ea4310411f80ee37f4009853700ee004c366801505f217042d98489090501de0098dfd0d9a005417c85c30cae16cc03b82a528d2047ca36846308c20d6c03d95290aa1047e6fe8657054a51a469c855d0006170c2d9811f07c211841c6824b002a0be4289851513e227cc4f489f5136a19b45ef8c5d1a1e17c411c8520823f004c03b8623292501de6fe86cd0006195c15294691a7227ba009c0030d9a37f4009807708c6086c10e8461023e005417c85b300f60d6c2a8807f1cf237f403b8463043a004c0018695002a38ac6f38db51a8a10f4090411f8462379c6bd820f1b6a37146df85851a8901de00986cd0006005417c86b08027004c03b86571bfa118c10e840f043644d49b44107ace2297203bc4f50b86195c00983311bfa000c28985b30a32047c2b9815d049e191c320840f038601dc6cb8d8d0ac636144ca8d89115a0f4a03bc4f529a601dc89a810682bb195c0098dfd0a2614640ae8641081e30c20aec11f0c06004c6fe80030b8616cc1259469043a0a1c0ae824d849a36341098d88849b534c6df831b020d07fe10482071b91057630184f5066237f40018695002a00ec0598d8d058a1db48e590a70096361a059c4f5002a00eca69942f020e00f40ae80930166226c306853f23d9047e36680030a26145452e8a5f2502030a083cd5b09da357206ac5130a2a27c494089f280270cc46fe86cd0006005417c85c30cae144c2d98515054a51a469c801308c611841c6820303fe092c1bf86f7136a27c44f488450aea0c0406a8c5c802737f432b82a528d2004c27a8dfd0cae0a94a348d390d9a170c2d986030496070c083824d11d20c9a083cd991a5a359c083811e849b180c00186f1291e534c1bf80f5119e4cbc0ce860c823f239c08f40138cae0a9c1988003002a170c2d98603049a070c38a86470cba365c08380128cbb000c00a82f90de2523ca69865d28fe0e0c9eb8dd30e161bcc46d47158c06005417c85c10b660ea427a86cd0a260c9c49f88b712e624843ff88e8801b10f400646f78cae0a9c08394408de3070c27a80030d2a0054a4794d30cba003421e8de527ae4f244b545239b0a1fe44ca88f484a3094400a85130a451ac669f8621a8da188232ecdb309da36c2329c0150a2633fc6d589051c15191ea6c8cf48c43005428995f5147118366898d1f09da3482301c0fb0c19045608a80148b6350fc4d34491899e526a193c3f700061a5400a803b239647d43dd8d99020e12420e1c327038608346d343318662368c6cc453f809a011c68e44f5802a0cfc1a08e2287ef531ca644107802a0be461b400387ee041c27a810700060fdc366885f2a4e)) (q (ReplayFast.packedGroup 6 0x4c04180090006001c961803d1c6a54846cd801d001b0034a9380768107001c009800900064b0c01e8e350a2a144c00a834305f2192c32a86510c86328464d8cc10aca0724143800312a2001c6cd80fb03dd00f60018414803b144c28a8a3c8027005417c8007003a34d41bf800900061454289801300b251b46cd8e2b01f60564718832b1c3a00f423d843d0dd23514a1e8077000636fc2718a4c80ef001c6b2403d800e005405782151bad0076009803d003901761818a6a807b001c00480030a2a144c009805928da38ac718832b002a192c32a803d08f610f437483031a8a57a4659403d802a001c00480030a2a144c009805928da366c7158e3106563874173804d02b203ec1a1803b1bae085403387870f020c2401e844b26361584190403d8026001c00480030a2a144c02c946d1c5638c41958c7b1bbe11fc2ec8a40803b001c00480030a2a144c02c946d1b3638ac718832b1c3a013407d80150686192c32a801d050610f437484731bae351410a9135050e07ba009c013000e38d2009c0070006005417c801300ba34fa009c00300ba0024001800728da311c27a85150a26145c6cd8e2b1c4a03ec0ac80132aae47142258dc503fe1b9a009c007002a0024001873f0fbe366c71581591c3a0e0c684864b0caa004c63c848b08e61edc24987910df235ec0dc8df907624dac69140138012000c39f87df000e00542898c8d070634243308ddf092647549048c848013001c0098008803b000c2898515290900263678008801b001c386937f05ed00260038d9b1c5603ec006801d000e000c28a85130b2238d40049454803b001c00185150a26164471a80150076170432a851723aa4394886826b28e20ccc29f8de7050e0a22006c0030a2a144c2c88007002a38ac71a8d45087a0092004c0071c02366c23b819312823422003c00700120034001858b00aa014432586550a2614545ce84a5287e25944ad895d0ac238da006c03d000e008400e93bf001900f600380030a26145443b886710d600f432f91d70cfe158423c940e801b001c035806900da01bc0068138807b0b04001858b00aa0144289851510ba21dc433886b0ac22f8200ec003000e162c2dc85b30c4e002400186d0801b12e400e40098a0a16e4003804f0b82015427c83df0caa192c5ce80030b16014428985150a0650fc4b2895b12ba24c42b08958800f001c004800d0006029428c85b3002a0be404985c3049e4b6c04194b90a2607b41438203229a00f42698331091a170432a84cd04d6345400a803b1c6e37ac0568e2c8013024c2e185b3049e029401e80e2800f005401d85c30a2616cc0528093049e0c2c24680b501aa2fe4329820f11ea00241a1811b00ee14743058cf71a5e09c40a88755000e3562004c20f002a36e46a48d0d268208340048151126e0c048674093814a003400185b90b66024c5bc40a58006017405283af001a1362052c00300ba00f400686550a261454052821d0b2e0d741a884310a890296052803d001a192c32a85c30cae190ca94828109a5029600182328127003442f40778006144c28a88f51a662d3c5a6403d80ee003400185b90b6600f4a5c8e210da100f603b800d000616e428985b301661b44198860b0c4e0cac08a810701261c1424680db229a559c2e085c326d200f49c880a481b7005401d8513038604845fc82370ca5024e2d985b90c4e182c00a803b05f217042e18231276e092c9df943d012614fc08f810d1b12344c06d8a18823f145410195a11b75043607d8015007635643728dcd1b9235ac68b873127a9041e2d985b90166000c00686d10c4e0cac08a860b066201dc08387052ace04e2083c015007608c49db93bf287a024c20d853f0a9a43a46ac81e281ab170c2d9824b002a0be42898522816701dc00680030cae144c28c805d09ea180c19880d501661904207840081670cc430185130aba00349db8985287a073c10e8107049a144c00185150b2e0d44118860309ea16443058015007602cca598d8881ab000c28a85130b22182c00a803b0cae1464000840f0c820874118859728520d4420d80d5009a43a410994bb1b1903566ba8d948187282416d89c6816b195c2898519054a07b203bc0b528be035470b8479001a000c00a82f90b72195c28985b30a32190c15286d104223884313832f18fa01dc0f681eb276e2c441ce813509c2135203bc6ef0b6616e431383e10c16000c00a803b0b86195c28982a704960004382807704a22fe40ae9259260e030a06ac003016a0d743d5821b001a14542898591065e4da205ac0b5001a000c2dc85c30cae144c2d985192ace09ec15280c30da203543138d3910be093c0f640b58006017400686570a261454ab3827b057a15cc15294692a12338469c89e90cee27ca006c5050a060032012c0030a26145455d8176801b00346df80b4801b003432586550a2a145c27c8471016a04341358b9f066650fc01282ff144d009627c80b5001a4edc0868d4b0a2e145432a864b08e209ac5cf8333287e16e428985b30c4e339c32b8025081e18f2086c4f9075e047a05ac4f9001a352c18580030b7216cc31394551c6d00961d78003002a0be4289851512fe00947058aed18b100360068dbf001a50f427c810d0b8616cc12594c103c213e432a864b08e250f400a82f90b72145428b8d4b023e) (q (ReplayFast.packedGroup 6 0x47e1718b5281b750d452740c98be6471c8bf40ab8cfe0322050c0fd2661015e0b4891a807f02ac79d402589ae028402b86cd004a287c53b8003135a28fc130810f24de207c40c87b121c255a406d8a4b0396033a012c003007e1b3402b80a11b7e043c01284d709f229e45118a43136203549d880cf1042207c53680050f3a1ec429c9569053a293c24392e308de19ec6398a73063259d201fc0030142015c36684d709f2048406a80d3103200fc526405781420094366805709ae13e41308dbf021a048c07e9683023d048e3838a81279a25bc34c83f4819f36fc096812b28e201e40138437101a033c383410d800609840878adf158e49bc40f87b12ad2048457340c98be2585a02bc003014213e426b812100ae009405086cd09f236fc08781550246032407e938728e201e40a3828726fe5a0c7778989167a046c10b869913320432091cacb16122bac57186eb24dd047e777811f1311015e00180a109f2135c02b8121839632d202bc6cd004a028427c805701f5047e34c811ba56a413a064cb9b1af1015e6df85cf00ae032467740579b7e055407e938728e201e40a3828726fe5a0c7778989167a085c02b810d119a53da086c2c50eda472c4a68963034e24aa07dc059181a02be8bf811b22e1028668d86cd014202bc1308a77143e4b2433e80e3a5ce490a06dc4dd187e28ba057c0a10b9e02bc4fc89e128ca283a057c6cd014202bc069c0d501a3578440c40af93ee283402089de8143346c36680a1004a13e4052c261015e0774052810d16320d3c34c89c2814b242462b40a1804a13e4593409396121e54581408398ea2c22016cc71005a315a03bccf318ae18443f68c70807f4384b04403d8ada59c2016c61119e5009626b80250d9a13e401e802d0aba024c27c84d70d6601dc01f80d1000600142ae8dbf09ae1acc13f808306ee02944064083812601cc04180fb222500f66df842f08e211bc34783510b3209b43fe402d804a1b3427c84d70d6600b4050803d01a312ec9c3807f010214ea064c5f305ba20cc064403d800600b40028dbf0d6609fc01e83772c7602963269523010201fc2cc8609014a0f5201ec02d1b7e157401e80e30e0e0344093802701a500f600180051b7e1574359803d023e036a01ec003000a36fc359803d023f1c1c08f864d2a46034603c80d0823f1c1c266837d01a5046e16e883282333fdcada81851d1100f600180050aba1acc08c864d2a4655dc958803c823315742668c9d007b01642f986bf10561b6c01e82e305b249bc541402d9b7e04b4095947100f200b40138437101220349158707015d00f606d85f30d7e20ac01e86db26562b22050c8d12562193cabb84908107289c5188a2506962842012c08309ae009426d86cd0006135c217811902361acc34981cb08e2000c04c831902ca1574050952f0bde152464b8133023e27e451182a91485047e3f18007138d0466001842f099a0df41bd85c722161acc3498835116a2304a048033023214b41a881cd0659046e236846f0d1e0fe484a4107a30e5602041c6cd09ae009426d800309ae10bc359869308e20abca9780830232149429685bf0b7a092c08384cc823319e49718590822b02642c6408380061acca9786790a4a028429380832b7d009668d802481f720ac36d80d5a2e219a432f8a40804b15743668025012601dc01fc5f300e600fc35f409384c2287c51f834b149501ce33e90ec804b1b3427c8d1b004a02bc03981dd021a1632039c4d70976059406a83d9021a33cc638860f01f62cc439386b3192e0924050809306e6370c348807324b90436a9580991b85041ea73858c81ab16342f9952b0132262c6e180d5132e064482540fba68e319c91e877716fe2d6c08c8b8481c72c245658aeb06962b8a06dc26115ce2b7c1a58ac680b319f43428ae8804b135c293952b00b20ddc40683db121e10d42df802480b3149ca9584d7163602bc38382b1056a054c0928a87174e016426680832b9d016600181250a4e54ac38382b505621acc32280592a622efc040807f00f21664060934d046217bc06d83d91646038c4a9892d034e259a071c39324bd036e33780d504c2077433e8b2316520e4c945923e81ab19bc30780c9a2e20b2c40c8859180502d656583e515ad02be05780b395562a7c2538ac0815f02b432f867d182e23e2056cabf15c20ecc54e40a58a520ae2050c0032a5e040c33c852523c5024e00185910eca17a493391e30206370a041c0030d6613342da85c706f60df42ab824b1176193c296865a80ef29e45278a230696290a039c0030d664524aaf81790142026c4878024807f20ac36d9171007e19a44f4405d8be617fc517405986a22eea01ec82b0db64c62012c13f112100760a58498802b460c8fb918080270364064400d8be615fa004c33b0645001e2ee8072800751640038d9b01f6004c0048003002a0be424e95212586112c00e805d010a0d6469f8009000614542898007258600f471a80591c4a0054012800d143a0c0c1f18383145a1554684405d802a001c01e8e35068600ec0a3816102be35146f38d5f01e6085c39a4025801a000c00a851300ba2882006c00300125484003800d1b35007600380130012000c961803d1c6a366c07d801505f2145428b8025003a0dfc69f8e4f081a0c140a3832d1bce387410b80ae803b) (ReplayFast.packedGroup 6 0x19f4aee42bd873e50d215dc0250a110aae16e86bd04461a8416787c705f50aa65628bf1142a1fd462a42a785ae21d405388191056440a14fc29f13ae27844e888f3133d0a7e14f89d105b626cc16b89cf13c24fc49bd81cb13b627542ea868525d10a7e14f89e110ea274214fc819282d093e12789d513c227449f886cf13ba5824445882f05b60b5c90589b3139e1f149bd81cf13b646642b69400849f2784a09829f13ae093c4e9429f93a24fc40e589cf05ae2784367888b13b90a762608206851b34ec41b428b8bea1fba039c073149e1a0453c4283845a392a0cecf3b1d4a0674793428181ba0ed418f427f8cbe504202bcce9141e015c612427b89ee0092138c6692c261502136d6390c624602135c609252a5014194897108660dd212ac1750cd209d416b86b7070220642d695f684a30a2c40f424f8be659f2126c55d0ace0aea125c5d10bbe272211ecbef17fa11f45f840258a0a009211cd5e10fed00a65268a21148219d45184003800600a211bc00306d908ce00185308017000c00540cb8006032a108c0030d0d083e001891e82f7000c0bd420d80060bba105c0030415081e00183ca8407000c18a41ff8006126a088c003022107be001953083db000c17e41e3800621420e5c0030395073600185688393000c46041c58006121a0e1c0032b2506e6001907c812f000c04b41b380060efa0b6c003229105ae00186ac82bb000c14f415580064e9a0a9c0031021036e001915081a7000c2e440af8006196a049c5cf2c8900960128093015e133c52d86cd0d9e29640698a56815f024c01286cd02a613e406d8427015e4c2c94f8a0c81b71b3c0a984eb01b626c20a9ca4314821b3c0698a3e81b7109c334837f10f221ec53c8a770b9e45c4410881f10321e743e587b10f6a1ef48dc90e1242228cc06d92df18e629cc1b385f12b3e31dca8f816d0c25036e06d847d08a2477c0cd904e815f26c494f89ae814b1ef42e786690be2547c3ca8c772b2e159c103804b090a05ac30940938d9a024c01284cf02aa0294367874f015e2bcca1a8af0815f20ac36d8152814b1b3c01280930d9a0554052815d10561b6c057826125924cac53a82dd03ba0954b128b2c82d703a445f40a5804a029404986cd02aa13ac22581b325c205ac33e8683160105ae8f881b90dbe1f4c0c3818b02d6413c8258f3b068a520c6df8f9e837346a48c08c9e8367137c0ae882b0db62f2456f88ed15c105760ae85cf286a467456a415d84c230fc56941558d9a024c01284cf0d9e05743a786cf02ba054c40c90e1260e2e1ca1a8b8882a7475c53a86b905ba1efc3f487c4823f218433485a30b520b2a049c0250d9a046426786cf02aa20648988093023e2bd2049c0250d9a1b3c0528153012604640aa881923722b8c9088ad6834f0b743b9409382321b3c0aa881f0f7a1ec441087cb06fe13ac1d892e1114222945848ae3160e2c0c6498e030126109c2e78c772a3e184c1b3816d840e12140b6415382321b3c0aa8819237205a4977815282ab29d48b886b5259a2d44688962517d1054e08c837f09d6254c4aa8ca9194e173c8b88821103e20643e587bd237250dc63592e1194617c42b38c770f2a565ca8f8613068a056c104816c823f309444b8b8a814b009436684f9099e1b3c052811f0e9e054c5788af315b62b9402c917108fa207c3d887bd107e01d440e940305f22a8c2ae92dd15dd054e0a98261190e32ac23e817d1846059c80241538e9e055208fc15d023e054a0aec13f01f60982052c119014a322c6578cd1199e11f43409171103e1ec43de883f00ea2074a0182f917aa157496e8cc6814b04640528b0915d62b8c583929d22e215b440f8afd0f621ef42f380752b5e001455540a582d202941308ca7197a11f40be9004814b04648b88819237202920aad17110324384a1a96091959054e130890315cd047e07d805923e22b644818ae08233197c3348ca881f705a470640a582d24bbc8ef8c82804b009426b953f0232009405284d701f654fc17c86cd09f21b3c03980ad021a2064870811f00e60ddc1ea85ef0d7d047e02e86bf105e20ac8c586db023e02b48d8411f942628fc02d8a2481f754fc07d8a4f0233136c0bb40fb948619a451182f90d9a03ec53c410d8d6a035496440fbabe220fa056c5cf0bb6287a052c0252a7e135c27c817709f21b3c012953f09ae1b3405282f9023e02b432f80fb021a207c40c87b121c204641eb81532a5612ec2934119987e0462086d17124862b1a07dc6cf01f604320a9d53f101a557caf783cc823f2b2c5848ae315d620549374119959a20fc56740c1816a2c1a052c6cf004a13e4366811909ae54fc0a9815502ee047c17686b30a4e03049bd815d0a5602920aec0032a5e453caac80a482ab557c187807d26fe16320a9c4d702aa1acca9f815d02a605de349940882bb135c0aa82ed0a562c9a0a9c003023e054c3269291010254c20aad55f061e01f41ab937f00ed054e001952f023f1c1ca958526823336fc26b81530e0e033c176952b04fe046492b82e305ba2cdc08f8e77165d054eaaf938701020c3a09cc2e302710306a7380c082a3278c4db82d71369051e2f08626827f19f432f90f3292d0306a9580bf01821c1c01380790289009636780248247048c584413985ba29fa091cae308fa2baa090c27d0571))))) (q (q (q (ReplayFast.packedGroup 6 0x2dc42f9827b0cfa197c8f88b6527fa136c2178b5d24de208440f88190f3a1ef487091130d262d7c2298534854b0a943678b6685774b4c58542a596e209ec33e82a516ca47c45b042a584f619f415d882d10561ef436d8b6104f6197c61d913926024b5c5b4855d16164b4c15242bb84f630fc5af874518790aae402960884f709ec5b042a58fe60a7a13dcb7104f62db4141c5f30b9e471c8d8427b8d962dba006c00d0d8909b65ba85fc849f062c819423f963a4c1a0efc8eb0d3e19944f4417b85fa05ec0ef416d82da231a0f9c63f078207ca106c27d000a5374aa381ee8047008c81341418d2607fa029cc5116e62fbc11380530be6173c11f872880a731343678c4d0d962b0c0298c5117de0a9c479820c80a70bb46278c4518a2197c0298c4b0cfe17e40a0856118922fbc32f82a708922edc9bd8b3280a7014c5b98c51176e4c1c41586db259a284a029cc4d00a62b0c5f78c510396027c883823f85ba284a029cc4518a21b2c627823f0d661a043028947086e10d45f786c310561dd436d894916661f14037960700a607b211fc09f188a1b2c627865f282a3142106cbb70396027a0bfc2db044608fa04fcc8b013e301a0a0c1a5268a46a206ac32909be02b40a0846e813f28dc56d405d84da027c12786cf092a02b402e8261141a28c42e794650646072c8ce8a5880bb05fc367809f015a09b402e820d08f2035433e91f11406295c6d6943113da4dec52940d584da19f4367849502fe112c361882b0db649bc06a95a284db027c12786cf015a05fc5078a770b9e092c0e5946513f1092e519885714b5083604f80ad02fe08341258a0f1466288c4e695ff27fa2064afd8a5a8497093c367824b1416250c4e4424b892a027c36780ad041a05fc334824b049e1a3c2e7826d02a2072c68d81cd10ae4c1c2dd89c105fe20ba136c8d3117209ec4fd424b80ba28bc51889bb13fa173c33e9486841b1b3c24a809f015a05fc937881921c208345178a33286a28c2106c17f24de20843e586cf041a29dc4e68969053d08361b0817f24de206487088210d9e092c24a8c3f04c22834136829e815b137c0a1409f8d9e12540568a7102fe12543348261013e29e2056c17f0cc60834537867f14ee0a0c05691aa850729dc9fe91f114ad083623c820d18ee282213dd3fd140508360bf820d14e619f413d91f114a909ee53981cb13e60b5c15f420d88f231da0bfca43092a29040bf89bd0d9e28fc8a282be82ff12545208479264e197ca18817f057e28ec2ae92d313d20b5c4ff41438652050a0f3c5bf0b6e054e0768152831b063440c90e113624c1c14f41c989f214142818128831b063498089a4831b06344d082d7134506360c6937b133a0b6c4d1418d935617548d889a482f315b4959400b80160c9a001c00b000504a600582ba810b002c13d406f80160a0a012c00b004901b600584748023002c008406b8016230a034c00b0391015600588ba80a7002c459405180162022019c00b0065013e0058084808b08340aa8e4880470c0484d400b801601b2010c16f0555002e010818d00161b42010c06b00aa008c0108179008a049c2934045809e0144011802102f2248c011802102f201440358069031a013c0f3954f17ba00ec1a5800b00de4ed44c883390d2a01144c98053034204a448e916283cf013c0288023004205e4097418d831a008427c802302f201540358023024e34120c6c051009e21b43834121839a0a92005c86d00aa013c028812100da1c1c367800a80db01ac034806d00de228c443887f00aa0ecc4464121866601540358069009e0144036806f00a6048438388a31132221c44080cd0319048602a806b004604a40108d050a4e4efc58d806f00d201b4364858f009e139c27488b10ab20b740f3812111462264440818d8fba21fa090c055009e01441a5818d076a24ca029c05300a21a34090405590fa015443885f30d8a20ac36d85fd10b5015602a8053069a0cc4435434d90fa46a441586db0eea4a04433884f1292029c41d937b108d0d2e02a804f00a22402199c05500a60cc6302934c865f1774469829e865b488c35d42f78bb659848d8426b9b821f5c14b421b8bea591a0bfc67d27fe50d20a1d311234e086c34786090e8e4cd40a1817f0866125c4834141a622469c10d82f70282100c135422b8bd608ac069432b8abe175a164c22305b617b41644327800a08b414180db1a05091e2ae959482f71ba412340038bca1acc001817a85df17fc06382ee86472fac4fb8aa90fea2eca18fc34d27650c6e7db819b206506763838dbf0339064e7ef8ff70322064c7938e671b7e4f343834315953226a455b82dd062a173c4698af8862b0bf43658af68607157423c92d0833314bc0cc820a804f4efc181802729e5052e0a59354861f13aca78430b878249ea182d38500624b12050c4b901410c0e9df8705276a04d42f28002860313b484f42ff8442099c6d742d1a00e13fc7ff418182de06048d786330c761f1c9c185ad0b4e0b420a8c93502a10bf639f87df05d90bee1ac938a847f17749299477047d0bde028922685db0bb460442ef87761e9460042ed85da324456e8c9516fa20ac3ba8b7b112e28e2176ca3905ba1b2c5e041c58d160712173c5d12b010b6606c80e707750b2e2f88782858b0c6c25042c1a63a587c41642bf8cbe) (ReplayFast.packedGroup 6 0x37cc1a18e0901d637dc1c780df00be34dc0ec804b1aa603cc0498ced18ca233c021872f050e0a4c11881fb1b52084468c861b083d04d606f80eb1bee012c6a9805f1a6e03cc01d81bb066e37cc46a8d1903f63782072c05f1a6e03ac6fb81d906b200ec04990c9073a04d46b783b101ca06ec19b8df311aa06f468c41bb83b2012c6a98049012633ec6e540eb8076012c6a98049012614342858ddb1b1e039c07586950d5e382410b83dc81d7021c287850b067e0c1c1bf8dff070633f46c78ddb0076012c6a98049012606ec6b7937f1b9603aca908085042613ac6e1942483770cfc02f8d371b1e039c0258d53030606ec187849c8377012c6a9819b0a1e143422583f31be6116c702405f80be376a032c57d0d2a0bea02fc05f1c12085c6c7850b0a1e021c1a1830706fe058401d804b1aa6012467685112a4e049c0e68d6f01e201946fb83830efa33f436a952b01223462032c3590a0e318424f405f82c233b402f8df7039a1a9c17d405f80ca37cc285850f010e017c183837f02c2012c6a98ced070633f49c38d8f1ade54ac0e6819b1a320b0c3ea406582c233b49c781cc80bf019402f833f066e37dc6f98d8f0063012c6a9803101a3066c0cf8d6f1a324924702403186ba024c0188d1901da0f0c03087410e5a06ec2758926806305846e5835d0096354c01889151bb62f2c6de40318a2214340778cfd006236f412c828d03ed00c62a7803108121abc3b240878076012c6a9878d0f0a1d2437c8d8f01a20cd40328341067e0d0c19b8dfb1bee38246f98dcb010e34dc03080ed01de346467e819f106e54cc12c83b11b7a00c69b080310b25021e388804b1aa60124288850f01e6087c369819f010e4dd468c40618a2214340b0891500c1087e0258c5f1aa5019e02580671aa503460258d5300761e046c780678092024c6ed80e501a2019a0fcc44d1be103960728dca83b3063c0c18cfd1ade43246ff404b856236f40258dfb0a2214346ed820903f21d0c3af8dbf1a6e07646f78173868205ca0eccddb056236f410485110a1a07e43a1804b1bf61d2c3d6821f1c1236fc69b8d1b0e7207641828da883b31444285829303b106661ab87c503320874297868d0e1d087e286850b0d32085c1a4857c82e7143c285843d0611055e1ca8dfe8097012c07acddb01a3084c6e5404b81a234dc01b815f0126144428682b11b7a012c0fc87411b1e055c07a8d1901b21b6419a84a302e637dc19f8339068e37bc6f993771c1105ce0af81731bfd03d60ab85110a1a0ac46de81f90e86012c0688d37006e143ca838d6f01ea1b54045c08b279a33f20b9c3592725055e22e8e0481a303446ed8ced0412055a068d13519da144428680d10e8207e40abcdbd056e0732068c2871bb63774049cd8f02ae376a030c1f91b79017614f87a914c229942f98a050b9e234c202831500c229148c7868501260b1c48b86b3105a01743d48a610b9e4dec13e8a5d0a16199c1cf88070e7e108c103409394ca1ea453085f3140a0184522918f105e482c2e788d3080a017411f82730f8a4dec0e78a5d073e466439f855d0d1a56cc090889512ea3602030c7a914c2299402e8061039638345284061862a01740e5891680bb28143d48a610b9e104c14f88d314c9016e3488285015d00a601485d100c2092c5214029843e03442e8826b0052016c02e882f10561f2c36d8173012649bc2ae8a3b25a627a49ed89fe80bb19f42fa86be80b730fc41586db24de224c873402984d6182c02d821f06c217d406885d106fe2904014926f04ae041c3688821103229ac2ae918b0f4a1f2c87083850712185c17c805d0476272c11a95490c62444a11dc5f5285a08ec8c9426b9486087c2fa80d124de20841b087a5031a0eec063829e84770c641db405b80c208ec345821f01a2290c1358a7300b6095c536405b948619cc366858314ca0bdc02d82f90632496a135ca430cd2034410f823b06c20cac53686730d9a2994083830324f108ee10f80611486293c2d286cd14c901860c6821f06c20344177829e80b70d842fa85d1076e09ac3d187a10aba1e6c36d87f700b60e243cf86bb0c2e0be4536823b00c22732083c5d1020e49ba10fca3313fa0a7c13d8a3101a217444a1821f13764f644f3937b145909ee366837f09b209ec1bf860b082e0344869427b85fe09ec1938a3284f721544298a2709b628ac519827b060343845be42ff94524ab451240d187ca28cc1f282ff07ca0c040688a30864f200417f430186fe1b3448542ffa4de2892145c28b149d0aee300829e85170a2c52586cb05762804526829f167220ac36d80a713d64dec8eb8a46857726fc50082a585b60cba00dc36502ea006c31b862b0c6218e42d5400b8b8a002a145cb7d10561b6c2e791b1146909ee4be83ed0ba217cc3e687f7103213bc27986170c2649bc1a4815901ca085498d424786ca0a2a056c4df015a50120a3c589028d069614f81a5054a2d9c13d824716c611fc27882a516ce06ac54741a5854a2d9c13d865f05fe091c5b187d10f9e1ef436d81a523ae29d42ae82bb16d10bfe1238b6304f60a945b3847f16aa0a7c40d8a8e85db4c9450442a5854a1b3c5b642a5848e0a7c5b182ab16e1091e225827b054a2db42e782ed16ce2d848d882eb103e20643de90e116e219f461f824722710bb65b082a516da)) (q (ReplayFast.packedGroup 6 0x172068c9f901a21b2c19182bb2865034641580d113da2f244f440d181da039402e80df0cbe27e433e80d10762210442280f113d611fc94684ef09e203cc15d86be81e7197c41680f3105503c607680e500ba037c32f89f90cfa03441d88841108a1d144f985f901e246a4897928d105a20ac27880f38f7a1b6c960862881e3039402e80df090227a2076c0df0cbe19644fc40e581ca03444f480df0cbe27e44208845099e27949378821103e1e743de86cf13ea20f44f5842f015a27cc63b959711fa1e9c24283ef117d039607286cf13e9039606889e9221e27ac41e89f881bf0c8c4f486cb13ea173c06889f9236220f440c89eb21c21d148d489f281a3279c07580e513d6037c9fe805d13f21b2c1918c3f01a227a206fc0eb01be27e44f3867d0452279493789e881cb27e44f380ed00ba445407580e513d103b64f380eb13d227e43648323187e11f441687b507a24c944f940eb93ea0a7c2e789f9260e20ac36d91b113d1039606880df8d960c8a068c82b0db646c42d08669105a1ef441787a509d617fc42088450cfa1ba45d7836f2272077c45582d907ce2602066c4b500a102864ba829d09c9015686d822d00aa0ae2049c1991a35018603081d28117012c6a1401d81b20072044c0850991021e280802480cf19fc46f406585aa1c82031d65114f1018616e82e31659017e066818c809f19f4407932c80974f345a4404383ce06ca01dc209037e0a3c1c387d880730ce41404031a0ea3c147e4908f1796427a015c60b27590026031802b009e0022015c02b008500260258d53006234dc079802b1bf6022c3ad871300c61434004850f0a22012c6a980311a6e03cc01c80490daa00ec6f7806306a624a467e80891bfe34641ca8ee6805700ac06880628057018c02f802b1a3200ec6f781570831017e031802b1a320f1c702402b8a1e14440258d53006234dc0798039009200ac67e80890daa1c4c62f8063009f017c6c7402b807637bc03188d90056018c01d907b1bdd00c601d8def00c60d4c288850b010e058407a803119fa0e64077806711b20c5c0278da9005e543ca80823125a6075c39b80608063372c018803b1bde021c0318ced00ca382419e8df308be0732032c0f5010e058401d8def00c60d4c288850b01261c04032804f00c208743a18da90e722ea2049c0f5007637bc04381610072018c1a9804b1aa60124288850f0e9201840768d190112019437e86d701e2049a032c08700c6363c02f80ed1a3200ec6f78ced106e09647028dbd09f6235c70c8457055a05aa018c0f5010e00e401d8def00c6012c6a980490126143c28680a10f22372c07086e30ec201947048d8f006237cc1908e05089613ec46b406581ea021c0b080630a1a142c03240a181ea00e40258d530092024c36c80df1b1d021e031803b1bde012c6a98dfb011637fc1ca8fa91be60cec04387871b1e1c6c37f80e51add022e2258063007637bc0258d53089a38141858df2807300ec6f78063006e34dc01c8da9006a33f40338dfb0732143443483530096354c83f8467062e4c7c6f989611c1211346ed87790d32258a033c0ef06a60584444804e80c700ec6f78ced0a1a018c6fd835500ce00dc4348d3702c20734344868f0945019e6c78e05011637fc25c80631bf613dc0508df70a1e143427384e507620f3c2258df306720c943c380668143022c6c78df70096354c68c819f026a34dc07980a1011233f46ff80631bf637dc01d8def0096354c1d0892f2a7e37cc075844b1c0a13dc899413580c6549c6fd408b9b1e37dc0258d531ade03e40cd808b1a320244050408b9ade022c6c7804b1aa6066c07c80490a22143c36a8713029503ae287850d1be9018e0318d8e8143037401d8def0096354c02480930a22143c36a80a10e260ec41da81371be6112c93d40a18a22143c5c740639bee0d1407384ed014234dc7028037007637bc0258d5301d633f409a8063089a37cca9f83a11bfd018e0258d530fd637fc031871a826b012c6a9819f00ce34643c3936b010e0f3c6f940eb8096354c01b806701d6067c68c813500c637fa075c18f0096354c07980370092024c288850f036e1cb438886d30fd6022409a8d1880c711e40498799004a018a050c04b1aa603ac0cd819f1ade346470280a11bfd04d601d8def0096354c225844d29c637ca075cdf701d611e402140878a1e14342268320808700946ff403b8096354c287850b010e010c6fd8341060e0dfc6ff803b1bee0e0c67e952b1a32363c012819f01d713b418a403b808637ec0258d530a1a363c02f81351ade03e401d80eb1be504d604380431bf6142c28783411bfe0c1c1bf80e5804a134425c8e048077021c0218dfb0076143c2858341060e0dfc09a80e51c9904d62828dfe8077010c6fd80871bfe05cc69b804b1aa614349c38d6f01f2363c02f80eb1be6009401d40eba7a24eec0fc403b81d6021c0218dfb02e634dc287850b06820c1c1bf8dff1b1e017c0258d53270e35bc07c803b0092024c28888d504a6346467e8d690122061436a86d31b961bec37086ed2022099441b40eb810e010c6fd81731a6e363c02f804b1aa64e1c6b780f90a1a00261d880091be603961e08e048087363c0758df700be010c068c5011bfd017e02580d11aa5010e6ed8dff0a1e142c04380e519fa04d41bf8307066e) (ReplayFast.packedGroup 6 0x239453340db905a50d201dc5cf0cbe1fc42b385cf0be619f432f878f0fca1ef4acf958706d21a6cacb82090676056c06d82bf000e076416b803b01d203448cc88bf04fa20e492b886281b7159c2e7867d0c2903665218a0f04622c7c32f92530ba617dc13388210f96185c3a68241103e1ef43da8751133615e42bb82cb02fe21ec11080db05160364a85814d278a1d04102825c81b7283c1188b1f0cbe494c410875104ce17dc4cd855d059629cc0c6825f129d0366228828a819b27244e68e0f136d02ee05d8a4c818f089c30081d081772e0c57480bb103244c444b8c1a817702ec60d40c18392564205dd603190102c68cd86db22e9025e0d3818c8127074c130406385ba063200dca7700361b3402e8695000a0a1c43d88791a361f14346827d039e018cb3891d70aba15bc2b888232b661b7423c812109a613c42778de901ce335a031c6b3015e0734b3993dc8037175453c86d1141e018c33f807314e6072c06a8a5b1466006c0c6406394ee0a7c28d806314f20a1c2ea866710f621e42fb87c504fa073c47288a7062217343fd815b068a2daa02bc0570f85019e556806717fe024c5fd86cb17fa197c33e80b1012e0aa405d8a090e8a2fb42ff80c1280e16042ea8bf681772ffc2fc806701262fec3658bfd0cfa45f4995409780ce2ffc0498bfb0d962ff432f867d012e157405d8a090bf246a4a03882f0b9616843d280cd17da0c741de80c7034903360498bfb0c0e1b3c31383e1019902ee5ff809317f61b2c05d8bfc812f024c5fd86cb17fa036404b8a0881b32ffc8d4882d0f7a2074029409797fe024c05d8bfa80cf2ffc04b82a901262fec3658bfd00ce282405dc6910582014a033c09317f602ec5ff809705521b2c5fe865f0cfa23dc47d91a9105a1ef43678bf508fe03340339292819b2fd45ff8aad235220c436e88ef13f502ee04b809317f61b2c05d40c18d225704062906f034902ee1548bff17fa445441687b501262fec029823d03ed025e05881cb012e2e92058cbf301622ff45ff89fb027e2ab2058c0930d962fea049c0530cd2024c5ff409785c227ea049d17106022062045ca5b0116309416e817d00ae3fd2045c1c909a501ae2818497011601ac57a81cb22aa451c57193fd15962aac56b8507092a2c2445088a509d649bc3678821160e03043e581bf237e3dc482485790aee045ca12408b892a2c2423c84df02862c0c63b86cf160d01ae281818d15ae125408c8ae3084e11e43678b0722e2207c40c87b12372110c2598165021e3412022c31b1fed00e625f806a8063232451f401d9a0a05b4644400b9a3607840ed800b0c0a08042f285bf046e1b2c30e94dd192e4f341fd8707062a2a1c59d8d7d031e1274018400b9a361b2c2f2801d2c0e32742e2800b0546024c079803902c227140084039845a17140ed81e503c219c426a8051019a13a44a3822e80170074b0385c50366346c36585e5046218940a980d70ce200e41598219001607fc17985528073447408082870c1606d401c89232572068201cc14b223a1f84018401d9a3606cc0f281e10d96179412283fb279a08dc3838315003a192434880970072189c88e93bf002100e62cb947300fa011405d401d8bca091411b8d1b03b61b2c002801d229625dc06981ff01b6025c17a8032803b447442f8010802f3bbc144811a802b136c0be801d03f613fc27e84df010a136c275804b1db241248268fdd068a005c7ce846b20820ed400a8ad0802f007404284ff209213f4826834500963b6406e8fdd020a07ec22584eb029e005c07c81d52082123c38b846908ca34148128699274a414c807815d041604aa00ec1fb09fa021422584eb0162061c0458d05200636fc0ac8f8b0276007200bc039002e14ca058c085009607ec27f84fd09be136c22584eb01b202c42358dbf043a2ed45dc8bc303063b2479283b5087e10ec5688ad709564a3a0c1c1831d460ed456888170f1102c6225808509fa13fc0fd80d91f6a02c47fa80e709d6087a06cc04b09d60b448668eff089e056406c8dbf1f86087eab181d4843b012c225846b1b7e2ed42278339043e060c7ba821d1d45087e19c90031d9208760ac848b00721eea0fdc085043a07ec025421d83f60846042812f1b7e34120fdc4db02f9041644a810483f3012c097401581ba0ed41d3878915ae1c0c00a88e2809b013402484548087010c91b41f787a20bb20f3c1750ee220648b8862d0c5e4be425641df800206ac81941d98be608e430941d785c206320e9c18d0b9e2c2455f82dd11a62a720dfcae3020e2b5a0dec6b90d7618b431785a309620b3a0ddc175013d06de2ea8a6882ab055446e41b3a9ba346a0cfc45902810676346827d1a3636fc15c41218d4a04820cdc1cb0515066655e80c71809063e59d84ed1c75034e30c861f01a5061678a819f1d4505860b0801082e7012401b8dd482d700040c6401fa7fa137400f4157903e20b4878414b8196063200fc377099e179c8e783fd07560c349e6801e826f1ebc3d890e12c3104d661a813503223b6480a8259203904d67aa8f4d04b23a8a093c90d28de098207ac1c90da103ce2f183a881e3064c0ce8183049d03b604280ca81231dfc172401b80360a7a009c09102b2004a075c22305b605d435e8363059e1f1c317882310950396342842c81a3034407540df8d9e))) (q (q (ReplayFast.packedGroup 6 0x98c12d85ad04424404363411f89ba210c5fd410d81b232f407b8c4114ee047c5f48275021a0486212868100ea1ecc2cf411f81ee043406c8cbd188229dc13e9603103e04763d880f882374a7c086c6cd04c1036606c810d0233109c94f8261022f1b3407b410d81b219a453b810d04fa310408b82dd10461a8435b8b5124ae344208bc10114ee05a43e392ee821b04045f4810d18810366349810101ee045c53b8ccf03f6072c4c38ca501b203da08bc0f70d9a098408b844b020203dc0ee8119184649842ed961503490466130867d0cd210e413a811f13e9045e0e58a5718460ecc5c3410d82ea095416b82750b461684167882729d504060c680f7157a0b743668261160e013c54d40f7862a017461581670cd22e34113811281eb3bbc148803e81e7131c545406f80de2f3204ed3cd008a0144293409b81ea1362028c0f3279a026c0e48051013a0b4c07b829480a34f3464e8c9709b22f341158050813b03cc0e484d9279a026c07981c9013a101409c80f7835625b207ac39b008502769e68c9d08222f34028c09d00a2134a079d3cd1692026e04d918c80db4f3404d8c890392163400084b900d903a630580f481c72df498e826081bf2a7c1558a9481b729e436782611612310c16e917f103244c41f58ba281a3034456640d983923dda068c18d15ae2abc1d98a90819b072c36580cd15e22b7c5e4882b260e2a6a066c5f303960634066967d03022ac2066c283013d030e4af81a9038d02b68d4882b0db64b340c640a7a3361b6c8d99168812305bc89391670379006e00d828a80e7384c82840698d9601a40188a7680d3006c145806900521b2c0c688f30396295a034c01b05161b3401885f30052072c68d818d02fa2df44178751053e089c0ce8dbf09a607c4aec812e8063006c14580290396063452d81e7053d006e018844b0052006c367800b00830344253829e803700ec018801b007629dc068829f008200a200dc01b022d00ee01d8029054e034401886850d8620ac36d86cb26f601a405686b4807700ec01880730d9e4dec342829f0c021b0441586db00d20432039c68500520a7c30086c110561dd498480d08077017401d807304c220f452040738d0a00a414f86010d8220ac36d882d0f7a00c403982a701a101ce9bd807314d230ec51f4073853620f451d403b8d0a00a414f86010d8220ac018844b014e0344005c00b0f8900c601886cd005201cc04880c31392272c14f803b0199030e01482a500e50246367803080e700c4aa980310d9a273453c80d9053d00c601880290122088c039805d05b617749298821103e2064411874d0f6a44c436e82a514ee4a2401482db04460b24166863514860b1413640ad8cce19a451d40318052024403982db0cd200c4521409180e627244e6883d137901ce22586cb00e605ec04880ad02a2346c0878893017b10943348137088502b60488b0f012200a443a881926010246365844b02f601cc02e8029139a2c7c53c818d14861774aff827f084a4a9c40f8819065a4c945ed81af035a1ed4898834714e612842b593f302e501a62e781b6805301a402e86cd01222834507867d015a0a2c06d8a0f141619f432f806900ba4ff401495dc815b02445058a0f141a197c0d1409181be01a650789ff0cd2030c8f88a0300d20a2c0d1842508f64a3409b912102ae282c22083e10f6a0be487a8319015a019c2f1837101220ea44db83c925ae592440c80bd13f902b64ff80c30cd2038a034c9ff018647c450184eb026601a450681c504fa03a440c90e1015a1364887911313f902b609989ff018647c45018069141a071413e80ad0cd202444db81510bba1c744fe860709c20ffc0a3921c81d3030c4ff926f2602019c048815080d3030c4ff866900d227f43928c3f00ce20ac04886db25ae26da034c0ad13fe030c8f88a03085e1acc27581330c0e1384885910f09b2178c1c581b900d102b605680c393fe04cc342867d0d060a2c5068a090186282c2e785f30bfa208441187cb0dba03a44fe87452cfa280a074d6350606594a061c67d01850246056809101871b2c50640ad93fe19a460b8a0a812302440618a0a8123024450385d50159024633e89ff0cbe17ac1188133012227f40ab87bd22721574708409189d61ba433e865f187e2094882882d026e1ef48f295a706f222ac07b8291012102b627589ff0dd219f48d8827f103215748708e11187e27f201dc67d01d2034468d810f04fa173c014800505b650d44de882d073e47c447a89c10bce11140cd402981d2034401d802900ce0b6c4dc87c526f6073c01e8a1a8077173c07480d10d2a182c07982db00760a2c0868821103e482c3d880ad137a014c3e2937b039e05e451d40ad84fa03e201dc5cf0d2a182c086881921c200eca1a8a42807703a4068827d01e61a542e7860b021a206487088210f96482c40f80e9023202b401d810110f20292056c0ad0da1046607487b10cbe03442119599014a103c0e78101262215748cc94351732045e9bd8a6c820300ec53940f38b9e03a4068827d13f627fc9378821103e1f2c3d880f901e60a2a07cc5872ad103ce507867d0be61ef442688490cbe093413f91892c8a456434e40e985ae030c65d40db940647c44ff40c38cfa102c4ff403b8be6182c2e7803b01b6047434a82d7018603449bd827d024e) (ReplayFast.packedGroup 6 0xf60108ae30b9e2bd401e885701a100f6001800b009a008457188ed103e1ec421380091556197c01e81232246063201ec5cf00060354581850d0cfe008e3bd8ac08043002c0a540098006002c02680090cfa25ec03280028013000c005804d15c600240e5806502462bac2e784250d02346c3e2810f039e229c57e937b01e62f6a004cae30006002c0268af500ca2b04143842711da20843e588a1103e02945818a9f044e09f43d888190b9e197c0018d1b0f8a03e408781cf15d6111c01e80d505f22bf406892b1048e03cc004400b8d9a000e0018ae30006002c560802315fa4dec54585dd0cd2013c18a80030016008c57e937b151617748d8881f0f7a1ec4410874d103219a4560822301e6008458180051142229425481cb15d61094ab68bbd1872038c13c8277021e2c2415080f7031a073c2d2873d00e2090c174808f06d5008e0018ae3062a000c0108b03001619dc58480f70abe017a010c0031582008457e85d50cce008c027c0970115008e001802115fa199c2ea800b062a072c5758ae32362207c3d88c39021e346a010c00300162a7c348827d000a0c549bd8a8b01e617740108af50d66072c0578aeb15c60244211847b0cd2208440f8bdb0e9a1ec40878bbd05420be40e781e9024d0086005800326f62a2c0108ac0801702cc001c00b004602b40278003039606341d980de804702b4031804f0006072c00588c915b1002e056800b00462a0c4a18a928047000c02780ad0396002c07b87e100b2008c16d8d1b150a043c05e4023862a4c0441186dd015a20640638003009e072c14380f7093a1f8427784f107c2039c0c681b10196008c137908e8017000c02781cb001502b60278003050e0c5455881cb0cd22acc342883d08f6109407b8157026e110c55f87b50f7a1284475855b2271027e08092d281234c040a1932b01ee2b82027c003062a013c55a8091013e2afc0a5929f1206108c55981410b7617140c68139020a1354076820e813f03dc04f8ab3107a2ac204fc0cd00050246072841d01622acc068882b23522824b17811d0aba2ae402fd671039e1f12027c063031a024454b804f11a6053c579400380be027c0018ab5094e2a5a001c0ad00be19ac0a986b910324384898800302b203dc0b0827514f505860d28abf0c0230fc8c780d10e8a2aca0aec0f70001056646481591566129c54a41598cd6057435c400380be19ac0a986b9015a0564253800311922a540aec81921c21d148da80d08007017c0ac84a702a602b407b80030e8a03444128a9c8007017c0ac84a7152a03dc02f815904ea19ac0a986b9103244c48709115231e03442d482cf02ca05ac00141599106221402f866b062a054c35c88230dba2064870881f0ec620843e580ad034a18048c78ab30e8a034441286bf157e18d407b85cf2c6a37041f4821b031a0d24279821504d247cc14c8ab082a7075c02f414f8b9e03da056c14f015a017a0a7c05f054e282204fc05f0cd6027c35a881921c207d208ec11d0b06052e4be81d2813f16742d081d7013d017e02f814b06462a3407b85cf11a62a820a5c04f15190086010818c81c70c54175867f0cee2bf40498378801b182c071400b80160032069c0d3001903b6076800c828f182c18f400380060032065c0cb00190316062800c8287182c2a5413f91fe003209dc2df001904cea72800c82633844006412f8c1632e2093c8e10019047e3058764823b579c006411ba296003208cc60b0de9045e305913e821b182c2cc41018b02003207bc6cb00190366302800c814f179400640938bc20032043c60b084101d6305859a80cb1b3c0064061814e46da026c6cf012500ee043885e801b00ec0068ca6807701d401d804d02d20364a4b87d30f8e208c966910323ae2ec4030937b00c903660b487c0813f4b2c0588819105646e488b4075801a2b7a01dc03b00ea027c0068c0e813f00340e58bc7054e329a03ac00d013d019661987f515f500ee0068c7f15be00346078ca70fea00ea026ca3f001b003403a80d91996036403a804d19be036453b80f7021e346c03240f7801a0b7403280d900ea013433487c9032e333c39187b11872072c65e406581b201d4006804d17d229dc65281ab02ce019206cc00d00ea1fd447980d91032438443a930701c601a45ac40d98cd246c4980884b23ae1674362882d0f624bec02686691a36043c61c80d926f62d1c0e58b4081b332c40e58cc280eb003433480752602212c8eb82d715122bec9bd8aa680eb2c1c0068819226201d4342867d15ce09840668aa726122a6a03ac81921c22c1c9968a9a801b310403a86950cd2003459692d7103243849838b6c801b310433480d925d246c48d5868510322bfc870800c81b316742ea86c5186620ac9bd86db03ba4c0203acb97009b03dc366804d022e295c0808bd3021a0364342866900ea098208bc1190219040613e810d01b21a1408b82610d86047441640d981b2013408680f71956109c08d4075826e01d2026c04d034a043406c81010cd2047c00d82dd02ce15ec415918f0b52167491d411f81b22e04026c04d044e040406c88610035013606c8c190202043430080f7084a150c342882f105a20ac3a887b50f7a1b6c02681c924de1b34130847d08a2474ca85881d02620c642ae833d042e047c4888c0503320f44504958303e2)) (q (ReplayFast.packedGroup 6 0x45c200ec01f0aba136c00e802100a61b340118ca918d623b48c382e68047014c2f994e90d7e20bc41587cb0db60b9c4768c68804315742e786690d6a207c40c87bd21c21b3400f84db00425824a1a80ba8043007c26d801d01b62074154810718dd007e008801d003e002c9b5801b2d0603f4011401f80060724439800b0206231ca6e80230035007626e80650d9a03a4060910d0c9a000c359801d039a36fc094840710e500660be800b800600746df80190015007668d80008033072460a400b8016134c00e80191b7e349a00ec01d0032008400f8dbf0016000c02e80290036134c7248073004a23542368467200e1da40dd4025a45a4f340128133004f000403482f0804b0e5c0214021856a006200fc001000a006400e815f033e0ad40f7401d801625dc48c8d808033002c00184d31829002e00c800b099a10bc0d980008033002c0018707099a10bc359809d0035002e35980030022006c005809d0e0d00460e5800080170004005813d0d6636fc41a820c801736fc1b880010396051400d807917ce13642ca4001804205f4005801f000251c40fe4001804205f400f84c309721c9c44a800b0006231c1fd8099279a0044013800103da04445248018800300844638109112a4f3404c809507f605f426184c109721c9c00580030002006410192c506e6333400e8547023d000627f83c501de00042748147025e22ba008c021118e042444a93cd013202541fd817d003e130425c800b0006009c00894ff017202fc00c807d00f6080c03a810d0002179c0b8852b00b50046005801f004e421c0128010804f03dc03280008023007c01088c7021222549e6809907f605f426084b92abe002c001801909fe03bc0aa8001022e4c0c346801d00aa1aac01581f300210066662801917ca06440c24019803232dc3088c62804b00844638109112a4f3404c83fb02fa130c26084b90016000c101800100ca443427f84fd02c654542ae8021279a0fec0058cdb0fb6003441787cb05ce013c2f580b7074a0eb409a87f2803f00840be88950016000c0128027118e0fec04c93cd0212042c6e1898b007e080c0a88037032208c44398b3f1dde052425e81c92192084c00f8a87209600b45d087db18b60f9c874402d848a03a40694027804e0094010889500165a0c084810b01fa080c0364027801616340108727000644d48a38dc300fe0544b008670804b008439388950016009c0168151005e009401d8c970492327403b9147046601fc4a281ea8077000c1fd8099131600fc4c4819118390096010817d004a231c86488dd02160e442624025805e00b40a8802700760084aaf8003226a451ca0e80fd10e6020403c802500de021a01dc58d001500be01680270042225400593cd00a2101c03b402d804e008444a800b005e5a0c9e680fd191200b40e4809a805f000c6e191350016045401040278042002c01391350229009e010817d112a002c001802702a2029c3388cdb005e00fc4c48195032203dc03288731cea03d4777841321920c8c34c813f1c7a1f6a017c0a7279a010c09d40278006370cb4180f701fa01b2011c1c91f290086010800b0006008c89a80450186009c0d5801f010a012a013c0030042008c89a80450186002c8109019279a2d2473681c9006a038400f800101ee1a547c9814d0092173c28f88f08047008400580031a0a149c0e4801f0356077c81980f7279a030c2e788f101920f8401e80568043002c010806502ba002c0018023004e064a010c00b00421efc00180fb19b5009e001816702d20b845d5402180460544359800b0006336c2f9802103fa2d2499e8085096a12dc000841303564cfc1f083ed009e17ac1d4812b025a00bc07f80810626080c39540218046002c00193cd0422008466d85f30016000c20981ab18b64cfa010c6b3279a008c005800309ba0ddc8858001082606ac02080f700423aec0c58e99004e0132010c023001613741bb910b008200ec01184dd008e002c1bb910b0082000c20981ab00021a5466d804d0e3203741f683f11386013c1d08b7716fa20c409286dd0042458a027c2dd00cd0136005800303561acc9e691351322248c3088cf10d461aa40e14041899634140f18010807b341425a800303561acc07b8cb7055e080a011c00b0006033c0018189279a03c2010c15b09e1007e005801f0cd6000c010827502ce07042d18112804330bc59a93070349007e0018bad0fea2f5a005c04100510026032805c8007000c032802115c6000c01e80230a1a2c0c348801f01a2002426d806b27fa5024565831924de20843d2829680130084011863900122aac57180030016013457581210319007e01080230a1a2c0c2858afd0c6e00f40048aab15c6000c005801f01aa2b2c091804e804700240108aab15c6000c005804d0046034402c80d502462bac340842503ae09443844059807a000c26e800900422aac005804d1606020c33f81d70e12208440f879d0f7a02ac34d831908f205dc09140238006002c026802115c60024555803d00b217d41d888a1114a173c0118425085610a457593fd159602d4937810706c2208440f85790aee16bc8c587cb0f7a0e248df8aa5153e038404682251051008e001800b009a00845718009155600f402c85cf0045016600186330d022bac9fe8acb020e1a5c027c2710319) (q (ReplayFast.packedGroup 4 0x7243e28d1b002a13fc0d9800307f605f466a811907460072001c1f90005001e0008d1b000e0024005800d001e000c6df8207011207e2006c68d0d66072c01c820701120102005c00102fa072c05040098002000c0058019112a03f4b418dbf040e12ec439400780020a1c00182f105fa032c0d5800b04662254aaf872707f603f4b418dbf006602a459f80d7014600d4a7680d3002e2622002c01b000a001c0068028800f001c004800701ee001427580010052072c0be8a5900164c74273882f1056482c36d8d2b2582270450b87c526f604c40e7964b14a500160088a5b0052001401389cc800b00040028a73000e027c53685d523ae000428580130aba017a009c8230dba20648dc88210f4a0014539801b0d1e00a4011805d000e03640088a5b02364c4406283e114660c641b28061172212bc27783b923b6004a002c02114f20014536802300ba19dc52140058002001c0498025139a17740108a790cfe197c0088a5b000a019402e86b5103e1ec43de89251485009e0758002804b00049bd8021000214f45368c9900bd0046008801a8047001c0324021800e03da006c8f30005001e00d80270d9a00a4001829f0b9e00040188227001a20ac3ba85f3000e072c13e80212222270452c937b057a294a010c0010062003441586db0c5e) (ReplayFast.packedGroup 0 0x50002001c001801f0031000e00386cd00ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31856 : (runProg 6 (evenMask 217) (s31856,get4 s31856 0) p31856).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1.H4 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4231 := (m.poolC true [22, 49] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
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
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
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
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h46 h47 h62 h64 h78 h91 h95 h96 h106 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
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
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s31856 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3831,(R Z7385 u47 47),(R u1 Z4 1)⟩,⟨(R Z966 u87 87),(R (R Z4817 u78 78) u93 93),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2060,(R Z5536 u93 93),Z2060,Z2060⟩,⟨(R u53 Z2821 53),(R (R Z6554 u46 46) u94 94),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4060 u79 79),(R (R Z7647 u88 88) u94 94),(R u68 Z172 68)⟩,⟨(R u121 Z1271 121),(R Z4909 u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2254,(R Z5758 u106 106),Z2254,Z2254⟩,⟨(R u57 Z3002 57),(R Z6831 u92 92),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4382 u93 93) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1726,(R Z5048 u79 79),Z1726,Z1726⟩,⟨Z2491,Z5998,Z2491,Z2491⟩,⟨Z3388,(R Z7024 u47 47),Z3388,Z3388⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4690 u127 127),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1931,(R Z5281 u87 87),Z1931,Z1931⟩,⟨Z2693,(R Z6284 u47 47),Z2693,Z2693⟩,⟨Z3613,(R Z7177 u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3877,(R (R (R Z7434 u80 80) u92 92) u94 94),(R u65 Z24 65)⟩,⟨(R u53 Z1027 53),(R Z4846 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2082,(R Z5561 u93 93),Z2082,Z2082⟩,⟨Z2897,Z6646,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4117 u79 79) u127 127),(R (R (R Z7727 u46 46) u47 47) u92 92),(R u65 Z218 65)⟩,⟨(R (R Z1335 u92 92) u94 94),(R (R Z4938 u79 79) u93 93),(R (R Z1335 u92 92) u94 94),(R (R Z1335 u92 92) u94 94)⟩,⟨(R Z2291 u106 106),(R Z5780 u106 106),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3078 u64 64),Z6895,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z466,Z4487,Z466,Z466⟩,⟨Z1789,(R Z5103 u93 93),Z1789,Z1789⟩,⟨Z2582,Z6082,Z2582,Z2582⟩,⟨Z3451,Z7060,Z3451,Z3451⟩⟩,⟨⟨Z716,(R (R Z4735 u78 78) u79 79),Z716,Z716⟩,⟨Z1968,(R (R Z5309 u87 87) u127 127),Z1968,Z1968⟩,⟨(R u53 Z2724 53),(R Z6342 u80 80),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3680,(R Z7200 u80 80),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z3985 u78 78),(R (R Z7470 u46 46) u80 80),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1100,(R (R Z4865 u78 78) u106 106),Z1100,Z1100⟩,⟨(R Z2157 u46 46),(R (R Z5583 u93 93) u127 127),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2931 121),(R Z6728 u47 47),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4192 u87 87),Z7806,(R Z280 u78 78)⟩,⟨(R Z1418 u27 27),(R (R (R Z4978 u79 79) u93 93) u127 127),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2334,Z5823,Z2334,Z2334⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),(R Z6922 u94 94),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4564 u106 106),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u4 Z1833 4),Z5161,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2634,Z6146,Z2634,Z2634⟩,⟨Z3498,(R Z7085 u94 94),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z817 1),(R Z4760 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2008,(R Z5375 u106 106),Z2008,Z2008⟩,⟨(R u117 Z2747 117),Z6418,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3735,(R Z7275 u47 47),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4024 u78 78),(R Z7525 u94 94),(R u4 Z155 4)⟩,⟨(R Z1154 u31 31),(R Z4885 u78 78),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2224,(R Z5701 u127 127),Z2224,Z2224⟩,⟨(R u57 Z2948 57),(R Z6769 u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4268,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u62 Z1519 62),(R (R Z5018 u79 79) u106 106),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2438,(R Z5856 u127 127),Z2438,Z2438⟩,⟨Z3351,(R Z6961 u94 94),Z3351,Z3351⟩⟩,⟨⟨(R u68 Z587 68),Z4608,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u53 Z1874 53),(R (R (R Z5225 u87 87) u93 93) u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2668,(R Z6222 u47 47),Z2668,Z2668⟩,⟨Z3560,(R Z7132 u94 94),Z3560,Z3560⟩⟩,⟨⟨Z901,(R (R (R Z4783 u78 78) u87 87) u127 127),Z901,Z901⟩,⟨Z2030,Z5408,Z2030,Z2030⟩,⟨(R u117 Z2780 117),(R Z6506 u92 92),(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3783,(R Z7305 u80 80),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3840,(R Z7395 u47 47),(R u1 Z9 1)⟩,⟨(R u4 Z978 4),(R (R Z4821 u78 78) u93 93),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2066,(R (R Z5544 u93 93) u106 106),Z2066,Z2066⟩,⟨(R u117 Z2844 117),(R Z6561 u94 94),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4076 u79 79),(R (R Z7674 u46 46) u88 88),(R u1 Z176 1)⟩,⟨Z1289,(R Z4917 u79 79),Z1289,Z1289⟩,⟨Z2261,(R Z5765 u106 106),Z2261,Z2261⟩,⟨(R u121 Z3027 121),(R (R Z6845 u47 47) u94 94),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4394 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1736,(R (R Z5055 u79 79) u127 127),Z1736,Z1736⟩,⟨(R Z2502 u80 80),(R Z6014 u46 46),(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3415,(R Z7032 u46 46),Z3415,Z3415⟩⟩,⟨⟨Z657,(R Z4707 u127 127),Z657,Z657⟩,⟨(R Z1948 u46 46),(R Z5289 u87 87),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2703,(R (R Z6302 u80 80) u88 88),Z2703,Z2703⟩,⟨Z3635,Z7182,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3881,(R (R Z7445 u80 80) u94 94),(R u65 Z29 65)⟩,⟨(R u53 Z1039 53),(R Z4851 u78 78),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u57 Z2091 57),(R Z5567 u93 93),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2914 57),Z6666,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z238,(R Z4122 u87 87),(R Z7746 u94 94),Z238⟩,⟨(R Z1339 u94 94),(R Z4949 u79 79),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2295,(R (R Z5787 u106 106) u127 127),Z2295,Z2295⟩,⟨(R u128 Z3089 128),Z6904,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R Z490 u106 106),Z4500,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1808,(R Z5109 u93 93),Z1808,Z1808⟩,⟨Z2599,Z6102,Z2599,Z2599⟩,⟨Z3460,Z7066,Z3460,Z3460⟩⟩,⟨⟨Z760,(R (R Z4744 u78 78) u79 79),Z760,Z760⟩,⟨Z1973,(R (R Z5330 u93 93) u106 106),Z1973,Z1973⟩,⟨(R u53 Z2729 53),(R Z6361 u94 94),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3689,(R (R Z7228 u88 88) u94 94),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z3993 u78 78) u93 93),(R (R Z7475 u46 46) u80 80),(R u4 (R u1 Z90 1) 4)⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z4871 u78 78),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R Z2162 u46 46),(R Z5666 u106 106),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2935 121),(R Z6736 u88 88),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z302,(R (R Z4214 u87 87) u106 106),(R Z7824 u47 47),Z302⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z4999 u79 79),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2345,Z5829,Z2345,Z2345⟩,⟨(R u128 Z3307 128),(R Z6928 u46 46),(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4574 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u4 Z1838 4),(R Z5171 u127 127),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2645,Z6162,Z2645,Z2645⟩,⟨Z3505,(R Z7096 u92 92),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z845 65),(R Z4764 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2013,(R Z5379 u106 106),Z2013,Z2013⟩,⟨(R u117 Z2752 117),(R (R Z6450 u88 88) u92 92),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3741,(R Z7284 u47 47),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4029 u78 78),(R (R Z7568 u88 88) u94 94),(R u68 Z160 68)⟩,⟨Z1192,(R Z4890 u78 78),Z1192,Z1192⟩,⟨Z2232,(R Z5714 u106 106),Z2232,Z2232⟩,⟨(R u62 (R u57 Z2952 57) 62),(R (R Z6781 u80 80) u88 88),(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨(R u4 Z353 4),Z4287,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u1 Z1666 1),(R Z5026 u79 79),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z5867 u127 127),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3357,(R Z6976 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z603,(R Z4619 u127 127),Z603,Z603⟩,⟨(R u53 Z1888 53),(R (R Z5229 u87 87) u93 93),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2674,Z6238,Z2674,Z2674⟩,⟨Z3582,Z7145,Z3582,Z3582⟩⟩,⟨⟨Z913,(R (R Z4789 u78 78) u106 106),Z913,Z913⟩,⟨Z2038,(R Z5414 u127 127),Z2038,Z2038⟩,⟨(R u117 Z2786 117),(R (R Z6520 u46 46) u92 92),(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3795,(R (R Z7333 u88 88) u94 94),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3860,(R (R Z7412 u80 80) u92 92),(R u1 Z13 1)⟩,⟨(R u4 Z986 4),(R Z4838 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2071,(R (R Z5548 u93 93) u106 106),Z2071,Z2071⟩,⟨Z2878,Z6610,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z186 1),(R Z4092 u79 79),(R (R (R Z7682 u46 46) u47 47) u88 88),(R u1 Z186 1)⟩,⟨Z1300,(R (R Z4926 u79 79) u87 87),Z1300,Z1300⟩,⟨Z2268,(R Z5770 u106 106),Z2268,Z2268⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6861,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z447,(R Z4405 u93 93),Z447,Z447⟩,⟨Z1761,(R (R Z5072 u87 87) u127 127),Z1761,Z1761⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6038,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3422,(R Z7043 u94 94),Z3422,Z3422⟩⟩,⟨⟨Z664,(R Z4719 u127 127),Z664,Z664⟩,⟨Z1954,(R (R Z5297 u87 87) u127 127),Z1954,Z1954⟩,⟨Z2713,(R (R Z6310 u80 80) u94 94),Z2713,Z2713⟩,⟨Z3642,(R (R Z7191 u80 80) u92 92),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3885,(R (R (R Z7449 u46 46) u80 80) u94 94),(R u65 Z33 65)⟩,⟨Z1076,(R Z4856 u78 78),Z1076,Z1076⟩,⟨(R u121 Z2123 121),(R Z5572 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2920 57),(R (R Z6690 u46 46) u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z254,Z4142,(R (R Z7759 u46 46) u94 94),Z254⟩,⟨(R u95 (R u91 Z1384 91) 95),(R (R (R Z4969 u79 79) u93 93) u106 106),(R u95 (R u91 Z1384 91) 95),(R u95 (R u91 Z1384 91) 95)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5803,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R Z3102 u92 92),Z6909,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z500,Z4520,Z500,Z500⟩,⟨Z1816,(R (R Z5114 u93 93) u127 127),Z1816,Z1816⟩,⟨Z2606,Z6118,Z2606,Z2606⟩,⟨Z3471,(R (R Z7072 u80 80) u94 94),Z3471,Z3471⟩⟩,⟨⟨Z771,(R (R (R Z4750 u78 78) u79 79) u127 127),Z771,Z771⟩,⟨Z1977,(R Z5336 u93 93),Z1977,Z1977⟩,⟨(R u117 Z2737 117),Z6378,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3710,(R (R Z7245 u47 47) u92 92),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4004 u78 78),(R (R (R Z7483 u46 46) u47 47) u80 80),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1127 u94 94),(R Z4876 u78 78),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2212 u47 47),(R (R Z5671 u106 106) u127 127),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2939 121),(R Z6745 u47 47),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z332 u79 79) u87 87),(R Z4236 u87 87),Z7835,(R (R Z332 u79 79) u87 87)⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z5004 u79 79),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z5836 u127 127),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R u128 (R (R Z3311 u126 126) u127 127) 128),(R (R Z6936 u80 80) u94 94),(R u128 (R (R Z3311 u126 126) u127 127) 128),(R u128 (R (R Z3311 u126 126) u127 127) 128)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4579 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u68 Z1854 68),(R Z5189 u127 127),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2658,(R Z6190 u92 92),Z2658,Z2658⟩,⟨Z3540,(R (R Z7108 u88 88) u94 94),Z3540,Z3540⟩⟩,⟨⟨Z871,(R (R (R Z4770 u78 78) u87 87) u93 93),Z871,Z871⟩,⟨Z2022,Z5387,Z2022,Z2022⟩,⟨(R u53 Z2756 53),(R Z6462 u88 88),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3760,(R (R Z7296 u80 80) u92 92),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4036 u78 78),(R (R Z7594 u47 47) u94 94),(R u68 Z164 68)⟩,⟨(R Z1208 u32 32),(R Z4895 u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2238,(R Z5742 u127 127),Z2238,Z2238⟩,⟨(R u57 Z2956 57),(R Z6788 u80 80),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z387,Z4302,Z387,Z387⟩,⟨(R u65 Z1698 65),(R Z5032 u79 79),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z5962,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3375,(R Z6995 u94 94),Z3375,Z3375⟩⟩,⟨⟨Z612,(R Z4647 u127 127),Z612,Z612⟩,⟨(R u117 Z1905 117),(R (R (R Z5234 u87 87) u93 93) u127 127),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2679,(R Z6254 u94 94),Z2679,Z2679⟩,⟨Z3587,(R Z7159 u46 46),Z3587,Z3587⟩⟩,⟨⟨Z917,(R Z4793 u78 78),Z917,Z917⟩,⟨Z2047,(R Z5523 u93 93),Z2047,Z2047⟩,⟨(R u53 Z2807 53),(R Z6538 u94 94),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3803,(R Z7356 u94 94),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3873,(R (R (R Z7424 u80 80) u88 88) u94 94),(R u1 Z17 1)⟩,⟨(R u68 Z999 68),(R Z4842 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2078,(R Z5555 u93 93),Z2078,Z2078⟩,⟨(R u128 Z2890 128),Z6630,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4104 u79 79),(R (R Z7719 u46 46) u92 92),(R u65 Z208 65)⟩,⟨Z1311,(R (R Z4930 u79 79) u87 87),Z1311,Z1311⟩,⟨Z2276,(R Z5775 u106 106),Z2276,Z2276⟩,⟨Z3072,(R Z6886 u80 80),Z3072,Z3072⟩⟩,⟨⟨Z459,(R Z4410 u93 93),Z459,Z459⟩,⟨Z1765,Z5079,Z1765,Z1765⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6061 u94 94),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3428,(R Z7053 u80 80),Z3428,Z3428⟩⟩,⟨⟨(R Z676 u46 46),(R Z4727 u127 127),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1963,(R (R Z5302 u87 87) u127 127),Z1963,Z1963⟩,⟨Z2717,(R Z6330 u80 80),Z2717,Z2717⟩,⟨Z3665,(R Z7196 u80 80),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z3977 u78 78),(R Z7462 u80 80),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1088,(R (R Z4861 u78 78) u106 106),Z1088,Z1088⟩,⟨Z2138,(R Z5577 u93 93),Z2138,Z2138⟩,⟨(R u57 Z2927 57),(R Z6716 u80 80),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z275 u78 78),Z4167,(R Z7799 u46 46),(R Z275 u78 78)⟩,⟨(R (R u91 Z1391 91) u92 92),(R (R Z4973 u79 79) u93 93),(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,⟨Z2325,(R Z5810 u127 127),Z2325,Z2325⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R Z6914 u47 47),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4552 u127 127),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u4 Z1825 4),Z5142,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2610,(R Z6130 u94 94),Z2610,Z2610⟩,⟨Z3489,(R (R Z7078 u46 46) u80 80),Z3489,Z3489⟩⟩,⟨⟨(R Z781 u32 32),(R Z4756 u78 78),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R Z1999 u47 47),Z5358,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u117 Z2742 117),Z6394,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3726,Z7265,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4011 u78 78) u106 106),(R (R Z7502 u88 88) u94 94),(R u4 Z144 4)⟩,⟨Z1135,(R Z4880 u78 78),Z1135,Z1135⟩,⟨Z2219,Z5694,Z2219,Z2219⟩,⟨(R u121 Z2944 121),(R Z6761 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4242 u87 87),(R Z7844 u46 46),(R u4 Z339 4)⟩,⟨Z1508,(R (R Z5012 u79 79) u106 106),Z1508,Z1508⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),Z5843,(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,⟨Z3325,(R (R Z6942 u46 46) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R u4 Z564 4),Z4596,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u68 Z1862 68),(R Z5204 u87 87),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2663,Z6206,Z2663,Z2663⟩,⟨Z3548,(R (R Z7118 u92 92) u94 94),Z3548,Z3548⟩⟩,⟨⟨Z888,(R (R Z4777 u78 78) u87 87),Z888,Z888⟩,⟨Z2026,Z5403,Z2026,Z2026⟩,⟨(R u53 Z2760 53),(R Z6486 u88 88),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3776,(R Z7301 u80 80),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4045 u78 78) u127 127),(R (R Z7641 u88 88) u92 92),(R u68 Z168 68)⟩,⟨(R u57 Z1254 57),(R (R Z4902 u78 78) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2242,(R Z5754 u106 106),Z2242,Z2242⟩,⟨(R (R Z2998 u106 106) u126 126),(R Z6802 u46 46),(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4374 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1712,(R (R Z5041 u79 79) u127 127),Z1712,Z1712⟩,⟨(R u128 Z2483 128),(R Z5982 u88 88),(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3382,(R Z7012 u46 46),Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),Z4660,(R (R (R Z646 u78 78) u79 79) u93 93),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨(R u117 Z1913 117),(R (R Z5267 u87 87) u127 127),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2684,Z6274,Z2684,Z2684⟩,⟨Z3594,(R Z7168 u46 46),Z3594,Z3594⟩⟩,⟨⟨(R Z941 u27 27),(R (R Z4798 u78 78) u127 127),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z2056,(R Z5527 u93 93),Z2056,Z2056⟩,⟨(R u53 Z2817 53),(R Z6546 u94 94),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3827,(R Z7360 u94 94),Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3833,(R Z7388 u46 46),(R u1 Z5 1)⟩,⟨Z970,(R (R Z4818 u78 78) u93 93),Z970,Z970⟩,⟨Z2061,(R Z5537 u93 93),Z2061,Z2061⟩,⟨(R u53 Z2822 53),(R (R Z6556 u46 46) u94 94),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4065 u79 79) u93 93),(R (R (R Z7648 u46 46) u88 88) u94 94),(R u68 Z173 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z4911 u79 79) u106 106),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2255,(R (R Z5760 u106 106) u127 127),Z2255,Z2255⟩,⟨(R u57 Z3010 57),(R Z6842 u94 94),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4384 u93 93) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1729,(R (R Z5050 u79 79) u127 127),Z1729,Z1729⟩,⟨(R u128 Z2492 128),Z6002,(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3390,(R Z7027 u46 46),Z3390,Z3390⟩⟩,⟨⟨Z653,(R Z4691 u127 127),Z653,Z653⟩,⟨Z1937,(R Z5282 u87 87),Z1937,Z1937⟩,⟨Z2694,Z6286,Z2694,Z2694⟩,⟨Z3620,(R Z7178 u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3878,(R (R Z7439 u80 80) u92 92),(R u65 Z25 65)⟩,⟨(R u53 Z1032 53),(R (R Z4848 u78 78) u127 127),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2083,(R Z5562 u93 93),Z2083,Z2083⟩,⟨(R u128 Z2899 128),Z6654,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4118 u79 79) u127 127),(R (R Z7728 u46 46) u92 92),(R u65 Z219 65)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z4944 u79 79),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R Z2292 u106 106),(R (R Z5782 u106 106) u127 127),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u128 Z3083 128),(R Z6897 u46 46),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨Z469,Z4488,Z469,Z469⟩,⟨Z1790,(R (R Z5105 u93 93) u106 106),Z1790,Z1790⟩,⟨Z2585,(R Z6086 u46 46),Z2585,Z2585⟩,⟨Z3454,Z7062,Z3454,Z3454⟩⟩,⟨⟨(R (R Z729 u31 31) u47 47),(R (R (R Z4737 u78 78) u79 79) u93 93),(R (R Z729 u31 31) u47 47),(R (R Z729 u31 31) u47 47)⟩,⟨Z1970,(R (R Z5311 u87 87) u127 127),Z1970,Z1970⟩,⟨(R u53 Z2725 53),Z6350,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3682,(R Z7212 u47 47),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z3986 u78 78),(R (R Z7471 u47 47) u80 80),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1101,(R (R (R Z4867 u78 78) u106 106) u127 127),Z1101,Z1101⟩,⟨(R Z2159 u46 46),(R (R Z5585 u93 93) u127 127),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2932 121),Z6732,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z281,(R (R Z4198 u87 87) u93 93),Z7810,Z281⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z4992 u79 79) u106 106),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2336,Z5824,Z2336,Z2336⟩,⟨(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),Z6924,(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4566 u106 106),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u4 Z1834 4),(R Z5164 u127 127),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2635,Z6150,Z2635,Z2635⟩,⟨Z3500,Z7087,Z3500,Z3500⟩⟩,⟨⟨(R u1 Z819 1),(R Z4761 u78 78),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z2010,(R Z5376 u106 106),Z2010,Z2010⟩,⟨(R u117 Z2748 117),Z6426,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3737,(R Z7279 u46 46),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4025 u78 78),(R Z7526 u94 94),(R u4 Z156 4)⟩,⟨(R Z1155 u31 31),(R Z4886 u78 78),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2225,Z5702,Z2225,Z2225⟩,⟨(R u57 Z2949 57),Z6774,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4272,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u62 Z1520 62),(R (R (R Z5020 u79 79) u106 106) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2449 u79 79),(R Z5859 u127 127),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3352,Z6964,Z3352,Z3352⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),Z4609,(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R u53 Z1879 53),(R (R Z5226 u87 87) u93 93),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2669,(R Z6224 u47 47),Z2669,Z2669⟩,⟨Z3566,(R (R Z7133 u46 46) u94 94),Z3566,Z3566⟩⟩,⟨⟨Z903,(R (R Z4785 u78 78) u93 93),Z903,Z903⟩,⟨Z2032,Z5409,Z2032,Z2032⟩,⟨(R u117 Z2782 117),(R Z6510 u92 92),(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3784,Z7315,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3854,(R (R Z7400 u80 80) u92 92),(R u1 Z10 1)⟩,⟨(R u4 Z980 4),(R (R Z4822 u78 78) u93 93),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2067,(R (R Z5545 u93 93) u106 106),Z2067,Z2067⟩,⟨Z2859,(R Z6562 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z180 1),(R Z4080 u79 79),(R (R Z7675 u47 47) u88 88),(R u1 Z180 1)⟩,⟨Z1291,(R (R Z4920 u79 79) u127 127),Z1291,Z1291⟩,⟨Z2264,(R (R Z5767 u106 106) u127 127),Z2264,Z2264⟩,⟨(R u121 Z3028 121),(R Z6846 u94 94),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4396 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1738,(R (R Z5059 u87 87) u93 93),Z1738,Z1738⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6018 u47 47),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3417,(R Z7034 u47 47),Z3417,Z3417⟩⟩,⟨⟨Z658,(R Z4708 u127 127),Z658,Z658⟩,⟨(R Z1949 u46 46),(R (R Z5291 u87 87) u127 127),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2706,(R (R Z6304 u80 80) u88 88),Z2706,Z2706⟩,⟨Z3637,(R Z7184 u46 46),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3882,(R (R Z7446 u80 80) u94 94),(R u65 Z30 65)⟩,⟨(R u117 Z1056 117),(R Z4852 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u57 Z2093 57),(R Z5568 u93 93),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2916 57),(R Z6674 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z248,Z4126,(R (R Z7750 u46 46) u94 94),Z248⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z4951 u79 79) u127 127),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z5792,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨(R u128 Z3090 128),(R Z6905 u88 88),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4501,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1813,(R Z5110 u93 93),Z1813,Z1813⟩,⟨Z2600,Z6106,Z2600,Z2600⟩,⟨Z3465,(R Z7068 u80 80),Z3465,Z3465⟩⟩,⟨⟨Z762,(R (R Z4745 u78 78) u79 79),Z762,Z762⟩,⟨Z1974,(R Z5332 u93 93),Z1974,Z1974⟩,⟨(R u53 Z2732 53),(R Z6362 u94 94),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3691,(R (R Z7235 u47 47) u88 88),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z3994 u78 78) u93 93),(R (R Z7476 u47 47) u80 80),(R u4 (R u1 Z91 1) 4)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z4872 u78 78),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2189,(R Z5667 u106 106),Z2189,Z2189⟩,⟨(R u121 Z2936 121),(R Z6738 u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z303,(R Z4226 u87 87),(R (R Z7827 u46 46) u47 47),Z303⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R Z5001 u79 79) u127 127),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2346,(R Z5831 u127 127),Z2346,Z2346⟩,⟨(R u128 (R u96 Z3308 96) 128),(R Z6929 u47 47),(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4576 u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u68 Z1848 68),(R Z5182 u127 127),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2647,Z6170,Z2647,Z2647⟩,⟨Z3506,(R Z7097 u94 94),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z849 65),(R Z4765 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2014,(R (R Z5381 u106 106) u127 127),Z2014,Z2014⟩,⟨Z2753,(R (R Z6453 u88 88) u94 94),Z2753,Z2753⟩,⟨Z3756,(R (R Z7287 u46 46) u47 47),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4032 u78 78),(R Z7576 u88 88),(R u68 Z161 68)⟩,⟨(R Z1203 u32 32),(R Z4891 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2233,(R (R Z5716 u106 106) u127 127),Z2233,Z2233⟩,⟨(R u62 (R u57 Z2953 57) 62),(R (R Z6782 u80 80) u92 92),(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨(R u68 Z361 68),Z4296,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u65 Z1689 65),(R (R Z5028 u79 79) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2454,(R Z5870 u127 127),Z2454,Z2454⟩,⟨Z3359,(R (R Z6979 u47 47) u88 88),Z3359,Z3359⟩⟩,⟨⟨Z606,Z4624,Z606,Z606⟩,⟨Z1893,(R (R Z5230 u87 87) u93 93),Z1893,Z1893⟩,⟨Z2675,(R Z6246 u88 88),Z2675,Z2675⟩,⟨Z3583,(R Z7148 u46 46),Z3583,Z3583⟩⟩,⟨⟨Z914,(R Z4790 u78 78),Z914,Z914⟩,⟨Z2039,(R Z5416 u127 127),Z2039,Z2039⟩,⟨(R u117 Z2789 117),(R (R Z6522 u47 47) u92 92),(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨Z3799,(R Z7338 u88 88),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3861,(R (R Z7413 u80 80) u94 94),(R u1 Z14 1)⟩,⟨(R u4 Z987 4),(R (R Z4839 u78 78) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2072,(R (R (R Z5550 u93 93) u106 106) u127 127),Z2072,Z2072⟩,⟨(R Z2880 u64 64),(R Z6614 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4096 u79 79),(R (R Z7691 u92 92) u94 94),(R u65 Z202 65)⟩,⟨Z1302,(R (R (R Z4927 u79 79) u87 87) u106 106),Z1302,Z1302⟩,⟨Z2273,(R Z5771 u106 106),Z2273,Z2273⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6870 u46 46),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z450,(R Z4406 u93 93),Z450,Z450⟩,⟨(R Z1762 u106 106),(R Z5074 u93 93),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6042 u80 80),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3424,Z7047,Z3424,Z3424⟩⟩,⟨⟨Z666,(R Z4720 u127 127),Z666,Z666⟩,⟨Z1959,(R Z5298 u87 87),Z1959,Z1959⟩,⟨Z2714,(R Z6318 u80 80),Z2714,Z2714⟩,⟨Z3644,(R (R Z7192 u80 80) u94 94),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3886,(R (R (R Z7450 u47 47) u80 80) u94 94),(R u65 Z34 65)⟩,⟨Z1077,(R (R Z4858 u78 78) u127 127),Z1077,Z1077⟩,⟨(R u121 Z2125 121),(R Z5573 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2921 57),(R (R Z6692 u46 46) u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z257,Z4143,(R (R (R Z7763 u46 46) u47 47) u94 94),Z257⟩,⟨(R u95 (R u91 Z1385 91) 95),(R (R Z4970 u79 79) u93 93),(R u95 (R u91 Z1385 91) 95),(R u95 (R u91 Z1385 91) 95)⟩,⟨(R (R Z2321 u47 47) u61 61),Z5804,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6910,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z506,Z4528,Z506,Z506⟩,⟨Z1817,(R Z5128 u106 106),Z1817,Z1817⟩,⟨Z2607,(R Z6122 u88 88),Z2607,Z2607⟩,⟨Z3472,(R Z7074 u80 80),Z3472,Z3472⟩⟩,⟨⟨Z773,(R (R Z4751 u78 78) u87 87),Z773,Z773⟩,⟨Z1978,(R Z5337 u93 93),Z1978,Z1978⟩,⟨(R u117 Z2738 117),Z6382,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3713,(R Z7251 u94 94),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4005 u78 78),(R (R Z7484 u46 46) u80 80),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z4877 u78 78),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2213,Z5677,Z2213,Z2213⟩,⟨(R u121 Z2940 121),Z6746,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z333 u79 79) u87 87),(R Z4238 u87 87),(R (R Z7837 u46 46) u47 47),(R (R Z333 u79 79) u87 87)⟩,⟨Z1505,(R Z5008 u79 79),Z1505,Z1505⟩,⟨(R (R (R Z2397 u78 78) u106 106) u126 126),Z5838,(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R (R Z2397 u78 78) u106 106) u126 126)⟩,⟨Z3317,(R Z6938 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4585 u106 106) u127 127),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u68 Z1857 68),(R Z5191 u127 127),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2660,(R Z6193 u94 94),Z2660,Z2660⟩,⟨Z3545,(R Z7113 u88 88),Z3545,Z3545⟩⟩,⟨⟨Z882,(R (R (R Z4774 u78 78) u87 87) u106 106),Z882,Z882⟩,⟨Z2023,Z5393,Z2023,Z2023⟩,⟨(R u53 Z2757 53),(R Z6470 u88 88),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3762,(R (R Z7297 u80 80) u94 94),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4038 u78 78),(R Z7620 u47 47),(R u68 Z165 68)⟩,⟨Z1235,(R (R Z4897 u78 78) u127 127),Z1235,Z1235⟩,⟨Z2239,(R Z5746 u127 127),Z2239,Z2239⟩,⟨(R u121 Z2974 121),(R (R Z6789 u46 46) u80 80),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4303,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1700 65),(R Z5033 u79 79),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z5966,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3376,(R (R Z6997 u46 46) u94 94),Z3376,Z3376⟩⟩,⟨⟨Z614,Z4651,Z614,Z614⟩,⟨(R u117 Z1907 117),(R (R Z5248 u87 87) u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2680,Z6262,Z2680,Z2680⟩,⟨Z3589,(R Z7160 u47 47),Z3589,Z3589⟩⟩,⟨⟨Z924,(R Z4794 u78 78),Z924,Z924⟩,⟨Z2052,(R Z5524 u93 93),Z2052,Z2052⟩,⟨(R u53 Z2808 53),(R Z6541 u94 94),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3806,(R Z7357 u94 94),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3874,(R (R Z7428 u80 80) u88 88),(R u1 Z18 1)⟩,⟨(R u68 Z1006 68),(R Z4843 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2079,(R Z5556 u93 93),Z2079,Z2079⟩,⟨Z2891,Z6634,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z212 65),(R Z4108 u79 79),(R (R Z7720 u47 47) u92 92),(R u65 Z212 65)⟩,⟨Z1313,(R (R Z4933 u79 79) u87 87),Z1313,Z1313⟩,⟨Z2278,(R Z5776 u106 106),Z2278,Z2278⟩,⟨(R Z3073 u64 64),(R Z6891 u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z461,(R Z4412 u93 93),Z461,Z461⟩,⟨Z1776,Z5081,Z1776,Z1776⟩,⟨Z2560,Z6070,Z2560,Z2560⟩,⟨Z3430,(R Z7056 u88 88),Z3430,Z3430⟩⟩,⟨⟨Z706,(R Z4728 u127 127),Z706,Z706⟩,⟨Z1964,(R Z5303 u87 87),Z1964,Z1964⟩,⟨Z2718,(R (R Z6334 u46 46) u80 80),Z2718,Z2718⟩,⟨Z3672,(R Z7197 u80 80),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z3980 u78 78),(R Z7463 u80 80),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1090,(R (R Z4862 u78 78) u106 106),Z1090,Z1090⟩,⟨Z2140,(R Z5578 u93 93),Z2140,Z2140⟩,⟨(R u57 Z2928 57),(R Z6719 u88 88),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z276 u78 78),Z4175,Z7801,(R Z276 u78 78)⟩,⟨Z1409,(R (R Z4974 u79 79) u93 93),Z1409,Z1409⟩,⟨Z2328,Z5811,Z2328,Z2328⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R Z6917 u80 80),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4556 u106 106),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u4 Z1827 4),(R Z5150 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2611,Z6138,Z2611,Z2611⟩,⟨Z3491,(R (R Z7079 u47 47) u80 80),Z3491,Z3491⟩⟩,⟨⟨(R Z783 u32 32),(R Z4757 u78 78),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z2001 u47 47),Z5360,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2743 117),(R Z6402 u88 88),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3729,(R Z7268 u46 46),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4012 u78 78) u106 106),(R Z7510 u88 88),(R u4 Z145 4)⟩,⟨(R Z1150 u31 31),(R (R Z4882 u78 78) u127 127),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z2220,Z5695,Z2220,Z2220⟩,⟨(R u121 Z2945 121),(R Z6764 u80 80),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4250 u87 87) u127 127),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u62 Z1509 62),(R (R Z5013 u79 79) u106 106),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2428,(R Z5846 u127 127),Z2428,Z2428⟩,⟨Z3331,(R (R Z6943 u47 47) u80 80),Z3331,Z3331⟩⟩,⟨⟨(R u4 Z566 4),Z4600,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u68 Z1863 68),(R (R Z5207 u87 87) u127 127),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2665,Z6210,Z2665,Z2665⟩,⟨Z3550,(R Z7122 u92 92),Z3550,Z3550⟩⟩,⟨⟨Z895,(R (R Z4778 u78 78) u87 87),Z895,Z895⟩,⟨Z2027,Z5404,Z2027,Z2027⟩,⟨(R u62 (R u53 Z2761 53) 62),(R (R Z6493 u92 92) u94 94),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩,⟨Z3778,(R Z7302 u80 80),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4047 u78 78) u127 127),(R (R Z7644 u88 88) u94 94),(R u68 Z169 68)⟩,⟨(R Z1256 u27 27),(R (R Z4904 u79 79) u87 87),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2243,(R Z5755 u106 106),Z2243,Z2243⟩,⟨Z2999,(R (R Z6819 u88 88) u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z415 65),(R Z4375 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1720,(R Z5043 u79 79),Z1720,Z1720⟩,⟨Z2485,(R Z5986 u92 92),Z2485,Z2485⟩,⟨Z3384,(R Z7018 u46 46),Z3384,Z3384⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4672 u127 127),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u117 Z1914 117),(R (R Z5270 u87 87) u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2689,(R Z6278 u46 46),Z2689,Z2689⟩,⟨Z3595,(R Z7170 u47 47),Z3595,Z3595⟩⟩,⟨⟨(R Z942 u27 27),(R (R Z4814 u78 78) u93 93),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z2057,(R Z5528 u93 93),Z2057,Z2057⟩,⟨(R u53 Z2818 53),(R Z6549 u94 94),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3828,Z7372,Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3835,(R Z7389 u47 47),(R u1 Z7 1)⟩,⟨(R u4 Z973 4),(R (R Z4819 u78 78) u93 93),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2062,(R Z5538 u93 93),Z2062,Z2062⟩,⟨(R u117 Z2833 117),(R (R Z6557 u47 47) u94 94),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4067 u79 79) u93 93),(R (R (R Z7649 u47 47) u88 88) u94 94),(R u68 Z174 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4912 u79 79),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2256,(R Z5761 u106 106),Z2256,Z2256⟩,⟨(R u57 Z3011 57),(R Z6843 u94 94),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4388 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1734,(R Z5051 u79 79),Z1734,Z1734⟩,⟨(R u128 Z2494 128),Z6006,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3412,(R Z7028 u47 47),Z3412,Z3412⟩⟩,⟨⟨Z654,(R Z4692 u127 127),Z654,Z654⟩,⟨(R Z1945 u46 46),(R (R Z5284 u87 87) u127 127),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2697,(R Z6294 u80 80),Z2697,Z2697⟩,⟨Z3632,Z7180,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3879,(R (R (R Z7440 u46 46) u80 80) u92 92),(R u65 Z27 65)⟩,⟨(R u53 Z1036 53),(R (R Z4849 u78 78) u106 106),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u57 Z2086 57),(R (R Z5565 u93 93) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u128 Z2902 128),(R Z6658 u46 46),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z225,(R (R Z4119 u79 79) u127 127),(R Z7743 u94 94),Z225⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z4945 u79 79),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2293,(R Z5783 u106 106),Z2293,Z2293⟩,⟨(R u128 Z3084 128),(R Z6898 u47 47),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R Z487 u78 78),Z4496,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1791,(R Z5107 u93 93),Z1791,Z1791⟩,⟨Z2597,(R Z6090 u47 47),Z2597,Z2597⟩,⟨Z3456,(R Z7064 u46 46),Z3456,Z3456⟩⟩,⟨⟨(R (R Z730 u31 31) u47 47),(R (R (R Z4741 u78 78) u79 79) u106 106),(R (R Z730 u31 31) u47 47),(R (R Z730 u31 31) u47 47)⟩,⟨Z1971,(R Z5328 u93 93),Z1971,Z1971⟩,⟨(R u53 Z2726 53),(R Z6354 u88 88),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3684,Z7220,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z88,(R Z3987 u78 78),(R Z7472 u80 80),Z88⟩,⟨Z1108,(R Z4869 u78 78),Z1108,Z1108⟩,⟨Z2160,(R Z5663 u106 106),Z2160,Z2160⟩,⟨(R u121 Z2933 121),(R Z6733 u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z289,(R Z4206 u87 87),(R (R Z7812 u46 46) u47 47),Z289⟩,⟨(R Z1420 u32 32),(R Z4993 u79 79),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2342,Z5825,Z2342,Z2342⟩,⟨(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),Z6925,(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4570 u106 106),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u4 Z1836 4),Z5166,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2639,(R Z6154 u46 46),Z2639,Z2639⟩,⟨Z3501,Z7089,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z840 65),(R Z4762 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2011,(R Z5377 u106 106),Z2011,Z2011⟩,⟨(R u117 Z2750 117),(R Z6434 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3738,(R Z7280 u47 47),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4027 u78 78),(R Z7553 u46 46),(R u4 Z157 4)⟩,⟨Z1183,(R (R Z4888 u78 78) u127 127),Z1183,Z1183⟩,⟨Z2226,(R Z5704 u127 127),Z2226,Z2226⟩,⟨(R u57 Z2950 57),(R Z6775 u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4274 u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1521 u32 32),(R Z5021 u79 79),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z5861 u127 127),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3353,(R Z6967 u46 46),Z3353,Z3353⟩⟩,⟨⟨Z599,Z4612,Z599,Z599⟩,⟨(R u53 Z1885 53),(R (R Z5227 u87 87) u93 93),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2670,Z6226,Z2670,Z2670⟩,⟨Z3568,(R (R Z7134 u47 47) u94 94),Z3568,Z3568⟩⟩,⟨⟨Z908,(R Z4787 u78 78),Z908,Z908⟩,⟨Z2033,(R Z5411 u127 127),Z2033,Z2033⟩,⟨(R u117 Z2783 117),(R Z6514 u92 92),(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3787,(R Z7321 u92 92),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3858,(R (R Z7401 u80 80) u94 94),(R u1 Z11 1)⟩,⟨(R u4 Z982 4),(R (R Z4823 u78 78) u93 93),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2068,(R (R Z5546 u93 93) u106 106),Z2068,Z2068⟩,⟨Z2871,Z6602,Z2871,Z2871⟩⟩,⟨⟨(R u1 Z181 1),(R (R Z4084 u79 79) u106 106),(R (R Z7678 u46 46) u88 88),(R u1 Z181 1)⟩,⟨Z1294,(R (R Z4921 u79 79) u87 87),Z1294,Z1294⟩,⟨Z2266,(R Z5768 u106 106),Z2266,Z2266⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6858,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z436,(R Z4398 u93 93),Z436,Z436⟩,⟨Z1750,(R Z5061 u87 87),Z1750,Z1750⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6022,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3418,(R Z7038 u80 80),Z3418,Z3418⟩⟩,⟨⟨Z660,(R Z4717 u127 127),Z660,Z660⟩,⟨(R Z1950 u46 46),(R Z5294 u87 87),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2707,(R (R Z6306 u80 80) u92 92),Z2707,Z2707⟩,⟨Z3639,(R Z7185 u47 47),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3883,(R (R Z7447 u80 80) u94 94),(R u65 Z31 65)⟩,⟨(R u117 Z1059 117),(R Z4853 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u57 Z2095 57),(R Z5569 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2917 57),(R Z6678 u47 47),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z249,Z4127,(R (R Z7755 u46 46) u94 94),Z249⟩,⟨(R u95 (R u91 Z1378 91) 95),(R (R Z4967 u79 79) u93 93),(R u95 (R u91 Z1378 91) 95),(R u95 (R u91 Z1378 91) 95)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z5793,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3092,(R Z6906 u92 92),Z3092,Z3092⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4509 u127 127),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1814,(R Z5111 u93 93),Z1814,Z1814⟩,⟨Z2601,(R Z6110 u80 80),Z2601,Z2601⟩,⟨Z3469,(R (R Z7070 u80 80) u88 88),Z3469,Z3469⟩⟩,⟨⟨Z765,(R (R Z4747 u78 78) u79 79),Z765,Z765⟩,⟨Z1975,(R Z5333 u93 93),Z1975,Z1975⟩,⟨(R u53 Z2735 53),Z6370,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3696,(R Z7243 u92 92),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z3995 u78 78) u93 93),(R (R Z7479 u46 46) u80 80),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1125 u88 88),(R Z4873 u78 78),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2198,(R Z5668 u106 106),Z2198,Z2198⟩,⟨(R u121 Z2937 121),Z6742,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R Z4228 u87 87),(R Z7833 u46 46),(R (R Z328 u79 79) u87 87)⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R Z5002 u79 79) u106 106),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2347,Z5832,Z2347,Z2347⟩,⟨(R u128 (R u96 Z3309 96) 128),(R (R Z6934 u80 80) u88 88),(R u128 (R u96 Z3309 96) 128),(R u128 (R u96 Z3309 96) 128)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4577 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u68 Z1851 68),Z5183,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2648,(R Z6174 u80 80),Z2648,Z2648⟩,⟨Z3531,(R Z7103 u46 46),Z3531,Z3531⟩⟩,⟨⟨Z859,(R (R Z4767 u78 78) u127 127),Z859,Z859⟩,⟨Z2016,Z5384,Z2016,Z2016⟩,⟨(R u53 Z2754 53),(R (R Z6454 u88 88) u94 94),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3758,(R Z7290 u47 47),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4034 u78 78),(R Z7586 u92 92),(R u68 Z162 68)⟩,⟨Z1205,(R (R Z4893 u78 78) u127 127),Z1205,Z1205⟩,⟨Z2236,Z5718,Z2236,Z2236⟩,⟨(R u57 Z2954 57),(R (R Z6783 u80 80) u94 94),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4300,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u65 Z1692 65),(R Z5029 u79 79),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2472,(R Z5914 u94 94),Z2472,Z2472⟩,⟨Z3372,(R Z6985 u92 92),Z3372,Z3372⟩⟩,⟨⟨Z607,Z4632,Z607,Z607⟩,⟨(R u117 Z1900 117),(R (R Z5231 u87 87) u93 93),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2677,(R Z6250 u92 92),Z2677,Z2677⟩,⟨Z3585,(R Z7149 u47 47),Z3585,Z3585⟩⟩,⟨⟨Z915,(R Z4791 u78 78),Z915,Z915⟩,⟨Z2044,(R Z5521 u93 93),Z2044,Z2044⟩,⟨(R Z2805 u126 126),(R Z6526 u92 92),(R Z2805 u126 126),(R Z2805 u126 126)⟩,⟨Z3800,(R (R Z7340 u47 47) u88 88),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3866,(R (R Z7419 u46 46) u80 80),(R u1 Z15 1)⟩,⟨(R u4 Z989 4),(R Z4840 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2073,(R Z5553 u93 93),Z2073,Z2073⟩,⟨(R Z2881 u64 64),(R Z6618 u47 47),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4100 u79 79),(R (R Z7692 u92 92) u94 94),(R u65 Z206 65)⟩,⟨Z1305,(R (R Z4928 u79 79) u87 87),Z1305,Z1305⟩,⟨Z2274,(R (R Z5773 u106 106) u127 127),Z2274,Z2274⟩,⟨Z3052,(R (R Z6878 u46 46) u47 47),Z3052,Z3052⟩⟩,⟨⟨Z453,(R Z4407 u93 93),Z453,Z453⟩,⟨(R Z1763 u106 106),Z5076,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6050,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3425,(R Z7049 u46 46),Z3425,Z3425⟩⟩,⟨⟨Z669,(R Z4725 u127 127),Z669,Z669⟩,⟨Z1961,(R Z5299 u87 87),Z1961,Z1961⟩,⟨Z2715,(R Z6322 u80 80),Z2715,Z2715⟩,⟨Z3647,(R Z7194 u80 80),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z3894 u78 78),(R (R Z7451 u80 80) u94 94),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1079,(R (R Z4859 u78 78) u106 106),Z1079,Z1079⟩,⟨(R u121 Z2126 121),(R Z5574 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2922 57),(R Z6694 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z264,(R Z4150 u106 106),(R (R Z7764 u46 46) u94 94),Z264⟩,⟨(R u95 (R u91 Z1386 91) 95),(R (R Z4971 u79 79) u93 93),(R u95 (R u91 Z1386 91) 95),(R u95 (R u91 Z1386 91) 95)⟩,⟨Z2322,(R Z5806 u127 127),Z2322,Z2322⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),Z6911,(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z514 u27 27),Z4532,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1818,Z5132,Z1818,Z1818⟩,⟨Z2608,(R Z6126 u92 92),Z2608,Z2608⟩,⟨Z3475,(R Z7076 u80 80),Z3475,Z3475⟩⟩,⟨⟨(R Z779 u32 32),(R Z4752 u78 78),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1984,(R (R Z5339 u93 93) u127 127),Z1984,Z1984⟩,⟨(R u117 Z2740 117),(R Z6386 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3719,(R (R Z7253 u46 46) u94 94),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4007 u78 78),(R (R Z7486 u47 47) u80 80),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1130,(R Z4878 u78 78),Z1130,Z1130⟩,⟨(R Z2215 u47 47),(R Z5679 u127 127),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2942 121),Z6748,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z334,(R Z4239 u87 87),(R Z7838 u46 46),Z334⟩,⟨Z1506,(R Z5009 u79 79),Z1506,Z1506⟩,⟨(R (R Z2398 u78 78) u126 126),Z5839,(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,⟨Z3319,(R Z6939 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4587 u106 106) u127 127),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u68 Z1859 68),(R (R Z5194 u87 87) u93 93),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2661,(R Z6194 u94 94),Z2661,Z2661⟩,⟨Z3546,(R (R Z7114 u46 46) u88 88),Z3546,Z3546⟩⟩,⟨⟨Z885,(R (R Z4775 u78 78) u87 87),Z885,Z885⟩,⟨Z2024,(R Z5396 u127 127),Z2024,Z2024⟩,⟨(R u62 (R u53 Z2758 53) 62),(R Z6474 u88 88),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩,⟨Z3763,(R Z7299 u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4039 u78 78),(R Z7624 u47 47),(R u68 Z166 68)⟩,⟨(R u57 Z1242 57),(R Z4898 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2240,Z5747,Z2240,Z2240⟩,⟨(R u121 Z2976 121),(R (R Z6790 u47 47) u80 80),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4310 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1703 65),(R (R Z5035 u79 79) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5970 u80 80),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3378,(R (R Z6998 u47 47) u94 94),Z3378,Z3378⟩⟩,⟨⟨Z615,Z4652,Z615,Z615⟩,⟨(R u117 Z1909 117),(R Z5252 u87 87),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2681,Z6266,Z2681,Z2681⟩,⟨Z3591,(R Z7163 u46 46),Z3591,Z3591⟩⟩,⟨⟨(R Z938 u27 27),(R Z4795 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z2053,(R Z5525 u93 93),Z2053,Z2053⟩,⟨(R u53 Z2809 53),(R Z6542 u94 94),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3823,(R (R Z7358 u46 46) u94 94),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R (R (R Z7430 u46 46) u80 80) u88 88),(R u65 Z20 65)⟩,⟨(R u68 Z1012 68),(R Z4844 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2080,(R Z5559 u93 93),Z2080,Z2080⟩,⟨(R u128 Z2893 128),(R Z6638 u46 46),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4109 u79 79),(R (R Z7723 u46 46) u92 92),(R u65 Z213 65)⟩,⟨Z1322,(R (R Z4934 u79 79) u87 87),Z1322,Z1322⟩,⟨(R Z2289 u106 106),(R (R Z5778 u106 106) u127 127),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3074 u64 64),Z6893,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z462,(R (R Z4418 u93 93) u127 127),Z462,Z462⟩,⟨Z1782,Z5085,Z1782,Z1782⟩,⟨Z2576,Z6074,Z2576,Z2576⟩,⟨Z3445,(R Z7057 u92 92),Z3445,Z3445⟩⟩,⟨⟨Z707,(R (R Z4733 u78 78) u79 79),Z707,Z707⟩,⟨Z1965,(R (R Z5306 u87 87) u127 127),Z1965,Z1965⟩,⟨(R u53 Z2721 53),(R (R Z6336 u46 46) u80 80),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3675,(R (R Z7198 u46 46) u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z3982 u78 78) u87 87),(R (R Z7464 u46 46) u80 80),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1093,(R (R Z4863 u78 78) u106 106),Z1093,Z1093⟩,⟨Z2151,(R (R Z5580 u93 93) u127 127),Z2151,Z2151⟩,⟨(R (R u57 Z2929 57) u61 61),(R Z6721 u94 94),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨Z277,(R Z4186 u127 127),Z7803,Z277⟩,⟨Z1410,(R (R Z4975 u79 79) u93 93),Z1410,Z1410⟩,⟨Z2330,(R Z5813 u127 127),Z2330,Z2330⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R Z6920 u88 88),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨(R u91 Z522 91),(R Z4561 u106 106),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u4 Z1828 4),(R (R Z5156 u106 106) u127 127),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2613,Z6140,Z2613,Z2613⟩,⟨Z3493,(R Z7080 u80 80),Z3493,Z3493⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4758 u78 78) u106 106),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z2003 u47 47),Z5370,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2744 117),(R Z6409 u94 94),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3732,(R Z7269 u47 47),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4016 u78 78),(R Z7516 u92 92),(R u4 Z153 4)⟩,⟨(R Z1151 u31 31),(R Z4883 u78 78),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2222,(R Z5697 u127 127),Z2222,Z2222⟩,⟨Z2946,(R Z6767 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z341 4),(R Z4258 u93 93),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u62 Z1510 62),(R (R Z5014 u79 79) u106 106),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2429,(R Z5849 u127 127),Z2429,Z2429⟩,⟨Z3337,(R Z6944 u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u68 Z574 68),Z4604,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u68 Z1864 68),(R (R Z5223 u87 87) u93 93),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2666,Z6214,Z2666,Z2666⟩,⟨Z3551,(R Z7123 u92 92),Z3551,Z3551⟩⟩,⟨⟨Z897,(R (R Z4780 u78 78) u87 87),Z897,Z897⟩,⟨Z2028,Z5405,Z2028,Z2028⟩,⟨(R u62 (R u53 Z2762 53) 62),(R (R Z6494 u92 92) u94 94),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩,⟨Z3780,(R (R Z7303 u46 46) u80 80),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4048 u78 78) u127 127),(R (R Z7645 u88 88) u94 94),(R u68 Z170 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z4905 u79 79),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2245,(R Z5756 u106 106),Z2245,Z2245⟩,⟨(R u57 Z3000 57),(R (R Z6825 u46 46) u88 88),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4376 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1723,(R (R Z5046 u79 79) u127 127),Z1723,Z1723⟩,⟨(R u128 Z2486 128),(R Z5989 u94 94),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3385,(R Z7019 u47 47),Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u93 93),Z4679,(R (R (R Z648 u78 78) u79 79) u93 93),(R (R (R Z648 u78 78) u79 79) u93 93)⟩,⟨(R u117 Z1917 117),(R (R Z5271 u87 87) u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2690,(R Z6280 u46 46),Z2690,Z2690⟩,⟨Z3596,(R Z7173 u80 80),Z3596,Z3596⟩⟩,⟨⟨(R u91 Z952 91),(R (R Z4815 u78 78) u93 93),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z2058,(R Z5529 u93 93),Z2058,Z2058⟩,⟨(R u53 Z2819 53),(R Z6550 u94 94),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3829,(R Z7379 u46 46),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3837,(R (R Z7392 u46 46) u47 47),(R u1 Z8 1)⟩,⟨(R u4 Z976 4),(R (R Z4820 u78 78) u93 93),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2065,(R (R Z5543 u93 93) u106 106),Z2065,Z2065⟩,⟨(R u117 Z2835 117),(R (R Z6558 u47 47) u94 94),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z175,(R (R Z4068 u79 79) u93 93),(R (R Z7650 u88 88) u94 94),Z175⟩,⟨Z1288,(R Z4915 u79 79),Z1288,Z1288⟩,⟨Z2258,(R Z5764 u106 106),Z2258,Z2258⟩,⟨(R u57 Z3013 57),(R (R Z6844 u46 46) u94 94),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4392 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1735,(R (R Z5053 u79 79) u127 127),Z1735,Z1735⟩,⟨(R u128 Z2497 128),Z6010,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3413,(R (R Z7031 u46 46) u47 47),Z3413,Z3413⟩⟩,⟨⟨Z655,(R Z4705 u127 127),Z655,Z655⟩,⟨(R Z1946 u46 46),(R Z5288 u87 87),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2699,(R Z6298 u80 80),Z2699,Z2699⟩,⟨Z3633,Z7181,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3880,(R (R (R Z7441 u47 47) u80 80) u92 92),(R u65 Z28 65)⟩,⟨(R u53 Z1038 53),(R Z4850 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u57 Z2089 57),(R Z5566 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2908 u88 88),(R Z6662 u47 47),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z228,(R (R Z4120 u79 79) u127 127),(R (R Z7744 u46 46) u94 94),Z228⟩,⟨(R Z1338 u92 92),(R Z4948 u79 79),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R Z2294 u106 106),(R (R Z5785 u106 106) u127 127),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3086,(R Z6902 u80 80),Z3086,Z3086⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4499,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1802,(R Z5108 u93 93),Z1802,Z1802⟩,⟨Z2598,Z6094,Z2598,Z2598⟩,⟨Z3458,(R Z7065 u47 47),Z3458,Z3458⟩⟩,⟨⟨Z759,(R (R Z4742 u78 78) u79 79),Z759,Z759⟩,⟨Z1972,(R Z5329 u93 93),Z1972,Z1972⟩,⟨(R u53 Z2728 53),(R Z6358 u92 92),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3686,(R Z7224 u47 47),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z3988 u78 78),(R Z7474 u80 80),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1121,(R Z4870 u78 78),Z1121,Z1121⟩,⟨(R Z2161 u46 46),(R Z5665 u106 106),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2934 121),Z6734,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z301,(R Z4212 u87 87),(R Z7823 u46 46),Z301⟩,⟨Z1453,(R Z4998 u79 79),Z1453,Z1453⟩,⟨Z2344,(R Z5827 u127 127),Z2344,Z2344⟩,⟨(R (R (R Z3237 u31 31) u47 47) u61 61),Z6926,(R (R (R Z3237 u31 31) u47 47) u61 61),(R (R (R Z3237 u31 31) u47 47) u61 61)⟩⟩,⟨⟨Z546,(R Z4572 u106 106),Z546,Z546⟩,⟨(R u4 Z1837 4),Z5168,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2644,(R Z6158 u47 47),Z2644,Z2644⟩,⟨Z3503,(R Z7091 u46 46),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z843 65),(R Z4763 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2012,(R Z5378 u106 106),Z2012,Z2012⟩,⟨(R u117 Z2751 117),Z6442,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3739,(R Z7283 u46 46),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4028 u78 78),(R (R Z7567 u88 88) u92 92),(R u4 Z158 4)⟩,⟨Z1186,(R Z4889 u78 78),Z1186,Z1186⟩,⟨Z2228,(R Z5706 u127 127),Z2228,Z2228⟩,⟨(R u62 (R u57 Z2951 57) 62),(R Z6776 u47 47),(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4275 u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u1 Z1663 1),(R Z5025 u79 79),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z5865 u127 127),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3355,(R (R Z6972 u88 88) u94 94),Z3355,Z3355⟩⟩,⟨⟨Z602,(R Z4617 u127 127),Z602,Z602⟩,⟨(R u53 Z1887 53),(R (R Z5228 u87 87) u93 93),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2671,(R Z6234 u80 80),Z2671,Z2671⟩,⟨Z3581,(R Z7135 u94 94),Z3581,Z3581⟩⟩,⟨⟨Z911,(R Z4788 u78 78),Z911,Z911⟩,⟨Z2035,Z5412,Z2035,Z2035⟩,⟨(R u117 Z2785 117),(R (R Z6518 u46 46) u92 92),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3789,(R Z7322 u94 94),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3859,(R (R Z7407 u46 46) u80 80),(R u1 Z12 1)⟩,⟨(R u4 Z984 4),(R (R (R Z4825 u78 78) u93 93) u127 127),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2070,(R (R Z5547 u93 93) u106 106),Z2070,Z2070⟩,⟨Z2875,Z6606,Z2875,Z2875⟩⟩,⟨⟨(R u1 Z182 1),(R Z4088 u79 79),(R (R Z7679 u47 47) u88 88),(R u1 Z182 1)⟩,⟨Z1299,(R (R (R Z4923 u79 79) u87 87) u93 93),Z1299,Z1299⟩,⟨Z2267,(R Z5769 u106 106),Z2267,Z2267⟩,⟨(R u121 Z3039 121),(R Z6859 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z440,(R Z4400 u93 93),Z440,Z440⟩,⟨(R Z1760 u106 106),(R Z5067 u87 87),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6034,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3420,(R Z7042 u92 92),Z3420,Z3420⟩⟩,⟨⟨Z663,(R Z4718 u127 127),Z663,Z663⟩,⟨Z1952,(R Z5295 u87 87),Z1952,Z1952⟩,⟨Z2710,(R (R Z6309 u80 80) u94 94),Z2710,Z2710⟩,⟨Z3641,(R (R Z7190 u80 80) u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3884,(R (R Z7448 u80 80) u94 94),(R u65 Z32 65)⟩,⟨(R (R Z1070 u87 87) u93 93),(R Z4855 u78 78),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R u121 Z2121 121),(R (R Z5571 u93 93) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2918 57),Z6682,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z250,(R Z4134 u93 93),(R (R Z7756 u47 47) u94 94),Z250⟩,⟨(R u95 (R u91 Z1379 91) 95),(R (R Z4968 u79 79) u93 93),(R u95 (R u91 Z1379 91) 95),(R u95 (R u91 Z1379 91) 95)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R Z5795 u127 127),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨(R u128 Z3095 128),(R Z6907 u94 94),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨Z493,(R Z4516 u106 106),Z493,Z493⟩,⟨Z1815,(R Z5112 u93 93),Z1815,Z1815⟩,⟨Z2602,Z6114,Z2602,Z2602⟩,⟨Z3470,(R (R Z7071 u80 80) u92 92),Z3470,Z3470⟩⟩,⟨⟨Z767,(R (R Z4748 u78 78) u79 79),Z767,Z767⟩,⟨Z1976,(R Z5335 u93 93),Z1976,Z1976⟩,⟨(R (R u53 Z2736 53) u61 61),Z6374,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3707,(R (R Z7244 u46 46) u92 92),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z3996 u78 78) u93 93),(R (R Z7480 u47 47) u80 80),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z4875 u78 78) u127 127),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R Z2210 u47 47),(R Z5669 u106 106),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2938 121),(R Z6744 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4231 u87 87),(R Z7834 u47 47),(R Z329 u79 79)⟩,⟨(R Z1472 u61 61),(R Z5003 u79 79),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2376,(R Z5834 u127 127),Z2376,Z2376⟩,⟨(R u128 (R u96 Z3310 96) 128),(R (R Z6935 u80 80) u92 92),(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4578 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u68 Z1853 68),Z5184,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2649,Z6182,Z2649,Z2649⟩,⟨Z3534,(R (R Z7107 u88 88) u92 92),Z3534,Z3534⟩⟩,⟨⟨Z864,(R (R Z4768 u78 78) u87 87),Z864,Z864⟩,⟨Z2021,Z5385,Z2021,Z2021⟩,⟨(R u62 (R u53 Z2755 53) 62),(R (R Z6456 u88 88) u94 94),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩,⟨Z3759,(R (R Z7295 u80 80) u88 88),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4035 u78 78),(R (R Z7593 u46 46) u94 94),(R u68 Z163 68)⟩,⟨(R Z1207 u32 32),(R Z4894 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2237,(R Z5724 u127 127),Z2237,Z2237⟩,⟨(R u57 Z2955 57),(R Z6787 u80 80),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4301,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u65 Z1694 65),(R Z5030 u79 79),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z5958,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3373,(R (R Z6989 u47 47) u92 92),Z3373,Z3373⟩⟩,⟨⟨Z609,Z4636,Z609,Z609⟩,⟨(R u117 Z1903 117),(R (R Z5232 u87 87) u93 93),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2678,(R Z6253 u94 94),Z2678,Z2678⟩,⟨Z3586,(R Z7154 u46 46),Z3586,Z3586⟩⟩,⟨⟨Z916,(R Z4792 u78 78),Z916,Z916⟩,⟨Z2046,(R (R Z5522 u93 93) u106 106),Z2046,Z2046⟩,⟨Z2806,(R Z6537 u94 94),Z2806,Z2806⟩,⟨Z3801,(R (R Z7343 u92 92) u94 94),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3868,(R (R Z7420 u47 47) u80 80),(R u1 Z16 1)⟩,⟨(R u4 Z990 4),(R Z4841 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2077,(R Z5554 u93 93),Z2077,Z2077⟩,⟨(R Z2883 u64 64),Z6622,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4101 u79 79),(R (R Z7695 u92 92) u94 94),(R u65 Z207 65)⟩,⟨Z1310,(R (R Z4929 u79 79) u87 87),Z1310,Z1310⟩,⟨Z2275,(R Z5774 u106 106),Z2275,Z2275⟩,⟨Z3060,(R Z6879 u46 46),Z3060,Z3060⟩⟩,⟨⟨Z456,(R Z4408 u93 93),Z456,Z456⟩,⟨(R Z1764 u106 106),(R Z5078 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6054 u88 88),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3427,(R Z7050 u47 47),Z3427,Z3427⟩⟩,⟨⟨(R Z675 u46 46),(R Z4726 u127 127),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1962,(R Z5300 u87 87),Z1962,Z1962⟩,⟨Z2716,(R Z6326 u80 80),Z2716,Z2716⟩,⟨Z3651,(R Z7195 u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z3976 u78 78) u79 79),(R Z7461 u80 80),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1087,(R (R Z4860 u78 78) u106 106),Z1087,Z1087⟩,⟨(R u121 Z2128 121),(R (R Z5576 u93 93) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2926 57),(R Z6702 u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z270,Z4163,(R (R Z7766 u47 47) u94 94),Z270⟩,⟨(R u91 Z1387 91),(R (R Z4972 u79 79) u93 93),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2323,Z5808,Z2323,Z2323⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z6913 u46 46),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z515,(R Z4551 u127 127),Z515,Z515⟩,⟨(R u4 Z1822 4),Z5134,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2609,(R Z6129 u94 94),Z2609,Z2609⟩,⟨Z3488,(R Z7077 u80 80),Z3488,Z3488⟩⟩,⟨⟨Z780,(R (R Z4754 u78 78) u93 93),Z780,Z780⟩,⟨(R Z1998 u47 47),(R Z5353 u106 106),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2741 117),(R Z6390 u47 47),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3725,(R (R Z7254 u47 47) u94 94),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),(R Z4008 u78 78),(R (R Z7501 u88 88) u92 92),(R u4 Z143 4)⟩,⟨Z1132,(R Z4879 u78 78),Z1132,Z1132⟩,⟨Z2216,Z5693,Z2216,Z2216⟩,⟨(R u121 Z2943 121),(R Z6749 u80 80),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4240 u87 87),(R (R Z7843 u46 46) u47 47),(R u4 Z335 4)⟩,⟨(R u62 Z1507 62),(R (R Z5011 u79 79) u127 127),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),(R Z5842 u127 127),(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,⟨Z3321,(R Z6940 u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4588 u106 106) u127 127),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u68 Z1860 68),(R Z5196 u87 87),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2662,Z6202,Z2662,Z2662⟩,⟨Z3547,(R (R Z7115 u47 47) u88 88),Z3547,Z3547⟩⟩,⟨⟨Z887,(R (R Z4776 u78 78) u87 87),Z887,Z887⟩,⟨Z2025,(R Z5402 u127 127),Z2025,Z2025⟩,⟨(R u53 Z2759 53),(R (R Z6478 u46 46) u88 88),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3775,(R Z7300 u80 80),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4040 u78 78),(R (R (R Z7633 u88 88) u92 92) u94 94),(R u68 Z167 68)⟩,⟨(R u57 Z1253 57),(R (R Z4900 u78 78) u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2241,(R Z5749 u127 127),Z2241,Z2241⟩,⟨(R u121 Z2981 121),(R Z6791 u80 80),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4373 u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1706,(R Z5038 u79 79),Z1706,Z1706⟩,⟨Z2481,Z5974,Z2481,Z2481⟩,⟨Z3380,Z7009,Z3380,Z3380⟩⟩,⟨⟨Z621,Z4656,Z621,Z621⟩,⟨(R u117 Z1911 117),(R (R Z5257 u87 87) u127 127),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2683,Z6270,Z2683,Z2683⟩,⟨Z3593,(R (R Z7167 u46 46) u47 47),Z3593,Z3593⟩⟩,⟨⟨Z940,(R Z4796 u78 78),Z940,Z940⟩,⟨Z2055,(R Z5526 u93 93),Z2055,Z2055⟩,⟨(R u53 Z2810 53),(R Z6545 u94 94),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3826,(R (R Z7359 u47 47) u94 94),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3876,(R (R (R Z7431 u47 47) u80 80) u88 88),(R u65 Z21 65)⟩,⟨Z1023,(R Z4845 u78 78),Z1023,Z1023⟩,⟨Z2081,(R Z5560 u93 93),Z2081,Z2081⟩,⟨(R u128 Z2896 128),(R Z6642 u47 47),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4112 u79 79),(R (R Z7724 u47 47) u92 92),(R u65 Z214 65)⟩,⟨Z1334,(R (R (R Z4936 u79 79) u87 87) u127 127),Z1334,Z1334⟩,⟨(R Z2290 u106 106),(R Z5779 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3075 u64 64),Z6894,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z464,(R (R Z4420 u93 93) u127 127),Z464,Z464⟩,⟨Z1787,(R Z5087 u127 127),Z1787,Z1787⟩,⟨Z2581,Z6078,Z2581,Z2581⟩,⟨Z3446,(R Z7058 u94 94),Z3446,Z3446⟩⟩,⟨⟨Z710,(R (R (R Z4734 u78 78) u79 79) u87 87),Z710,Z710⟩,⟨Z1966,(R Z5307 u87 87),Z1966,Z1966⟩,⟨(R u53 Z2722 53),(R (R Z6338 u47 47) u80 80),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3677,(R (R Z7199 u47 47) u80 80),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z3984 u78 78) u87 87),(R Z7466 u80 80),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1098,(R (R Z4864 u78 78) u106 106),Z1098,Z1098⟩,⟨Z2152,(R Z5581 u93 93),Z2152,Z2152⟩,⟨(R u121 Z2930 121),Z6725,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4190 u87 87),(R Z7804 u46 46),(R Z279 u78 78)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z4976 u79 79) u93 93),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2332,(R Z5815 u127 127),Z2332,Z2332⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z6921 u92 92),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z523,(R Z4563 u106 106),Z523,Z523⟩,⟨(R u4 Z1831 4),Z5159,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2623,Z6142,Z2623,Z2623⟩,⟨Z3495,(R Z7083 u88 88),Z3495,Z3495⟩⟩,⟨⟨(R u1 Z814 1),(R Z4759 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2007,(R Z5373 u106 106),Z2007,Z2007⟩,⟨(R u117 Z2745 117),(R Z6410 u94 94),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3733,(R Z7274 u46 46),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4021 u78 78),(R Z7520 u92 92),(R u4 Z154 4)⟩,⟨(R Z1153 u31 31),(R Z4884 u78 78),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2223,Z5699,Z2223,Z2223⟩,⟨(R u62 (R u57 Z2947 57) 62),(R Z6768 u92 92),(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨(R u4 Z345 4),Z4266,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u62 Z1518 62),(R (R Z5017 u79 79) u106 106),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2432,(R Z5851 u127 127),Z2432,Z2432⟩,⟨Z3341,Z6952,Z3341,Z3341⟩⟩,⟨⟨(R u68 Z581 68),Z4607,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1865,(R (R Z5224 u87 87) u93 93),Z1865,Z1865⟩,⟨Z2667,(R Z6218 u46 46),Z2667,Z2667⟩,⟨Z3553,(R Z7131 u94 94),Z3553,Z3553⟩⟩,⟨⟨Z899,(R (R Z4781 u78 78) u87 87),Z899,Z899⟩,⟨Z2029,(R Z5407 u127 127),Z2029,Z2029⟩,⟨(R u53 Z2763 53),(R Z6502 u92 92),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3782,(R (R Z7304 u47 47) u80 80),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4056 u79 79) u87 87),(R (R Z7646 u88 88) u94 94),(R u68 Z171 68)⟩,⟨(R u121 Z1270 121),(R (R Z4907 u79 79) u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2248,(R Z5757 u106 106),Z2248,Z2248⟩,⟨(R u57 Z3001 57),(R (R Z6829 u92 92) u94 94),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4380 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1724,(R Z5047 u79 79),Z1724,Z1724⟩,⟨(R u128 Z2488 128),(R Z5990 u94 94),(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3386,(R Z7023 u46 46),Z3386,Z3386⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u93 93),(R Z4689 u127 127),(R (R (R Z649 u78 78) u79 79) u93 93),(R (R (R Z649 u78 78) u79 79) u93 93)⟩,⟨Z1924,(R (R (R Z5276 u87 87) u106 106) u127 127),Z1924,Z1924⟩,⟨Z2691,(R Z6282 u47 47),Z2691,Z2691⟩,⟨Z3601,(R Z7176 u88 88),Z3601,Z3601⟩⟩,⟨⟨(R u91 Z958 91),(R (R (R Z4816 u78 78) u93 93) u106 106),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2059,(R (R Z5531 u93 93) u127 127),Z2059,Z2059⟩,⟨(R u53 Z2820 53),(R (R Z6553 u46 46) u94 94),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3830,(R Z7384 u46 46),Z3830,Z3830⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31856 ok31856)
