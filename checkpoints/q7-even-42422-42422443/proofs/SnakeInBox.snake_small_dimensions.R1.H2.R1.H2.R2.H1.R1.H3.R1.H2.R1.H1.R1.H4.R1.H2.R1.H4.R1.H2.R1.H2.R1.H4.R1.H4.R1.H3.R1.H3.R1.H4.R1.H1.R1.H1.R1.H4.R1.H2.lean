import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s12490 : Store4 := (node (node (node (node (node (lf 90119) (lf 105015642742935) (lf 1007675) (lf 6936696425724523053070)) (node (lf 9887797121270128132100) (lf 11953940561512599404548) (lf 3391803) (lf 8191345248612301635616)) (node (lf 12416393365) (lf 62127843434573) (lf 3539327) (lf 12416393365)) (node (lf 2751782949) (lf 130857387475110) (lf 12483264570) (lf 2751782949))) (node (node (lf 7158066364012550996100) (lf 104466222637226) (lf 3162371) (lf 7674728318260832927758)) (node (lf 5435957261) (lf 5973286981) (lf 3293511) (lf 7305766440476973973564)) (node (lf 846764701211852940) (lf 52232775721031) (lf 105562042564672) (lf 846764701211852940)) (node (lf 12416589993) (lf 109412288176133264657432618) (lf 119855089844314) (lf 12416589993))) (node (node (lf 1630343) (lf 4228341815) (lf 3260685) (lf 6936804515414115024916)) (node (lf 1812111379) (lf 5302214723) (lf 3440987) (lf 1812111379)) (node (lf 6375563279) (lf 51133398278219) (lf 983047) (lf 6375563279)) (node (lf 34637770711055) (lf 7584211023) (lf 936826796073680910) (lf 34637770711055))) (node (node (lf 1384593) (lf 106115691421881) (lf 3162407) (lf 7010591492808599076886)) (node (lf 7896026202252887867526) (lf 8707854109071898132620) (lf 3359083) (lf 7896026202252887867526)) (node (lf 774711505958748292) (lf 122610245099727) (lf 1015854) (lf 774711505958748292)) (node (lf 31339638464533) (lf 679987) (lf 990895278759051324) (lf 31339638464533)))) (node (node (node (lf 548875) (lf 66524279136309) (lf 115457101795695841518534718) (lf 6493992582353198022670)) (node (lf 5301985295) (lf 98530627489893313900199942) (lf 3522875) (lf 7010591500505180471332)) (node (lf 14564139161) (lf 941365585509941392) (lf 94566926483500) (lf 14564139161)) (node (lf 3288670245) (lf 66528037642343) (lf 12885917760) (lf 3288670245))) (node (node (lf 565253) (lf 33539064504365) (lf 3416479) (lf 8560289127390813863950)) (node (lf 9731956877) (lf 7047159881) (lf 3490127) (lf 7674737355146901635140)) (node (lf 2214813711) (lf 52232641372183) (lf 13691297868) (lf 2214813711)) (node (lf 3959791659) (lf 1958059) (lf 15435956326) (lf 3959791659))) (node (node (lf 204817) (lf 8523341879) (lf 3277077) (lf 8560145015501272629268)) (node (lf 10403111059) (lf 14698537163) (lf 3318163) (lf 10403111059)) (node (lf 10551960982613844508686) (lf 104576584825607806998102042) (lf 8926396516) (lf 10551960982613844508686)) (node (lf 1450033) (lf 8523735119) (lf 846761398985261082) (lf 1450033))) (node (node (lf 7379454317793767374980) (lf 106115557105825) (lf 3440941) (lf 8191201127926667378710)) (node (lf 3825410071) (lf 44535523106831) (lf 3482023) (lf 3825410071)) (node (lf 1368103) (lf 122610177982670) (lf 15435874356) (lf 1368103)) (node (lf 1499191) (lf 8523800631) (lf 7010438364923710062604) (lf 1499191)))) (node (node (node (lf 1204357) (lf 101717040758936) (lf 140203706269886) (lf 6936804512115580141582)) (node (lf 113259295359110) (lf 7896134315035445444742) (lf 3195205) (lf 8117396146029278461990)) (node (lf 10805797013) (lf 14832836805) (lf 8926494766) (lf 10805797013)) (node (lf 7046897705) (lf 15638249672) (lf 13825441870) (lf 7046897705))) (node (node (lf 1613957) (lf 68723570810925) (lf 3211529) (lf 6936651393026784149524)) (node (lf 10805715085) (lf 14027399365) (lf 3490135) (lf 10805715085)) (node (lf 4228128791) (lf 122610110881943) (lf 113258624057422) (lf 4228128791)) (node (lf 1417261) (lf 8389533805) (lf 1015920) (lf 1417261))) (node (node (lf 598041) (lf 140200686117047) (lf 3490079) (lf 7969714098252183502870)) (node (lf 1243022086067363844) (lf 51132727140365) (lf 3424615) (lf 1243022086067363844)) (node (lf 2617548835) (lf 1810651) (lf 11543150636) (lf 2617548835)) (node (lf 62126769446957) (lf 17114718415) (lf 846773493613166640) (lf 62126769446957))) (node (node (lf 1812062219) (lf 869298094524989600) (lf 3424565) (lf 8191327228716233981974)) (node (lf 5972893717) (lf 100949364644900102929432590) (lf 3449251) (lf 5972893717)) (node (lf 88859811084653856798556166) (lf 811043) (lf 17046683700) (lf 88859811084653856798556166)) (node (lf 65424767508519) (lf 8121032793) (lf 7674512145478718750734) (lf 65424767508519)))) (node (node (node (lf 1204363) (lf 94905178124558541550665770) (lf 8389599345) (lf 7674692289463813898254)) (node (lf 3288473615) (lf 5436416071) (lf 3162439) (lf 8117423167627042734118)) (node (lf 14832328853) (lf 1777813) (lf 12483338298) (lf 14832328853)) (node (lf 15637749927) (lf 893003) (lf 14362312790) (lf 15637749927))) (node (node (lf 581639) (lf 105565801365676) (lf 3326217) (lf 7010501419716539875348)) (node (lf 14027071633) (lf 15638077641) (lf 3277145) (lf 14027071633)) (node (lf 6375858209) (lf 1549287205854838808) (lf 14630821978) (lf 6375858209)) (node (lf 97318390243469) (lf 7315497005) (lf 17046683772) (lf 97318390243469))) (node (node (lf 1253509) (lf 35738356228129) (lf 3178789) (lf 6936723451720333836310)) (node (lf 5838921751) (lf 130306155323589) (lf 3211625) (lf 5838921751)) (node (lf 55528894341157) (lf 6376087631) (lf 426030) (lf 55528894341157)) (node (lf 3959857203) (lf 7583965233) (lf 882808887701962812) (lf 3959857203))) (node (node (lf 13624270987) (lf 13624729795) (lf 3522871) (lf 6936804522011184791584)) (node (lf 10268893333) (lf 114912858267791) (lf 3391869) (lf 10268893333)) (node (lf 1035920284480454790) (lf 108203214782563847118798886) (lf 12214829110) (lf 1035920284480454790)) (node (lf 93696104730988573316399126) (lf 13872496543862660726840) (lf 7969669057857863204878) (lf 93696104730988573316399126))))) (node (node (node (node (lf 155655) (lf 104465954168998) (lf 8389500989) (lf 7969714093854136991758)) (node (lf 9887797121270329483268) (lf 918844288368394372) (lf 3440955) (lf 8560289137286418513952)) (node (lf 14563877013) (lf 12396576851988690042896) (lf 864785695381127212) (lf 14563877013)) (node (lf 3288670247) (lf 1908841) (lf 102262903799866) (lf 3288670247))) (node (node (lf 106501) (lf 104466222637210) (lf 3195139) (lf 8191237152325639897102)) (node (lf 3288604689) (lf 7047028805) (lf 3342663) (lf 7969849227131725791292)) (node (lf 990895282853200020) (lf 52232775720983) (lf 1035933476337795136) (lf 990895282853200020)) (node (lf 15637815465) (lf 1958125) (lf 917604) (lf 15637815465))) (node (node (lf 204807) (lf 4228341807) (lf 3178773) (lf 7010591491709087449108)) (node (lf 5570207763) (lf 6107553867) (lf 3473755) (lf 5570207763)) (node (lf 4228046863) (lf 104576584825608357357961242) (lf 1089660) (lf 4228046863)) (node (lf 91277957943850287122169894) (lf 7584210991) (lf 846758100450377748) (lf 91277957943850287122169894))) (node (node (lf 1384601) (lf 106115691421873) (lf 3211559) (lf 8117396137233185439766)) (node (lf 963870386017198214) (lf 8707854109071898083468) (lf 3391851) (lf 963870386017198214)) (node (lf 92370051022980) (lf 140202699612375) (lf 17046683694) (lf 92370051022980)) (node (lf 33538661720085) (lf 13651140118577370775602) (lf 999902478013808700) (lf 33538661720085)))) (node (node (node (lf 286739) (lf 94298575369917379513745432) (lf 17114710238) (lf 7674584203072756809742)) (node (lf 79174434898054) (lf 98531217785703672605851654) (lf 3350935) (lf 7010609514903689986084)) (node (lf 1269787) (lf 114912791167120) (lf 105562042269742) (lf 1269787)) (node (lf 3825541157) (lf 66528037642341) (lf 13691191372) (lf 3825541157))) (node (node (lf 1155205) (lf 68723570860085) (lf 3514795) (lf 6051207677487115059220)) (node (lf 10805715087) (lf 13490512069) (lf 3244369) (lf 8191246189211708604484)) (node (lf 4228128795) (lf 103367511432038939215151126) (lf 112159112429644) (lf 4228128795)) (node (lf 3959808043) (lf 1663147) (lf 15436021862) (lf 3959808043))) (node (node (lf 335889) (lf 8523341871) (lf 3293461) (lf 7010456384819777716246)) (node (lf 1220629) (lf 1679437) (lf 3514795) (lf 1220629)) (node (lf 10551960982613441822734) (lf 122060556427466) (lf 8926494820) (lf 10551960982613441822734)) (node (lf 35737416622125) (lf 8523735087) (lf 846764697520144416) (lf 35737416622125))) (node (node (lf 1138699) (lf 106115288670369) (lf 3408175) (lf 7969849206241004863510)) (node (lf 5972893719) (lf 52232238784527) (lf 3424627) (lf 5972893719)) (node (lf 30239724199971) (lf 827491) (lf 917556) (lf 30239724199971)) (node (lf 34638441930791) (lf 7986798679) (lf 7010510422517748121612) (lf 34638441930791)))) (node (node (node (lf 1335429) (lf 864792845495894168) (lf 8523849849) (lf 7674674275065304383502)) (node (lf 1187857) (lf 8486430125394151096454) (lf 3227973) (lf 7010609516003201613862)) (node (lf 10805797005) (lf 14832836757) (lf 105562042269748) (lf 10805797005)) (node (lf 11342766245) (lf 15638249640) (lf 113258020077646) (lf 11342766245))) (node (node (lf 122887) (lf 106115557187757) (lf 3227913) (lf 7010438369321756573716)) (node (lf 11879456909) (lf 14564270277) (lf 3178841) (lf 11879456909)) (node (lf 6375612439) (lf 119311441649815) (lf 113258758275150) (lf 6375612439)) (node (lf 26941055082509) (lf 8389501029) (lf 17046683760) (lf 26941055082509))) (node (node (lf 598057) (lf 140200551866551) (lf 3211553) (lf 8117288050842128351254)) (node (lf 1237015) (lf 51132458639373) (lf 3457383) (lf 1237015)) (node (lf 11208532131) (lf 14832853197) (lf 102266124582956) (lf 11208532131)) (node (lf 97318323159184) (lf 7584161873) (lf 846777891659677752) (lf 97318323159184))) (node (node (lf 9597722763) (lf 4765294659) (lf 3408183) (lf 8191345243114743496726)) (node (lf 3825475609) (lf 100949364644899552838074382) (lf 3187075) (lf 3825475609)) (node (lf 88859811120682653817520134) (lf 13134568226422340206660) (lf 139646433361972) (lf 88859811120682653817520134)) (node (lf 34638307581975) (lf 8121032761) (lf 6789077437138304417806) (lf 34638307581975)))) (node (node (node (lf 1335435) (lf 94905178124558541550600218) (lf 8389599297) (lf 8191201123528620867598)) (node (lf 5435957263) (lf 5973286983) (lf 3211591) (lf 8560145025396877279270)) (node (lf 10805747853) (lf 1613973) (lf 102263507877946) (lf 10805747853)) (node (lf 11879653541) (lf 811083) (lf 14630649946) (lf 11879653541))) (node (node (lf 1171591) (lf 1564735) (lf 3178765) (lf 6789149498030877360148)) (node (lf 14027202705) (lf 15638143177) (lf 3293529) (lf 14027202705)) (node (lf 1812127759) (lf 12691900403601495359512) (lf 1089648) (lf 1812127759)) (node (lf 8707709976289488486564) (lf 15906480301) (lf 846753702403866636) (lf 8707709976289488486564))) (node (node (lf 1384581) (lf 35737953509409) (lf 3195173) (lf 7010510428015306260502)) (node (lf 118207768879251) (lf 114912724033677) (lf 3260777) (lf 118207768879251)) (node (lf 88253503491431971867082756) (lf 6376054863) (lf 12482723886) (lf 88253503491431971867082756)) (node (lf 3959873587) (lf 974947) (lf 891816086956720188) (lf 3959873587))) (node (node (lf 1155085) (lf 11953832472922519257092) (lf 3211577) (lf 8191183119025716002848)) (node (lf 10805780631) (lf 122609573945487) (lf 3416479) (lf 10805780631)) (node (lf 8486322021408760414342) (lf 131407277777095) (lf 126456320278586) (lf 8486322021408760414342)) (node (lf 105015777091751) (lf 1024123) (lf 8117243010447808053262) (lf 105015777091751))))) (node (node (node (node (lf 548871) (lf 104465954168982) (lf 8389369917) (lf 8117288046444081840142)) (node (lf 13758734477) (lf 1630279) (lf 3473723) (lf 7010510435711887654948)) (node (lf 12416458905) (lf 12396716465226540187664) (lf 11543814188) (lf 12416458905)) (node (lf 3825541159) (lf 62129454243941) (lf 12885819456) (lf 3825541159))) (node (node (lf 172037) (lf 103366643761306) (lf 3260675) (lf 8191327224318187470862)) (node (lf 5436088337) (lf 5973352521) (lf 3408207) (lf 8191210156016643063868)) (node (lf 990895282853150860) (lf 48934106488855) (lf 105562042662976) (lf 990895282853150860)) (node (lf 15637881001) (lf 1941707) (lf 983140) (lf 15637881001))) (node (node (lf 204805) (lf 69823216705583) (lf 3195157) (lf 7010609506107596963860)) (node (lf 1812127763) (lf 5302214667) (lf 3490139) (lf 1812127763)) (node (lf 6375530511) (lf 104576584825608357357895706) (lf 1106044) (lf 6375530511)) (node (lf 91277957943850287122169870) (lf 7449927759) (lf 846759199962005526) (lf 91277957943850287122169870))) (node (node (lf 1646745) (lf 106115691389105) (lf 3309863) (lf 8191183113528157863958)) (node (lf 963870385950048390) (lf 1695823) (lf 3457387) (lf 963870385950048390)) (node (lf 94569074278532) (lf 140202699612367) (lf 12482723892) (lf 94569074278532)) (node (lf 11363464596172608782372) (lf 8121147447) (lf 1044938474623098940) (lf 11363464596172608782372)))) (node (node (node (lf 77978150488493595035746308) (lf 94300641436780481642561560) (lf 17114710206) (lf 7010510423617259749390)) (node (lf 927820697673220230) (lf 98531217821732469624815622) (lf 3547567) (lf 6936804525309719674918)) (node (lf 6107389979) (lf 114912656949392) (lf 1089582) (lf 6107389979)) (node (lf 3825606697) (lf 108807456308923179341512744) (lf 13825343566) (lf 3825606697))) (node (node (lf 1220741) (lf 68723570860077) (lf 3383707) (lf 6124994653782087483412)) (node (lf 11879456911) (lf 14027399367) (lf 3260753) (lf 8191291225207982391364)) (node (lf 6375612443) (lf 103367511432038389123694614) (lf 112159112527948) (lf 6375612443)) (node (lf 12550774955) (lf 130857723052202) (lf 15436054630) (lf 12550774955))) (node (node (lf 598033) (lf 106115691405495) (lf 3326229) (lf 6789122477532624715798)) (node (lf 1243006692703223812) (lf 51132727140421) (lf 3375461) (lf 1243006692703223812)) (node (lf 1318945) (lf 120960977551514) (lf 126452763590758) (lf 1318945)) (node (lf 62125695688749) (lf 7449731119) (lf 846766896543399972) (lf 62125695688749))) (node (node (lf 1006739467) (lf 869299194305118384) (lf 3440943) (lf 8117423158830949711894)) (node (lf 2214797333) (lf 52232104501263) (lf 3252619) (lf 2214797333)) (node (lf 56628003266595) (lf 843875) (lf 983092) (lf 56628003266595)) (node (lf 34638441930775) (lf 7986798647) (lf 7010591487311040937996) (lf 34638441930775)))) (node (node (node (lf 1597573) (lf 105565532782744) (lf 8523849841) (lf 8191183109130111352846)) (node (lf 1140973581) (lf 1646665) (lf 3293509) (lf 8560136018197622521894)) (node (lf 14832378011) (lf 1777861) (lf 1089588) (lf 14832378011)) (node (lf 11879653543) (lf 128108541313192) (lf 14362214486) (lf 11879653543))) (node (node (lf 188423) (lf 12953559227) (lf 3260681) (lf 6125012668180596998164)) (node (lf 14026940557) (lf 15638012101) (lf 3211609) (lf 14026940557)) (node (lf 4228128783) (lf 122609976533143) (lf 113258624155726) (lf 4228128783)) (node (lf 33538124849165) (lf 7315693613) (lf 1015928) (lf 33538124849165))) (node (node (lf 79791760605869320014184452) (lf 1581121) (lf 3244321) (lf 8560009908611962896406)) (node (lf 5838675991) (lf 59928551661581) (lf 3539303) (lf 5838675991)) (node (lf 11476983971) (lf 1826911) (lf 11543707692) (lf 11476983971)) (node (lf 105564995911824) (lf 7584161841) (lf 855787289937690684) (lf 105564995911824))) (node (node (lf 10403045515) (lf 5570617411) (lf 3424567) (lf 8560289131788860375062)) (node (lf 5972959257) (lf 122609573945543) (lf 3219847) (lf 5972959257)) (node (lf 88859811120685952352403462) (lf 13134568226422340206628) (lf 12214730806) (lf 88859811120685952352403462)) (node (lf 93696104730989123407855654) (lf 8120901689) (lf 6936651389728249266190) (lf 93696104730989123407855654)))) (node (node (node (lf 1335443) (lf 94905178115550791936065562) (lf 8389533761) (lf 8560145012202737745934)) (node (lf 2214731789) (lf 7047028807) (lf 3227975) (lf 7010609525898806263864)) (node (lf 14832378005) (lf 1761367) (lf 918839886025949248) (lf 14832378005)) (node (lf 12416524453) (lf 811051) (lf 14630715482) (lf 12416524453))) (node (node (lf 1237127) (lf 4362592303) (lf 3195149) (lf 6936723450620822208532)) (node (lf 1204243) (lf 1663051) (lf 3342681) (lf 1204243)) (node (lf 4228079639) (lf 12691900403601495359512) (lf 1106032) (lf 4228079639)) (node (lf 8707655931444491223180) (lf 1957999) (lf 846754801915494414) (lf 8707655931444491223180))) (node (node (lf 1646725) (lf 4362543137) (lf 3260709) (lf 8117315072439892623382)) (node (lf 819738705199775878) (lf 8117504253868195217548) (lf 3309929) (lf 819738705199775878)) (node (lf 88255274378863047984037892) (lf 8523604055) (lf 917550) (lf 88255274378863047984037892)) (node (lf 33538930286629) (lf 811091) (lf 936852083230507068) (lf 33538930286629))) (node (node (lf 9887652990688889487364) (lf 97926681079912863791333380) (lf 3309881) (lf 8191201133424225517600)) (node (lf 12416393367) (lf 122609439662223) (lf 3383707) (lf 12416393367)) (node (lf 1035927981128999046) (lf 128108608413863) (lf 12483166266) (lf 1035927981128999046)) (node (lf 105015777091735) (lf 1040507) (lf 8559964868217642598414) (lf 105015777091735))))) (node (node (node (node (lf 155659) (lf 1515577) (lf 14020088513050138345532) (lf 8560009904213916385294)) (node (lf 7527046280383705464964) (lf 56630687948871) (lf 3506491) (lf 6936768495413189017636)) (node (lf 14563942553) (lf 12396716465226405969936) (lf 94566926385196) (lf 14563942553)) (node (lf 7046766631) (lf 66527500755045) (lf 12885884992) (lf 7046766631))) (node (node (lf 303109) (lf 1548349) (lf 3293443) (lf 8191345238716696985614)) (node (lf 5436219409) (lf 7047094345) (lf 3457359) (lf 8560145037491505184828)) (node (lf 2214813719) (lf 47834326425623) (lf 105562042761280) (lf 2214813719)) (node (lf 3154485291) (lf 1958091) (lf 1015908) (lf 3154485291))) (node (node (lf 335877) (lf 4228309039) (lf 3227925) (lf 7969849205141493235732)) (node (lf 10134659219) (lf 14698520779) (lf 3539291) (lf 10134659219)) (node (lf 10551960982613844508694) (lf 104576584816600607743361050) (lf 17046741118) (lf 10551960982613844508694)) (node (lf 91277957943849737030778894) (lf 7449927727) (lf 855766399216762902) (lf 91277957943849737030778894))) (node (node (lf 1646761) (lf 106115691323553) (lf 3326247) (lf 7010609507207108591638)) (node (lf 1677910037) (lf 52232238784583) (lf 3285391) (lf 1677910037)) (node (lf 94569275629700) (lf 140202699579599) (lf 13825065012) (lf 94569275629700)) (node (lf 11363464596172608782356) (lf 8523800663) (lf 7674485122781442850828) (lf 11363464596172608782356)))) (node (node (node (lf 1138821) (lf 864792845495894168) (lf 17114579134) (lf 7674638246268285353998)) (node (lf 113259362508934) (lf 98531217821735768159698950) (lf 3178821) (lf 7010591501604692099110)) (node (lf 14698373275) (lf 6107619411) (lf 8926396462) (lf 14698373275)) (node (lf 7046832169) (lf 108807751456828358694338600) (lf 13825409102) (lf 7046832169))) (node (node (lf 1351813) (lf 35738221977645) (lf 3178761) (lf 6789077440436839301140)) (node (lf 14026940559) (lf 15638012103) (lf 3342673) (lf 14026940559)) (node (lf 2214780943) (lf 122610110881991) (lf 13825515598) (lf 2214780943)) (node (lf 12550758563) (lf 7584194661) (lf 983152) (lf 12550758563))) (node (node (lf 335897) (lf 140200686117051) (lf 3408159) (lf 6936696430122569564182)) (node (lf 10182836929063844724740) (lf 44535388872717) (lf 3424613) (lf 10182836929063844724740)) (node (lf 1297071879269580816) (lf 1810525) (lf 8926494832) (lf 1297071879269580816)) (node (lf 62126769446959) (lf 17114718439) (lf 846767996055027750) (lf 62126769446959))) (node (node (lf 1812045835) (lf 869299194305118368) (lf 3457327) (lf 8560145016600784257046)) (node (lf 3825410069) (lf 100949364644900102929465358) (lf 3424633) (lf 3825410069)) (node (lf 56628540203047) (lf 811075) (lf 1015860) (lf 56628540203047)) (node (lf 31339772698647) (lf 7986667575) (lf 6789068429939049660430) (lf 31339772698647)))) (node (node (node (lf 1138823) (lf 34638710399003) (lf 8523817073) (lf 7010609502809062080526)) (node (lf 2214731791) (lf 4899528773) (lf 3342661) (lf 7969849215037097885734)) (node (lf 10403094669) (lf 14564237461) (lf 12214902838) (lf 10403094669)) (node (lf 12416524455) (lf 15638003880) (lf 14362280022) (lf 12416524455))) (node (node (lf 319495) (lf 12953559213) (lf 3293449) (lf 6789095454835348815892)) (node (lf 11879587985) (lf 14564335817) (lf 3227993) (lf 11879587985)) (node (lf 6375612431) (lf 1777753) (lf 14362386518) (lf 6375612431)) (node (lf 90673421238059478307651620) (lf 8389500973) (lf 17046683768) (lf 90673421238059478307651620))) (node (node (lf 1187973) (lf 35738356228145) (lf 3277089) (lf 7010501420816051503126)) (node (lf 5838659603) (lf 121510062301381) (lf 3178857) (lf 5838659603)) (node (lf 1351717) (lf 6376087639) (lf 11543740460) (lf 1351717)) (node (lf 3691421747) (lf 62129454063665) (lf 855787291548303420) (lf 3691421747))) (node (node (lf 11476787339) (lf 13356277955) (lf 3473719) (lf 7010609509406131847194)) (node (lf 5973155865) (lf 131405666967751) (lf 3375485) (lf 5973155865)) (node (lf 819747502366670982) (lf 108203214782563847118798918) (lf 12214796342) (lf 819747502366670982)) (node (lf 93696104730989123407855638) (lf 66527500640313) (lf 7010438366023221690382) (lf 93696104730989123407855638)))) (node (node (node (lf 1597603) (lf 94905178124557991190806554) (lf 8121098305) (lf 7305793436785970806798)) (node (lf 3288473613) (lf 5436416069) (lf 3260743) (lf 8117423177522647384120)) (node (lf 14832279693) (lf 48934106587159) (lf 12885991488) (lf 14832279693)) (node (lf 15637749925) (lf 614443) (lf 14630748250) (lf 15637749925))) (node (node (lf 1368199) (lf 34638576148527) (lf 3244301) (lf 7010510426915794632724)) (node (lf 1543675923) (lf 5302231115) (lf 3391835) (lf 1543675923)) (node (lf 6375563287) (lf 1794139) (lf 983045) (lf 6375563287)) (node (lf 26941189316623) (lf 7584211047) (lf 936826794463068174) (lf 26941189316623))) (node (node (lf 1253521) (lf 4362477601) (lf 3309861) (lf 6936804516513626652694)) (node (lf 963853893275631750) (lf 8707800064226900869260) (lf 3342697) (lf 963853893275631750)) (node (lf 88255274414891845003001860) (lf 8523604047) (lf 983086) (lf 88255274414891845003001860)) (node (lf 33538930286613) (lf 811059) (lf 972880880249536572) (lf 33538930286613))) (node (node (lf 9887797105876965343236) (lf 11953940559313576148996) (lf 3359035) (lf 8191327234213792120864)) (node (lf 14563877015) (lf 1712209) (lf 3408255) (lf 14563877015)) (node (lf 1384489) (lf 130857454854310) (lf 12483231802) (lf 1384489)) (node (lf 101717107859607) (lf 1007707) (lf 6789122473134578204686) (lf 101717107859607))))))
set_option maxRecDepth 524288 in
private def p12490 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x8420bdc37d02f51bde07e873e86770cec37b84b48e7f0c74071473d86ce1042144c29905111cee0d280688e730d441a640a98152022a39bc19f08fd08560d28214802f003c00b806880fb10f403e47098e12034239ac2d300fd1cce15b830a865f0adc17a832f05211cc607686fa800700940a7845308aa1114219800301991cbe07f86e88e5b10c424d441187a21042395c36709911ca606081e1019d1c9e06086cf81e2033436783388e4b03241da4723830205440af472185560bf427746b581761ad238fc1df01de033a38ec1e302b51c6e22480cc8e3302a438bc073011501f6222807c8e2b0e84242821c87130e1c1c485a28e270e7c1a34711856202d416d830c835f06bc110470f8156139a1bbc36d06ed1c3607d80de8d9b0d8c20844d588661b320bcc1790405059e0cf816688f306a410c41f986f205bc26a847903f1006e00d80ab01150e9607f833301bd0b8e1d183a705bd0b7617183a505b91c2e105870988fa112a383c00100fd1c1601180a108450b6616c82828e07041405584e488b30ae4186417182e2116202fc06300bd1c06066848b089905c621781708dff02bc17c808c8dfb02fc066407d819e001c03e46eb8dd6033237dc0c101991be617a833505211bde22280cc8deb10dc22546f383de05440b946f180e602a404644e5806213920e2c1ab0389056e0a8815a8ddf03ec07143fd87960ff2126c24d04451bb6127823504451bae220844880bf017c0ea46e98192037a373c1a70d951b96129840c86eb05641ba46e384560e4a0d6c23303591b8612181ab09791b7e115856a8dbb10a420343c987920fa236dc0f901b91b6620985ae8daf0fb40b7837909fb13f40fa46d58b5e1b4e20985b28d9702241e681c48d770f4420644e181b20fbc27046af81fe038a338c40d07520882312c16f0d2513d6338812f0c490b8607d80dc858f0b1c17041ad835a0882279c3cf08150b861dd808505c1123624684aa844b043c11a822489e30a141c044ef84ee0a42276c19902ed13a613d848b00a9139e03a808a89bf032407e80dc89bb0684107409180ea024226dc0750119023e057808e89a3032406e44cb8356087a1cac1a3072913261e8840a81af02b404740d581aa035c1f5c07908450e66200839880ef00ec03b437787d60dda12bc18d04ad12661528498897b1004357439388020e4a258c23f0d750dce1b5837282bb009c0ae415f804e057a0adc02702b50a06014828084fb00a413e427b805209ea13fc02904fd0206011808080fb008c03e407f804601fa041c0230105033e01280ce82e300dc0b84173806e05ca0bac03702e9034601280d0819b0094066428b80720a2a146c03905190a2601c8288851f00e4147400d89ce003222ec4e708b911062738440895b139c26d449f89ce12b224ec4e7093d124e2768492888f13b4223448d89da127223cc48d08f112be26584b088a3132c22843a189d20e8224bc4f109dd11c627884708917122c24b44a38916137a248c48b0979119624584ae88c3122c251445f8992137221cc4c908c910de264845e881313d4204443189ea124203cc4f300f110be279846080ab10e402a4427886e0152212c43100a9108e2178054801b10940064421884e0032204c423001908662008218843f100410f421d88020872203c3fb080d0ff61fe840886930ffc1a4434387fe0d0a1a3c3ff068d0dd61b58374876b00f43654193832605da1d6c03d09a105e601f817882f700fc0bd429380820a4a148c0410521024601d809081bf00f406f40e1807a0382072c03d01c9038e01e80e2811f00ec047408b8076022a046c03b0119021e015808681bb00f406e4161805e05820b3c02f02cd058e017816282cb00bc0b2428380620a0a03cc421001901de045807700f20eb20dbc3b502b206da1bcc36d078e0fb40b7837888db11b40e1439383560e4a253c4e9094d08be0ac822e899f10040d5823f043108be1b583b50396069c1178375036e11a626784f108d11ace237848487c71acc1f1443389da10cc02a46d181fa01a2367c4b5088b13d422245538456154a366c455029d1b2e07f80dc88eb13c423a44eb89e213ac1f144b789da12da21ec4f508791b2608380b700d11b1e05c80688d8b0424034432b81d203dc19546c3879e103227cc3ef09f112a626584a88d8302ec0344489891a122227ec47709a713a426944fb879a02240e581c489ef1ac427b44f981b207e21bbc28706ed139615a8068844b13941124435886a0152272c3ab069911f6264847c89c30c3c19543a189ca0e82214c42909f1134606480e4898b0e8427b84fd09c110ae21584c4897f13ec25f446d88da13c426846bf8356070a1c8c39107411af612682208d7706ac0ed821e88df13a42374177807e05da12bc257041510d627384348d7300bc0c9815302c51ade01f819502ed011e025804700de01f224cc3d906090406016810100d1120601f819700d111fe02082af00d1116e27a845a82fb00fc0ca817c885b13cc24c4399843e052c24084fb089d0d161fd847f090e10b421584f7098a0d141cc84068293090c044814887d30ff41f4824908111ad615c80688d6713ac27884828d6313f423f46af821a087a1b0c36105920d2a27fc4ff09c713ec240439383b208621c8c4fb09c5086e1ff810d0435019e1c880670725) (ReplayFast.packedGroup 6 0xa3204bc5b5012e16741a883990abe055c08581a9012e16740e284510cf6163c04484ab0b2e0d6c0a580970b3a19ec2c781650afe157c0e2845102ae042c255859706b605241e68089038615dc0d581a902da121423784d301aa071a0b6c1650afe1b8c2b640d582d20f3404481650afe06ac0d481c5095214fc3658183014607942d5828706ee05b417982f1058a0b0415380d483cb0f3404481650afe06ac0d480970b3a071425483cf0d860e0412882850b0e0bcc17884fb057e0bfc2aa82c70b15070e0b2857f035606a404b859d038a11442588485091211bc28081c30b6e19ec2c78089079a071c0b785ab09e60d541b186830295070e04b859d07960d7c0f283e882af15b404b859d03860b242c781a902ca15fc0ab855508f21214237855f09ee16ba0abc1a90cfa0e640ab855e8387025c1a6859c83530594261857e812f025c2da414783561b2c359821a812f19f40b2857f012e15b42af82430db2055c2db409782ca15fc08681650afe070c2bb81db0aaa16bc1cc83b7045a06a412a8097099213cc2c785ab078e157a04bc1650afe076c10e848308ea071425784510856150429f8355047a163c1b3859704820c3c1f784e101b213e40fb832d028e052c0c2832b0536025c26a423d85860f043298348838715541cc83b702ca15fc11681a9038a10ac12881c30ada076413c821d090a0af4207840d06aa0f4411e834884f30594086857e83870e6412881650afe08b40d4810d038a10ac0b2857f038608741f0834706860b0c1aa8340838710441a2415782ca15fc371848509a6055c2bb846f035607642d781c30b560f3c279835509e2163c39586b10b2e0fbc187860682af08dc1cc825102ad07961ae858f06c2165a0e2c1650afe16d40e2822b0ad9070e1e1837902de0f540e141c58abe071424381650afe130c10c41c582ca15fc0ec856c83770e041bf82790521055e0b2857f038a15542af81ab0ada10341e8858f02ae072426085b482af10342af81650afe09b40dd820702ae16d40ec86e3045607920e2c56d02ca15fc23c848508de16bc206855f077a0f440e6858f01120712193c1a5042105960b2832684971844097865e847b0b0c2c74165874216dc2da824f046a16940d7823d069615542b6816504620564345423d8abe092c11e858688230d54207424b882216dc125855e882308ec2088235044110461d4855f048e1b942bb434b8b6a0d2c1ccc3990b6d0e862da8399882a16ba1a5c327049e06b21a0c4110b1d0c9e33e85b4857b157c15e83cd0b1e1cac358830f0b2d0af62af81ab09860d3c253846f07c20f7420083a1057a0d042ce86b1069a1d2c1a5858f0216165c1aa86cb01120e6419382f107b216ba261c2430abd0da62008368897f0c3c086834886d30d6408682c306d2121426186e107c20d22227c10d0586052422784bf09c60d241f084ca86d306ac1b4439d873a0d22358c64d0b391a0e06c85968d0303641cc467d8b5e10742c3467b85920d941a5424d84a20932332c2b90e7505560ca815502ed0d4e25382f280bf095402f4171830205c2163c353058d195601d87028ca70f7438a44c189821b8a30dc3d50ba118560d584c1099d087e120821e899f076c2674219835608622dcc1530df107960f2848282e305440b8815e89ef073437344bd81f20382234c1ab08d10ffe3588392843f076c1ff810d06ea185410f4469843213dc20341e588e20792209c4130c3616e2209c4130e9d087e389821e87370e7c1cd83e309790dd612081db021a0e720dbc3af039a0dd423481b68c0f043420086e1073a120c30383488ca31b341d3874a8c37106436943698586186a126c40d081e0f441b4410f821e08d412643c785860db41e344c5815602321e2c36d078a1312255c74b074e12aa327c363081d19361b284c889570d8c2054447888e12aa30dc3cd0741185624183470c0f0e6c27544c7879e0dfa260c6b30d950e7620084c1098e13ac244839d043d18163418607028a1952301c651028a180a300c6010c9e051433e45ff8c0a194c0a286808beb17d4099812f0c3517ce2f9867b0c9a05142ff45f38c2a199409b85f28eab11bc23b446d82de11b43ab43c783560f1c38ac4010e2913f637283a90ea90e1e0b784fd070e0de2148c2af05211d5e1c2837889e3129c23783c301121b2c0e383d902d213c4178447983b208a423c40d5806a0352001c0ed00050cee078833a83f30fb40fc46c7807a1b1a394c0ef0e511c760c0871c8e07069438146d9882a1b6224cc0a709311be60cf816285b30ae416c42f7855e0bda1e4c1a506f90a0e15a828282f706640bd415b8302056a1bbc3c506ed0ab615686f886bf0d7c1e444b1880212c2277c2ab09dd064e0a981928c2b04bc09986148eab094c11046c583421b120b0c19b02c11d4e15280a708451d460a8815c892702bc17d84da84f7030407880cc800b00a42498433000a09ea35ac0ad09cd023e17d808e8cd3097c0a7425d84ba053a0ddc3a3075206ea043c0b5010d0dee0d186b4861b02e418642f786f60bdc14945f58cd204dc2fa46c781f61b1a03bc0ad00ed1d3e20b85b08e9b02ac26d474b86c60d2a37ec0e70df9021e16d80868e930b44036809500fd0a26173828885fb0bf4378474788c201523a2c0c902411d0e0f0820c8e830064045437d8212)) (q (ReplayFast.packedGroup 6 0x74a125c299051612341824211849619e20bcc0fb01be038c00e817880cb06941cb8065042108e62328238865b0fd419e424585be0912175c32d05d6199c0f7869286030644180432d85d607b40f5865882130424196866283e718bc31d81f30c850c1e1eb830683c7078c31c81dd0c850d3e152833c869b0bcc2be43498d8616a2122c349012d084e122821307250d2e13b828284630ad413c422d81761162114c22d045208c42a9422d8ade159411685508453155c1148580869316c420d8584842713fc10943418bfe0d04339812f0c4d09ce139829705190d1e216828c8003028400041cb8bea180204fc0a10395020e04f8082857b03bc15e402f831600ba0c0c1810de506ee1ac81ba868b0bcc36a434383021d420a5c247029503ce22a80f2868304cc09b85fa865b07b40f5865c865702bc273430b81721cca184c2bb0729021e0438604850f091c1434301830a1a52178c30f02b1021e04382f10bf90bfe06384bc85e304cc31442c181fe0b02177c1a300750bae32f869d03e61a3210ac37307fe1332068c1e101a100161698004821307b40f986908013042410a4005800a0bac0148433087e0b4c39a800909d10bae21f870685ab062c0f082d4807f00fc0ca806885cf0c3c10f42e385e61582142c29f04fd00ee01d8284802f0ac400b42df85e60bac2c44017816a005a16ec07502410b56077870904190b2616d8282808301041558068810706cc0414087826e04bc33a4017802e021a160c0c901c10afe19a80e4838f025c20c857880af015c0e340d181de1c2c06841e383be078c34442bd83161d0a000c29f00010a1e0b7835b050e0af2082c105017200c215ec089079a13e40a58477073e0d4a005c0ef03c2002a149c5750412025a142c0ad00d109e601f819900d10986345869d03c2191210ec18d04390976322864103d618f2129c0bf0e3d08e61ec80a7060d08be01280ed0146108a109c24507f9075e12381d70dad004638e81e308ba1124008400f801e1b1a105c00f0d890756007837a839f003c36441cd801e12020e1c00f08fd01a60078068837b003c15b86c0829309040a44059807201620a3c243028d06ee121844e81e703cc12e41a7874e06ea008c0e7002105de060871e82db02b404541598486181a03fc3bf08d901761f6838680b7003c15d81a30d91004605f80ce80030b3c002843f00fe0004004801080b3029413c4057882e025a01ec3310d5d00c60078664805f03bc0f0820a805b09cc14b827e8057008c050842680430a7c01480a501e6109200ac0fd0425004e007803d0da1004601482cf053e13a2007c057001e00bc02d8515057a0234016805903aa0044288854f0a6a14b4293802b039e152c02e85088023016401680110a3a1074295401180b200ac0088507083a140a008c059034e1454118802b00620e0c02b805b00b207541718013005e00440e680150a420e140ac85230d0e0f3c263840d0472094c0bb4015883a004602b805b00b2075400782bd011a14540088013002a00bc01085250a92070c02ec15901121822018c0590062153c0b685248063016401685150062149c28e802b0a0608c4173403184c200b428a841d0a5a00ac284822f0a9500ae02b805b00b2075415e802b005e00c402e83bb037a0eac18582de84c3016428881a785fe143a02cc059005a14a202cc05905c60af40d3420f8112090c30e40598a1a00b4294805700ba0af41858515041e075c171824f047614ec015803105ba0d3c2a185150762016428c420f85c6094428b41a780ae00ac018805d0582103202cc22b08d100b601682bd0a5d00b628680590a0a00b402b805b00b2074c02e82bd05960c24171800f011a005401881a709e60a4c142820f011200ac01785e70c1606cc307420f87720afc28a8301059a153c2a683fb04620f14203402d86560d54044805700b601640e983cd057e017415e82cb0612003c0468515005a00ac01780310c42179c30585f105e2183c17782d50366078c25286dd0a1101661e682bf00ae017415e82cb0612003c0468515005a00ac017803100b60cac04485c10c42179c30585f10b7e0bc416a81e303c21864309805906aa0bbc25284290722101c0d5851b04660754293860f039e153a02cc2e300b2103c205825105910166171805900b6083c130840e85930e8c164432b860214ea178c02b0062188416985e6857b0af4178854685ff107428542f18d7608ec28a82f107a21434395840b0c9a14dc28f83550a720c3c128824f0a2e14640eb83ef0c0d0bce20c809685e3150c20e853a85db094420642c980ae00ac017805b07520b22175c41f012d0b9e28585210a26140c0db852485c70af42a34285850a188431182e70c3d0b260ea81bc858f08d435e42bd857a150a162c36b09d50b0618582e2857b105429d42918dea1ca2142c2850d5a0ba4355428585da0bac354415189220ce2025c151009a012c21c843708be05cc3918209071d09e614c8434847b0694272421d84b61352080c1a50201086e07d86e883cb0fdc04b41d1814619a20e5c2d10105056e0da815a836f069c0db41c7882616da0e2c413012d070e0e581d10a1d06a60178736832f065c0bb400b819e002c0af40218a6614c4010416d8836025a0b2c1ef02e5055e06386da829713e43aa81c68293076c34040d58e5a) (ReplayFast.packedGroup 6 0xdb400085cf02e6118c22d801f0bb2001c07e80090bbe0dac2e68343036200b415282a90bba17940ea81a50ba2005c0d985ba805b07a41b8836d0002173c0b9836b000e008423384a30872170c012801f0bb203f401b80090bbe006c2138093047617941f8838e80430b9c00fc00703fa175407e80010b9e00242ef81e906e20dbc1b6836b0542007c2e180c70042061c0c185e50ba209fc24a848f087210b40ba81c10b7a0bbc15785db051a0c7406f401f8012177c150800703fa175400085cf03d2006c1b8836d01aa12542458439089a05cc0ba8183038217442de80ad09ce0122003c0010b9e00242ef81e906e20db42e9818502e6118c218800700161762003c5d30002173c0c281e906e20db40b9846308b600b42e1802f0b9a00242ef84670946039c2f28445087a006c0b386f90362007c14182cb010a03342dd8007010100be1b8836b03c2057a016c5d30002173c0c282e7004307a41b8836d0002173c0b98463086200242ef800b86de0dac002c2a104fd000635c80090bbe07fc2e9836b06de002c18d85d9054209fc24a845f01ce1794218848b005203e410085d5003617340c580010b9600140498055007204e401685db066a178a002c1990386072c2ed85dd00720082000c01b023a046c2f085bb000a000404981cb0bb9002e10085d503fe174c00485df03d2006c2e1805108f6136400585d901ce17940cc82b50b7217340f0802f04ae09642e885cb01f602dc03440e786da0dac1fb819105520e3a005c00903fe170c2e985df06de0dac150827f092a122c21b844d001501462e185d306d6111422d800b8016014206ac36f06d609fa068c195039d013e19985db0072006c022829d0e8d00b609586e90b91002618a804f0b960c642e180ff03d20dc41b6836b0bb203440ff85cf001200b2068c5d9009e172c18c85c303d20dc41b6836b0ba6035406885cf005b05cc231844508621cc401685c90bb60ccc39740d183d2080435c85d50b9a096406840d5830a062c2e780518d721732004c01b06de0dac0bf80530306061c13f85d10bca10c40de800908a6177412a8352809f013c2458050809f0c642e1844d01ce172402780c9074a176c10d831d06de0db4021829701a9039e00d86fa80a3010c027c3150bb1012637d85c8808b0dbc1b6831d0666176c14e828c80870dbc1b5827f05020a1414a82cb061a177200dc01b0b9603b407a85c30632177a00dc0f7003606d42e280e70222170a00dc0f70036174c07780e90b86055c2e2401b8b9201242e180e70b8a03c42ef80c1008a010c027837106de0a4c2dd80b100a2135c217807900e216f400d82630b9d014607b83c90bca0144027836d06d603aa149c0f70b9201242e180f10bbe0f242f280c1008a010c028804f06e20dbc1b6836b00de102426c80eb871a0a4c1be404981ee0124022804306e20dbc08e811b0bc216ec03781570b8a03ac06285df00f210ec39a83170bb10a4e0d0861a81ef0124027837106da07a414985df01e203ac07b85c30b8a174c08881ff0b92173c0b98463087a047408d85e10b7601bc39a82e786361762149c1e9008a010c027837106de0db414985c501ce170c17885cf02e6118c08882e685e30a4c2e280e90ba6039c2e181fb0baa044409e85c885cf1724062840900de0b0e08d85ba857304442e4429383d20114021804f06e20dbc1b682b90b7a0a4c05e80c9018e17242e1807101de10242e9846303fe05cc2e7429383d20144027837106de0db438683a5063a176c14684a1087205cc14942b980a2013c1b7836d01561d0438683a5063a176c14684a10872098c149c5cf03fe174c18c80ef0b85098e1b8836d02e607a404580190769006e0ff801b032d043612182c306b204341b483dd07b60f7c1ce400d801a1c6a11ec357097d087e07f81bc8417087c1054105843e041211dc21f047906f610f81bc80b7087c02d4031843e00c2080c21f0201075610f81d4844b087c27241cf843e073a034c069043f1514179853c8423028c10e41b581920b82008c1b50021072e15c8278834f0b44181844701990566375874882470bd4277410b86a20892043c12304760d9c1b98087021615840e4872b0b3e06ac0ed86e1090a11bc36585908217021c091859f02460d9c1b9859903b60fbc187835702b21582043c12306e60d9c043835506c60d940ed85610b2216640d583cd0112052c143814902d216b406bc10b034e1ce2043c0d704a20994131826709e6025c108808681af193406b412385e6087c131825104ce072c0918351043d08461a8812382ae12ac09141cb843e098c13382110c9a035c0e5840506a20d02108c21f06e60d9c132826304a2099c0e4823b06ca035c36f82110526159c30a8558810f17cc1af83f30612021a10fc21f05e6166a10fc36706e6087c17381db012e0bcc1f2859505e21572173c1c90e560bcc2c681470ab9087e1b98367080a100c173872b012e0bcc2c683e50aba0da41ee821e85cf0d9c1b9840505ce0bcc2ca42e787de0b9a178c35705e10dce128830486cf0d9c127834c82470eb40914367849e16021afc35f07ea17ca1b0c0af09b50d7e1af8603026e04cc2fc435f89ea19fa183c2a7060d0d4e052814e8017062c0054347879e15a219ec3470845082e05d82b70415038e19a80e2860b071c2ba4299816e))) (q (q (ReplayFast.packedGroup 6 0x10e400485cb002a0a5402982a1053e0a8c14b85df0bba17942ed801f0b86005c0578021825e16f200fc0010b8a00d41b8836f017e01e4097806b0dfe16f200bc0010b8a0dc41b68103020209e42e981650b9d005600485cb091600a4009c0010b8a00d400d8127025e04c42e485bd0baa1ad42e880a300aa06340c1818f0312174c2e785e50b9a054c0fd84ec801f000409385c4801700042e2836d05420a7c15182970bbe17742f285db020e02e40e581050352173c2e981810b990026245844d0002171400486fd0b8500262478029000f00042e2803506e20dbc08d81110b76172403780c500f1000e08e85e08003000400b8001000e06d42e480c10006176400d836d0dde0c74004849b04e6176c19985df0e02002a004c007000617642188042800f172c00080070bbe1c9401e85c9025a178a003c00102ae170c00185d900360a8406a8431091612d422683390e620c741d685c8800700040ab80030bba001c2e8836d06d6003c07d82e1001212b422e80130bca063c15383d70719004e00e85c3064e174c0c6802f0df21732004c001001e0b8400e80fb001217240ab85c30892004c2f283270ba61be439485cc802712e4000800f0dde0c740ab85c3004a001c2e880030bba029c00d818f009e177c1f8834e801f001c2e8801b0b96003c22b81d0801f000c2ee800106de127400786af007a0c7419985e30512176a007c49d0002055c2e185cb004a000c2ee80070ba2006c1b7836d0bbe0a9400785db00420a3437b85d2801f000c2ee85df054a127c004800102ae001c2e8800f063a13bc1728498801f177c2e187270b91002600081570b86009400385d100061774053801b036a137c39283ad0b96174c2ef831d031a0a9401684bb097210dc22f8059086a00bc07385db006e17342f285cf02a605ea001c003062a177a001c2b1000e1744000801b001e172c05180090026055c2e1801501fa174c0c6825b003e0b6c01085db00060aa41a585e48043028c01c829b0439007e00385d10562003c0048013002a03f42e9818d0b96028c00d80210b7a009c2ed8039003e0c8404785e2804f00842de800f0002055c16e86fe804316ec00385d10562003c0048013002a03f42e9818d0b9600040ab80a3003600cc01580e5063a007c2ed8277055a009a00fc36f06da0a6c19e40158002055c03484d1016a0482009c0250046170c2dd80f9016a01a2004c17f00c6018400785cb0562001c2e8800106e20dbc26880dd02ae172400c80bd0b86002401285d3047607342f285cf055200dc045822f0b7a01c403c400f8562001c2e8800100360dc41b780fb001e06d405c817f0b920b840ab8019017a170c01280090ba608ec0e685e50b9e0aa401b808b0b7a026403883ea8013170c00c836d06d600242f2819f039617342e781e102e206fc04585bc8013170c2e480e709b2111413d40078002001c15880130ba600242e580fb001e07540bf819b0bca173400a85df01ce136422d802f002d005600080150d5d002600380130ba6000400482ff0b8600842ef821f058205fc0cd85c9003e1732010c00700260004004814d00420bfc38881248043174c16b822d03ca1792004c0070026174c15880150012177a00ac0bb01fe087c0ea803f02fe066c2f285cf002a1732009c1a100250026003831d001200b415485e503aa036c010402d80360ce2010c00700020a6c2ed82bf04ee0bdc2f182d9026e01dc2de4009866e001c18e801b097612cc25b845f085a115407385e503aa0024026805f029d00260a6800706de0db401d828d013a176c2dd82770591001e00385d300120084016831d0b9617742ef82a5014a00ee2ef85cb00360ce425b80f2805b00242e5802d0b7a00ec06481290b9100ee00080e4805b00b42dd807302d900b600082ff00120394015c07b0e89008600485cb000e174c2ee800100360dc41b780ff056600842f281a305de08942de80b3006616ec011806d0056038417f80bd001a170a015c331004f04dc2f1402181fe0294000801b06e20dbc0c882a7004217340cd8069007602cc2de85bb0066008c382806d009e01e405e80e0804306440008027009e0b0417f85c90b86007e148802e8013001c2e980010012177c159805b039e03442f283010336173c2e686af002b009c1b6836b008a013c02584a0801302dc07d80070ba6177400d82a5001200fc03485cf02fe068c0cd80370bca173407380270946117c02a802b013616ec38b85bc80130a9407d800106de0db415a82ab0bca176c07384d7085a1cfc1464007800203f40d08007047601042f285db0012172c135801480130004004801782ae170a004c5dd014a0dbc1b680090b761c642de82e907a6092a004c0cb00f6053407e800109a20482003c0ad0b7a02dc2e580fd000204d42ea826509b9000600085cf000e03f40fe85d5003e1764004817f030e060c2f285d1044a02dc056802d0b95002601085c3004a007c2ec800701fa00042e780370012177c0f4801b06e20dbc1b6817308ce10bc21c8461002e067402485d1002617741528705084e16ec049809b008216f42ed86f105ca0a2a009c2b10176004a024c007002e06740f4837106da00042e78173085e00842e18025003e17640fe85d5006e00242ef801b0ea61774158800f0026172c057802d826a16f200bc1e906e2) (ReplayFast.packedGroup 6 0x3200ec1e9038a1b0c0be86250af5006e003801b03be159200dc01303b6001c0ef800f04ce006c0698097038a0fcc0fc83470819006e0f4801b02fa099c36181c48037004c00381df01de003c05b826704aa072400d81ef002a094c224844b088211f410682bd02fe1a1400e86bf08d6138c25881d3036206e402385ea803b0ef41e583c3081a15ca00dc1db0802077c07785c70cb606140f880170cde0fcc106847b088a05dc06784cb01860f8a00bc18503be03bc02d866b07ea083423d844508b605dc325870f0bee005c32b815b022617a200bc1a3053206c40dc85e9012a01f200ac3f307ea1a6c02d86968027001c009801503be156200ac00f03d209a413582670ab200140cd819305d60b8400e81628027156c007826b04ce09a434e855904561582007c26704d2002412482470ce2158a005c2e30ab900261208012800f005413381e9000e06d413482e104460064005826b0012097405b81eb0c6e085c045800f0ab5005613381e9000e06d4134822304d6002c004825d0c6a085c009c2470ab5003e0f581c10bdd00260f4800705c2007435b400783d209ac13380070326002c134800902aa0904007862f0c5607741108564801f07b409e81430c6e1c3c2f7400b84d6099c321809707e60fd4324805b0c8d0026320864503da18c2003c1f3000e18fc0f78632800f07b40f5862c80070424001400583c60982001c699021219b40f7869e8003001400585c30006177c00380150b9600042dd811300261722000c0030bbe002c2e18005002a172c05c80070002171405f800f006a006c1b8836f06da1bf4006844300d601b421685bd0dfe002404640038046001400185bd0042176c00b85bb0002171400585c3017e003c01a837106de0db417282fb0bc60ca4147849b081201bc19585c8800700842ed80170b7600042e2800b0b8602fc00780050006176401a837106de0db40368421081210e424d802305ca0a3c00f828b002a03642f280530b9605cc08380b90462173a011c005002a009a010c0010b8a001400185d904ee0cbc2f180210006176413b8005065e178c01180010b8a04fc1b085c8804f0c2c2e540238002171400282f9004305142de401f86de0db414e828a802f001400187110bb1002e002800b0572001400085c5027e04ec2f1808f0b79001e18e80050006176400080070b89003e00280250046170c2dd811b0015001e19183250bc6048c2ed4005800a177c00185d9000e0c442f04007802e003c35a85d1003e001c2e585bb0bba0b44052801b04be0d4c2298457087a127c04f8083060e06c42e681670bc9007e007801700ea02a200bc0010b8a001c01085ca801f1724003800f0b95001e00185d9000a177c15980010b8a00d400d837106de041c00385c9018a007c2dd802300de01e422180270b7a02ac03480170df6170a013c0010276171200bc36f06e200042e280070b92031400f85bb004600d4037840908c6177405080030bb200142ef82b3003601840bf8425002e0a9c2f2401f803e046c2e1401f8002171400385c9018a00d400d837106de0094006806b00e216f4058808a802700042e2803500360dc4062802506de003403885bd019a110c216806b06da04fc2f184c505fa0026172828f0bb5001e00f80050bbe000c2ec83110bc200042e281110b8602fc2ee801b02b21c3c2de40058002171400485cb000a02fc06282b90b85001600485cb004e177415280010b8a00d41b8836f000a004c2e480070b7a00b4259807900da007a003c5dd0012172c00280130b92001c2e1801b02261d342dd82e5005204542f0402981420a940d34013800e170c1528726800f009c15280030bb200042e2801b0222172409d85bd000e12cc1a7832d0025009e01280230586170a002c0090b96177400085c5000a16f409d85c9022a178400d81110b86056400fc1130b75001600085c5064600142f1401387e2174c32a85e48013177415280010b8a00242e180130266178a009c0010b8a0094009812f0b7a001400d81508013177415280010b8a049c09785c90b7a046435a85e10ba2045c2dd802305a208e400940058006176400085c5063a0c9439085da8007000c2ef836b06de0024002400b802a172a001c00906de0dac00f85dd056e009c2e5800304fa0b2c1864003803e177415b80270b96041c05c806902fe000c2e182a3052e002c2f285db08c604140d4845b0ba600bc2e64027803e00542ee401f86de0dac004828480070024014836f06d6007c2f282a304fa000c2e580270ba600ac00085c5006a006c1b6836b041617440c780a300aa128c1ea838c804f000c2e5836f06d6002400f85e5054609f40818029000217141b681910072174401385dd056e02ec0de803f0336173c2e683f303020e3c251846680070dac1b78009003e1794151827d023616ec1698002803f040c004802906de0dac15d801f04fa0b2c01985dd03aa174401885d300720c342e540398002171401a801b042100c601985dd06de0dac004801f04fa040c0188313016a178416985ba80670dac1b78009003e009c13e402b8bba009e16782cd0b76047c2f0401f82060dc41b58053053e0a5c2ee85db03aa174400a85cb001602e423181a908b617340ae81b30585005600085c5024e04bc09985c90b7a124c2f14009805200042e28495091e)) (q (ReplayFast.packedGroup 5 0x244123816f032e1832001c00d000e0cfc0098245001209342ba85b1000615f2006c5950013004c3958007067e00242d84007802600542cd8011001a19342ca857d0b1a003c0ed855d000e02241e681ab029605240b480d6802b166c04b85b10836042c2c240118b36004c1a884aa801b00342cd82450aea0d440088013868a16c2008c2510ca100362cd800d0489003e1ad858c801b15d42d885950ad6043c2be822b001e16cc1ae83e70019003e2ca856b021e15f4128864d012e16342ae85b104861b8c242834909a60e241bb400d84261572004c5a30aba16342cd857d07660432003c58d0b5215741438594800b025c20c856f0b4e001400582df00ae106412786c30b5a0e2c0038227046606dc2ab400780ae0b7c12784fd0002071c10381d6800b0b7c20c85a700ae160400282ed04a20e9c1e883cf00ce10642c882e307160ebc086820f0b3e024439c400585be001411384190b4e15bc2c081d900ae071c1f2820905c608fc02e85ad09e61b0c043800703ea07dc0b480d9098e1664032872b06c609c40a68008800f13cc1aa83cf035611dc23984f109c61644370864d0b3d001620c85a70b0200140e3800b0ade08241f281d908020e2c1d784cf047e120c10a847108ea125c16281e703ee0fe4061831f05421b3a002c2df0832169c00285810716015c1768251079e0b8c033823704861a9a002c4190ade0e2c1148557036e002a001c3ef07f6076c120830f073608f41878374800309b4137800104d209ac133814d03920714361830509fa0bb400183d1001600140bc864f000e0bcc004c5910b3e06ec2c04007800e0d342c6856b0b3608ac0a340078b42160c0dd8592800b099c000830504d60654101400384ce0004182826b040900060e2826704d6000408e81e902ae044437680050006099c36181e90002055c134826b05d610140e480090ac216b42d88581035601fc2d3400584ce1b0c0f4817c8003099c13481e9000200140d7826b001e001c12a8223044206b4089815502c20bac04b800d0bda198434480110d1d003617583f3002a07bc00b866e800b06d411140018026003c0f4826b04ce00040e286c302fa1a3c0b7857b04ce1b0c13582690d3a16b411585688003004c007800703d209a4135826704aa072400d801d03b60864242848308de0004006816903261afc00283cb0ae100360f480b705d603ec0da86ef05c219dc18e8019017a022c30b800d0d460cc40a086a4801b0fd416a833b0d160a540cd80688003175c00080ef004a07a4361817d05d61a4c07d81b50dde0b8401b81f102d619dc39e840f003202f426280e309d6185c350807104ea) (ReplayFast.packedGroup 1 0x28013048a000c127840d0d86002c1d483d10b520b1c2c682350dda15d40448001035e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12490 : (runProg 5 (evenMask 217) (s12490,get4 s12490 0) p12490).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6079 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6535 := (m.poolC false [29, 30] [60] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  intro h15 h48 h64 h78 h87 h106 h112 h120 h122
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s12490 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1384,(R u57 (R u53 Z3123 53) 57),Z6936⟩,⟨(R Z253 u14 14),(R Z1737 u42 42),Z3591,Z7483⟩,⟨(R u68 Z586 68),Z2033,Z3886,(R u68 Z586 68)⟩,⟨(R u4 Z973 4),(R (R Z2665 u113 113) u123 123),(R (R (R Z5570 u48 48) u112 112) u126 126),(R u4 Z973 4)⟩⟩,⟨⟨(R u65 Z34 65),(R (R Z1495 u89 89) u125 125),Z3317,Z7010⟩,⟨(R u4 Z347 4),(R u4 Z1833 4),Z3649,Z7734⟩,⟨(R u78 Z699 78),Z2194,(R Z4446 u114 114),(R u78 Z699 78)⟩,⟨(R u68 Z1013 68),(R u53 Z2736 53),(R (R Z5833 u120 120) u126 126),(R u68 Z1013 68)⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),(R u15 Z1565 15),Z3376,Z7118⟩,⟨(R u1 Z392 1),(R u53 Z1883 53),Z3737,(R u1 Z392 1)⟩,⟨(R u15 Z720 15),Z2300,(R (R (R Z4663 u48 48) u112 112) u124 124),(R u15 Z720 15)⟩,⟨Z1146,(R u53 Z2809 53),Z6079,Z1146⟩⟩,⟨⟨(R u68 Z169 68),Z1633,Z3498,Z7239⟩,⟨Z543,Z1974,Z3801,Z543⟩,⟨(R Z911 u90 90),Z2438,(R (R (R (R Z5296 u48 48) u87 87) u112 112) u126 126),(R Z911 u90 90)⟩,⟨Z1302,(R u57 Z2928 57),Z6553,Z1302⟩⟩⟩,⟨⟨⟨(R u1 Z14 1),Z1398,Z3237,Z6947⟩,⟨(R u15 Z301 15),Z1787,Z3596,Z7513⟩,⟨(R u68 Z592 68),(R Z2079 u120 120),(R Z4182 u126 126),(R u68 Z592 68)⟩,⟨(R u4 Z982 4),Z2671,(R (R (R Z5636 u48 48) u112 112) u126 126),(R u4 Z982 4)⟩⟩,⟨⟨(R u4 (R u1 Z39 1) 4),Z1505,Z3331,Z7034⟩,⟨(R u68 Z361 68),(R u4 Z1838 4),Z3686,Z7797⟩,⟨(R u15 Z707 15),Z2207,(R (R Z4486 u48 48) u112 112),(R u15 Z707 15)⟩,⟨(R u53 Z1032 53),(R u117 Z2745 117),(R (R (R Z5843 u48 48) u112 112) u120 120),(R u53 Z1032 53)⟩⟩,⟨⟨(R u4 Z152 4),(R u15 Z1572 15),Z3417,Z7143⟩,⟨(R u65 Z424 65),(R u117 Z1911 117),Z3756,(R u65 Z424 65)⟩,⟨(R u15 Z729 15),Z2321,(R (R Z4678 u114 114) u120 120),(R u15 Z729 15)⟩,⟨Z1182,(R u53 Z2820 53),Z6253,Z1182⟩⟩,⟨⟨(R u68 Z174 68),Z1646,Z3530,Z7254⟩,⟨(R u4 Z554 4),Z1984,Z3830,(R u4 Z554 4)⟩,⟨Z917,(R (R Z2449 u79 79) u112 112),(R (R (R Z5398 u48 48) u90 90) u112 112),Z917⟩,⟨Z1341,(R u57 Z3012 57),Z6755,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R Z1444 u90 90) u124 124),(R (R Z3263 u123 123) u125 125),Z6982⟩,⟨(R (R Z333 u79 79) u87 87),Z1813,Z3633,Z7584⟩,⟨(R u78 Z679 78),(R u106 Z2173 106),(R (R Z4246 u87 87) u126 126),(R u78 Z679 78)⟩,⟨(R u4 Z990 4),(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R (R Z5736 u48 48) u112 112) u126 126),(R u4 Z990 4)⟩⟩,⟨⟨(R u68 (R u65 Z65 65) 68),Z1518,Z3352,Z7043⟩,⟨(R u68 Z371 68),(R u68 Z1857 68),Z3722,(R u68 Z371 68)⟩,⟨(R u15 Z711 15),Z2222,(R Z4538 u120 120),(R u15 Z711 15)⟩,⟨Z1076,(R u53 Z2755 53),(R (R (R (R Z5848 u48 48) u112 112) u120 120) u126 126),Z1076⟩⟩,⟨⟨(R u4 Z156 4),Z1586,Z3465,Z7197⟩,⟨(R (R Z466 u14 14) u42 42),Z1939,Z3787,(R (R Z466 u14 14) u42 42)⟩,⟨(R u1 Z814 1),(R u106 (R u78 Z2381 78) 106),(R (R (R Z5081 u48 48) u90 90) u112 112),(R u1 Z814 1)⟩,⟨Z1197,(R u117 Z2846 117),Z6453,Z1197⟩⟩,⟨⟨(R u1 Z186 1),(R Z1658 u128 128),Z3566,Z7284⟩,⟨(R u4 Z561 4),Z2002,Z3861,(R u4 Z561 4)⟩,⟨Z940,(R u57 (R u53 Z2525 53) 57),(R (R (R Z5402 u48 48) u90 90) u112 112),Z940⟩,⟨Z1350,(R u64 Z3069 64),Z6895,Z1350⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1469,(R u64 Z3275 64),Z6995⟩,⟨(R u4 Z340 4),(R u4 Z1825 4),Z3642,Z7601⟩,⟨(R u78 Z685 78),(R u122 (R u106 Z2178 106) 122),(R (R Z4394 u48 48) u112 112),(R u78 Z685 78)⟩,⟨(R u68 Z1006 68),(R u53 Z2724 53),(R (R (R Z5800 u48 48) u112 112) u126 126),(R u68 Z1006 68)⟩⟩,⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z1548 u90 90) u126 126),Z3359,Z7086⟩,⟨(R u68 Z378 68),(R u68 Z1863 68),Z3729,(R u68 Z378 68)⟩,⟨(R u15 Z715 15),(R (R Z2264 u42 42) u48 48),(R (R Z4622 u48 48) u112 112),(R u15 Z715 15)⟩,⟨Z1114,(R u53 Z2763 53),(R (R (R Z5852 u48 48) u112 112) u126 126),Z1114⟩⟩,⟨⟨(R u68 Z165 68),Z1612,Z3488,Z7217⟩,⟨(R u15 Z512 15),Z1962,Z3794,(R u15 Z512 15)⟩,⟨Z882,(R u15 Z2416 15),(R (R (R (R Z5201 u48 48) u87 87) u90 90) u112 112),Z882⟩,⟨(R u57 Z1242 57),(R u64 Z2879 64),Z6537,(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z214 65),(R u65 Z1698 65),Z3579,Z7434⟩,⟨(R u68 Z574 68),Z2010,Z3874,(R u68 Z574 68)⟩,⟨(R Z966 u87 87),Z2635,(R (R (R Z5492 u48 48) u112 112) u126 126),(R Z966 u87 87)⟩,⟨Z1367,(R Z3076 u58 58),Z6912,Z1367⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1389 u89 89) u123 123),(R u64 Z3173 64),Z6941⟩,⟨(R Z254 u14 14),(R Z1761 u114 114),Z3593,Z7486⟩,⟨(R u68 Z587 68),(R Z2052 u48 48),Z4138,(R u68 Z587 68)⟩,⟨(R u4 Z976 4),Z2666,(R (R Z5582 u120 120) u126 126),(R u4 Z976 4)⟩⟩,⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z1496 u89 89) u125 125),Z3319,Z7013⟩,⟨(R u4 Z351 4),(R u4 Z1834 4),Z3651,Z7736⟩,⟨(R u78 Z701 78),Z2196,Z4450,(R u78 Z701 78)⟩,⟨(R u68 Z1015 68),(R u117 Z2737 117),(R (R (R (R Z5839 u48 48) u112 112) u114 114) u120 120),(R u68 Z1015 68)⟩⟩,⟨⟨(R u4 Z145 4),(R u15 Z1567 15),Z3412,Z7119⟩,⟨(R u1 Z396 1),(R u53 Z1885 53),Z3738,(R u1 Z396 1)⟩,⟨(R u15 Z722 15),Z2318,(R (R (R Z4666 u48 48) u112 112) u126 126),(R u15 Z722 15)⟩,⟨Z1151,(R u53 Z2810 53),Z6129,Z1151⟩⟩,⟨⟨(R u68 Z171 68),Z1634,Z3500,Z7244⟩,⟨(R Z544 u79 79),Z1976,Z3803,(R Z544 u79 79)⟩,⟨(R (R Z914 u90 90) u114 114),Z2439,(R (R (R Z5297 u48 48) u87 87) u112 112),(R (R Z914 u90 90) u114 114)⟩,⟨Z1305,(R (R u57 Z2929 57) u58 58),Z6557,Z1305⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),Z1415,(R (R (R Z3258 u123 123) u125 125) u128 128),Z6953⟩,⟨(R (R Z328 u79 79) u87 87),Z1788,Z3613,Z7522⟩,⟨Z599,(R (R Z2081 u112 112) u120 120),(R Z4202 u87 87),Z599⟩,⟨(R u4 Z984 4),Z2677,(R (R (R Z5690 u48 48) u112 112) u124 124),(R u4 Z984 4)⟩⟩,⟨⟨(R u68 (R u65 Z62 65) 68),Z1507,Z3337,Z7039⟩,⟨(R u68 Z365 68),(R u68 Z1848 68),Z3691,Z7800⟩,⟨(R u15 Z708 15),Z2212,(R Z4498 u120 120),(R u15 Z708 15)⟩,⟨(R u53 Z1038 53),(R u117 Z2751 117),(R (R (R Z5844 u48 48) u112 112) u124 124),(R u53 Z1038 53)⟩⟩,⟨⟨(R u4 Z153 4),(R u15 Z1573 15),Z3418,Z7179⟩,⟨Z440,Z1924,Z3763,Z440⟩,⟨(R u15 Z731 15),(R (R Z2342 u105 105) u125 125),(R (R Z4686 u114 114) u126 126),(R u15 Z731 15)⟩,⟨Z1184,(R u53 Z2821 53),Z6309,Z1184⟩⟩,⟨⟨Z175,Z1649,Z3538,Z7260⟩,⟨(R u4 Z555 4),Z1986,Z3837,(R u4 Z555 4)⟩,⟨Z928,(R u57 (R u53 Z2512 53) 57),(R (R (R (R Z5399 u48 48) u90 90) u112 112) u120 120),Z928⟩,⟨Z1346,(R u57 Z3013 57),Z6809,Z1346⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1445 u124 124),(R u64 Z3265 64),Z6986⟩,⟨Z334,Z1814,Z3635,Z7588⟩,⟨(R u78 Z680 78),(R u106 Z2175 106),(R Z4262 u90 90),(R u78 Z680 78)⟩,⟨(R u68 Z999 68),(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R Z5748 u120 120) u126 126),(R u68 Z999 68)⟩⟩,⟨⟨(R u4 (R u1 Z89 1) 4),Z1528,Z3353,Z7044⟩,⟨(R u68 Z372 68),(R u68 Z1859 68),Z3725,(R u68 Z372 68)⟩,⟨(R u15 Z712 15),Z2224,(R Z4540 u120 120),(R u15 Z712 15)⟩,⟨Z1088,(R u53 Z2758 53),(R (R (R Z5849 u48 48) u112 112) u120 120),Z1088⟩⟩,⟨⟨(R u4 Z157 4),Z1592,Z3470,Z7198⟩,⟨Z493,Z1942,Z3789,Z493⟩,⟨(R u65 Z840 65),(R u78 Z2383 78),(R (R Z5108 u48 48) u112 112),(R u65 Z840 65)⟩,⟨(R (R Z1231 u87 87) u120 120),(R u64 Z2876 64),Z6493,(R (R Z1231 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z202 65),(R u1 Z1663 1),Z3574,Z7287⟩,⟨(R u4 Z563 4),Z2003,Z3866,(R u4 Z563 4)⟩,⟨Z941,(R Z2581 u58 58),(R (R Z5414 u90 90) u120 120),Z941⟩,⟨Z1358,(R u64 Z3070 64),Z6906,Z1358⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1471,(R u64 Z3277 64),Z6998⟩,⟨(R u4 Z341 4),(R u4 Z1827 4),Z3644,Z7603⟩,⟨(R u78 Z689 78),(R u122 (R u106 Z2182 106) 122),(R Z4414 u126 126),(R u78 Z689 78)⟩,⟨(R u68 Z1008 68),(R u53 Z2731 53),(R (R (R Z5819 u48 48) u112 112) u120 120),(R u68 Z1008 68)⟩⟩,⟨⟨(R u68 (R u65 Z115 65) 68),Z1553,Z3372,Z7096⟩,⟨(R u68 Z379 68),(R u68 Z1864 68),Z3730,(R u68 Z379 68)⟩,⟨(R u15 Z716 15),(R Z2266 u42 42),(R (R (R Z4658 u48 48) u112 112) u120 120),(R u15 Z716 15)⟩,⟨Z1124,(R u117 Z2789 117),Z5989,Z1124⟩⟩,⟨⟨(R u68 Z166 68),Z1623,Z3489,Z7218⟩,⟨Z523,Z1963,Z3797,Z523⟩,⟨Z885,(R u15 Z2419 15),(R (R (R Z5228 u48 48) u87 87) u112 112),Z885⟩,⟨(R u57 Z1248 57),(R u57 Z2920 57),Z6541,(R u57 Z1248 57)⟩⟩,⟨⟨Z228,(R Z1734 u42 42),Z3582,Z7441⟩,⟨(R u68 Z577 68),Z2012,Z3875,(R u68 Z577 68)⟩,⟨Z967,Z2645,(R (R Z5567 u48 48) u112 112),Z967⟩,⟨Z1372,(R u57 (R u53 Z3110 53) 57),Z6913,Z1372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z1390 u89 89) u123 123),(R u64 Z3174 64),Z6942⟩,⟨(R u78 Z274 78),Z1765,Z3594,Z7492⟩,⟨(R u68 Z589 68),(R Z2055 u48 48),(R (R Z4162 u48 48) u112 112),(R u68 Z589 68)⟩,⟨(R u4 Z978 4),Z2667,(R (R (R Z5634 u48 48) u112 112) u120 120),(R u4 Z978 4)⟩⟩,⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z1498 u89 89) u125 125),Z3323,Z7028⟩,⟨(R u4 Z352 4),(R u4 Z1836 4),Z3682,Z7738⟩,⟨(R u78 Z704 78),Z2198,(R Z4454 u120 120),(R u78 Z704 78)⟩,⟨(R u68 Z1016 68),(R u117 Z2740 117),(R (R (R (R Z5840 u48 48) u112 112) u114 114) u124 124),(R u68 Z1016 68)⟩⟩,⟨⟨(R u4 Z149 4),Z1568,Z3413,Z7128⟩,⟨(R u1 Z398 1),(R u53 Z1887 53),Z3739,(R u1 Z398 1)⟩,⟨(R u15 Z723 15),Z2319,(R (R (R Z4668 u48 48) u112 112) u126 126),(R u15 Z723 15)⟩,⟨Z1153,(R u53 Z2818 53),Z6193,Z1153⟩⟩,⟨⟨(R u68 Z172 68),Z1637,Z3505,Z7245⟩,⟨(R Z545 u79 79),Z1977,Z3806,(R Z545 u79 79)⟩,⟨(R (R Z915 u90 90) u114 114),Z2441,(R (R (R Z5333 u48 48) u90 90) u112 112),(R (R Z915 u90 90) u114 114)⟩,⟨(R Z1310 u58 58),(R u57 Z3003 57),Z6561,(R Z1310 u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),Z1420,(R (R (R Z3259 u123 123) u125 125) u128 128),Z6962⟩,⟨(R Z329 u79 79),Z1789,Z3620,Z7578⟩,⟨(R u15 Z615 15),(R (R Z2082 u112 112) u120 120),(R (R (R Z4226 u48 48) u87 87) u112 112),(R u15 Z615 15)⟩,⟨(R u4 Z987 4),Z2689,(R (R (R Z5734 u48 48) u112 112) u120 120),(R u4 Z987 4)⟩⟩,⟨⟨(R u68 (R u65 Z63 65) 68),Z1509,Z3341,Z7040⟩,⟨(R u68 Z366 68),(R u68 Z1851 68),Z3692,Z7805⟩,⟨(R u15 Z709 15),Z2215,(R Z4506 u126 126),(R u15 Z709 15)⟩,⟨(R u117 Z1058 117),(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R (R Z5845 u48 48) u112 112) u126 126),(R u117 Z1058 117)⟩⟩,⟨⟨(R u4 Z154 4),Z1580,Z3420,Z7191⟩,⟨(R (R Z462 u14 14) u42 42),Z1935,Z3775,(R (R Z462 u14 14) u42 42)⟩,⟨Z758,(R (R Z2346 u105 105) u125 125),(R Z4694 u120 120),Z758⟩,⟨Z1186,(R u53 Z2822 53),Z6361,Z1186⟩⟩,⟨⟨(R u1 Z176 1),(R Z1654 u128 128),Z3539,Z7261⟩,⟨(R u4 Z557 4),Z1995,Z3854,(R u4 Z557 4)⟩,⟨Z930,(R u57 (R u53 Z2518 53) 57),(R (R (R (R Z5400 u48 48) u90 90) u112 112) u124 124),Z930⟩,⟨Z1347,(R u57 Z3014 57),Z6830,Z1347⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1446 u90 90) u124 124),(R u64 Z3266 64),Z6989⟩,⟨(R u4 Z335 4),Z1818,Z3639,Z7595⟩,⟨(R u78 Z682 78),(R u122 (R u106 Z2176 106) 122),(R (R (R Z4286 u48 48) u90 90) u112 112),(R u78 Z682 78)⟩,⟨(R u68 Z1002 68),(R (R Z2717 u120 120) u124 124),(R (R (R Z5798 u48 48) u112 112) u120 120),(R u68 Z1002 68)⟩⟩,⟨⟨(R u4 (R u1 Z90 1) 4),(R u78 Z1529 78),Z3355,Z7055⟩,⟨(R u68 Z373 68),(R u68 Z1860 68),Z3726,(R u68 Z373 68)⟩,⟨(R u15 Z713 15),Z2233,(R Z4546 u126 126),(R u15 Z713 15)⟩,⟨Z1093,(R u53 Z2760 53),(R (R (R (R Z5850 u48 48) u112 112) u124 124) u126 126),Z1093⟩⟩,⟨⟨(R u4 Z158 4),Z1606,Z3471,Z7200⟩,⟨(R u15 Z500 15),Z1943,Z3792,(R u15 Z500 15)⟩,⟨(R u65 Z849 65),Z2401,(R (R (R Z5175 u48 48) u112 112) u124 124),(R u65 Z849 65)⟩,⟨(R (R Z1233 u87 87) u120 120),(R u64 Z2877 64),Z6533,(R (R Z1233 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z212 65),(R u1 Z1674 1),Z3575,Z7290⟩,⟨(R u4 Z564 4),Z2008,Z3868,(R u4 Z564 4)⟩,⟨Z943,(R Z2582 u58 58),(R (R (R Z5490 u48 48) u112 112) u120 120),Z943⟩,⟨Z1363,(R u64 Z3071 64),Z6907,Z1363⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1472,(R u64 Z3279 64),Z7007⟩,⟨(R u4 Z345 4),(R u4 Z1828 4),Z3645,Z7688⟩,⟨(R u78 Z691 78),Z2189,Z4422,(R u78 Z691 78)⟩,⟨(R u68 Z1010 68),(R u53 Z2732 53),(R (R (R Z5820 u48 48) u112 112) u124 124),(R u68 Z1010 68)⟩⟩,⟨⟨(R u68 (R u65 Z116 65) 68),(R u15 Z1561 15),Z3373,Z7097⟩,⟨Z387,Z1871,Z3732,Z387⟩,⟨(R u15 Z717 15),(R Z2267 u48 48),(R (R (R Z4660 u48 48) u112 112) u120 120),(R u15 Z717 15)⟩,⟨Z1125,Z2806,Z6061,Z1125⟩⟩,⟨⟨(R u68 Z167 68),(R u64 Z1625 64),Z3493,Z7223⟩,⟨(R Z540 u79 79),Z1972,Z3799,(R Z540 u79 79)⟩,⟨Z887,(R u15 Z2420 15),(R (R (R (R Z5294 u48 48) u87 87) u112 112) u120 120),Z887⟩,⟨Z1299,(R u57 Z2926 57),Z6545,Z1299⟩⟩,⟨⟨(R Z249 u14 14),Z1735,Z3586,Z7450⟩,⟨(R u68 Z580 68),Z2021,Z3881,(R u68 Z580 68)⟩,⟨(R Z968 u87 87),Z2649,(R (R (R Z5568 u48 48) u112 112) u120 120),(R Z968 u87 87)⟩,⟨Z1373,(R u57 (R u53 Z3116 53) 57),Z6915,Z1373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z1394,(R Z3183 u58 58),Z6944⟩,⟨Z277,Z1782,Z3595,Z7502⟩,⟨(R u68 Z590 68),(R Z2056 u48 48),(R Z4174 u120 120),(R u68 Z590 68)⟩,⟨(R u4 Z980 4),Z2668,(R (R (R Z5635 u48 48) u112 112) u124 124),(R u4 Z980 4)⟩⟩,⟨⟨(R u4 (R u1 Z38 1) 4),Z1500,Z3325,Z7031⟩,⟨(R u4 Z353 4),(R u4 Z1837 4),Z3684,Z7739⟩,⟨(R u15 Z706 15),Z2204,(R Z4462 u126 126),(R u15 Z706 15)⟩,⟨(R u53 Z1027 53),(R u117 Z2744 117),(R (R (R (R Z5841 u48 48) u112 112) u114 114) u126 126),(R u53 Z1027 53)⟩⟩,⟨⟨(R u4 Z150 4),(R u15 Z1570 15),Z3415,Z7140⟩,⟨(R u65 Z415 65),(R u117 Z1905 117),Z3741,(R u65 Z415 65)⟩,⟨(R u15 Z728 15),Z2320,(R (R Z4670 u48 48) u112 112),(R u15 Z728 15)⟩,⟨Z1155,(R u53 Z2819 53),Z6197,Z1155⟩⟩,⟨⟨(R u68 Z173 68),Z1640,Z3506,Z7248⟩,⟨(R u4 Z548 4),Z1982,Z3823,(R u4 Z548 4)⟩,⟨(R (R Z916 u90 90) u114 114),Z2444,(R (R (R Z5366 u48 48) u90 90) u112 112),(R (R Z916 u90 90) u114 114)⟩,⟨(R Z1311 u58 58),(R u57 Z3011 57),Z6725,(R Z1311 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R Z1441 u90 90),(R (R (R Z3260 u123 123) u125 125) u128 128),Z6976⟩,⟨(R (R Z332 u79 79) u87 87),Z1791,Z3632,Z7579⟩,⟨(R u78 Z635 78),(R u57 Z2095 57),(R (R Z4238 u87 87) u120 120),(R u78 Z635 78)⟩,⟨(R u4 Z989 4),Z2690,(R (R (R Z5735 u48 48) u112 112) u124 124),(R u4 Z989 4)⟩⟩,⟨⟨(R u68 (R u65 Z64 65) 68),Z1511,Z3351,Z7042⟩,⟨(R u68 Z367 68),(R u68 Z1854 68),Z3696,(R u68 Z367 68)⟩,⟨(R u15 Z710 15),Z2220,(R (R Z4526 u48 48) u112 112),(R u15 Z710 15)⟩,⟨(R u117 Z1067 117),(R u53 Z2754 53),(R (R (R (R Z5847 u48 48) u112 112) u120 120) u124 124),(R u117 Z1067 117)⟩⟩,⟨⟨(R u4 Z155 4),Z1583,Z3462,Z7192⟩,⟨(R Z464 u42 42),Z1937,Z3778,(R Z464 u42 42)⟩,⟨(R (R Z784 u14 14) u48 48),Z2348,(R (R Z4714 u120 120) u126 126),(R (R Z784 u14 14) u48 48)⟩,⟨Z1191,(R u117 Z2843 117),Z6409,Z1191⟩⟩,⟨⟨(R u1 Z180 1),(R Z1655 u128 128),Z3540,Z7263⟩,⟨(R u4 Z560 4),Z2001,Z3860,(R u4 Z560 4)⟩,⟨Z935,(R u57 (R u53 Z2524 53) 57),(R (R (R (R Z5401 u48 48) u90 90) u112 112) u126 126),Z935⟩,⟨Z1349,(R u57 Z3015 57),Z6890,Z1349⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1450,(R u64 Z3269 64),Z6992⟩,⟨(R u4 Z339 4),(R u4 Z1822 4),Z3641,Z7600⟩,⟨(R u78 Z683 78),(R u106 Z2177 106),(R (R Z4342 u48 48) u112 112),(R u78 Z683 78)⟩,⟨(R u68 Z1004 68),(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R (R Z5799 u48 48) u112 112) u124 124),(R u68 Z1004 68)⟩⟩,⟨⟨(R u4 (R u1 Z91 1) 4),(R u78 Z1540 78),Z3357,Z7057⟩,⟨(R u68 Z377 68),(R u68 Z1862 68),Z3727,(R u68 Z377 68)⟩,⟨(R u15 Z714 15),Z2242,(R (R Z4594 u48 48) u112 112),(R u15 Z714 15)⟩,⟨Z1098,(R u53 Z2762 53),(R (R (R Z5851 u48 48) u112 112) u124 124),Z1098⟩⟩,⟨⟨(R u68 Z164 68),Z1611,Z3472,Z7206⟩,⟨(R u15 Z506 15),Z1961,Z3793,(R u15 Z506 15)⟩,⟨Z864,(R u15 Z2414 15),(R (R (R Z5176 u48 48) u112 112) u126 126),Z864⟩,⟨(R u57 Z1239 57),Z2878,Z6535,(R u57 Z1239 57)⟩⟩,⟨⟨(R u65 Z213 65),(R u65 Z1689 65),Z3577,Z7353⟩,⟨(R u4 Z566 4),Z2009,Z3873,(R u4 Z566 4)⟩,⟨(R Z964 u87 87),Z2634,(R (R (R Z5491 u48 48) u112 112) u124 124),(R Z964 u87 87)⟩,⟨Z1364,Z3072,Z6908,Z1364⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1473,(R u64 Z3282 64),Z7009⟩,⟨(R u4 Z346 4),(R u4 Z1831 4),Z3647,Z7701⟩,⟨(R u78 Z696 78),Z2193,(R (R Z4442 u48 48) u112 112),(R u78 Z696 78)⟩,⟨(R u68 Z1012 68),(R u53 Z2735 53),(R (R (R Z5821 u48 48) u112 112) u126 126),(R u68 Z1012 68)⟩⟩,⟨⟨(R u68 (R u65 Z117 65) 68),Z1564,Z3375,Z7098⟩,⟨(R u1 Z389 1),(R u53 Z1874 53),Z3735,(R u1 Z389 1)⟩,⟨(R u15 Z718 15),Z2295,(R (R (R Z4661 u48 48) u112 112) u124 124),(R u15 Z718 15)⟩,⟨Z1135,(R u53 Z2807 53),Z6077,Z1135⟩⟩,⟨⟨(R u68 Z168 68),(R u64 Z1626 64),Z3495,Z7238⟩,⟨(R Z541 u79 79),Z1973,Z3800,(R Z541 u79 79)⟩,⟨Z888,(R u15 Z2421 15),(R (R (R (R Z5295 u48 48) u87 87) u112 112) u124 124),Z888⟩,⟨Z1300,(R u57 Z2927 57),Z6549,Z1300⟩⟩,⟨⟨(R Z250 u14 14),(R Z1736 u42 42),Z3589,Z7480⟩,⟨(R u68 Z581 68),Z2030,Z3882,(R u68 Z581 68)⟩,⟨Z970,(R (R Z2661 u113 113) u123 123),(R (R (R Z5569 u48 48) u112 112) u124 124),Z970⟩,⟨Z1375,(R u57 (R u53 Z3122 53) 57),Z6935,Z1375⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12490 ok12490)
