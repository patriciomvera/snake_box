import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s24523 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 6442680327) (lf 155655) (lf 155655)) (node (lf 855771350710796430) (lf 1035922479140929580) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1026930679425286276) (lf 639588119208902668) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 7449927759)) (node (node (lf 1812062219) (lf 126452763508790) (lf 1812062219) (lf 1812062219)) (node (lf 11879653543) (lf 8486430117691059191866) (lf 11879653543) (lf 11879653543)) (node (lf 114912858300559) (lf 828740403070435342) (lf 114912858300559) (lf 114912858300559)) (lf 8523800663)) (node (node (lf 1812127763) (lf 1026907583170199580) (lf 1812127763) (lf 1812127763)) (node (lf 97318524526737) (lf 1022408384407977998) (lf 97318524526737) (lf 97318524526737)) (node (lf 9076770979996205891734) (lf 7010483408616565243930) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3326217)) (node (node (lf 10671579283) (lf 1135023662652096540) (lf 10671579283) (lf 10671579283)) (node (lf 3959791645) (lf 1022431475628900388) (lf 3959791645) (lf 3959791645)) (node (lf 1892579) (lf 7674701309857208188966) (lf 1892579) (lf 1892579)) (lf 3457359))) (node (node (node (lf 1597579) (lf 963857190602063902) (lf 1597579) (lf 1597579)) (node (lf 11476967587) (lf 837765192095285294) (lf 11476967587) (lf 11476967587)) (node (lf 7896134315035445444742) (lf 5903651734897633214476) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16040927409)) (node (node (lf 81000834017446539126980612) (lf 139646903238732) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11611234443) (lf 139646433230924) (lf 11611234443) (lf 11611234443)) (node (lf 114912791167120) (lf 7010483405318030360596) (lf 114912791167120) (lf 114912791167120)) (lf 17248985321)) (node (node (lf 83418980840616371656237060) (lf 1144008871808172060) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1482805) (lf 1022424877485293588) (lf 1482805) (lf 1482805)) (node (lf 14832787611) (lf 7010510433512864399392) (lf 14832787611) (lf 14832787611)) (lf 3326229)) (node (node (lf 6241361947) (lf 6862972508620426952734) (lf 6241361947) (lf 6241361947)) (node (lf 4228341791) (lf 1022421580829409328) (lf 4228341791) (lf 4228341791)) (node (lf 9003074083391570215076) (lf 1153030368069730352) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3408225))) (node (node (node (lf 319495) (lf 1135001673023848492) (lf 319495) (lf 319495)) (node (lf 99517413531813) (lf 9372080992216517935150) (lf 99517413531813) (lf 99517413531813)) (node (lf 13490512069) (lf 1153018271025725452) (lf 13490512069) (lf 13490512069)) (lf 1153052362329948336)) (node (node (lf 113810124955787) (lf 1035944471454072916) (lf 113810124955787) (lf 113810124955787)) (node (lf 130304007577765) (lf 1035945568885276758) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311307530389) (lf 693636812295585814) (lf 119311307530389) (lf 119311307530389)) (lf 1024123)) (node (node (lf 118208171532435) (lf 954862082686615580) (lf 118208171532435) (lf 118208171532435)) (node (lf 1098977826827436180) (lf 1022431474689376278) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 51132995575837) (lf 1153022670414479392) (lf 51132995575837) (lf 51132995575837)) (lf 3178789)) (node (node (lf 18144022421519) (lf 954849988864278558) (lf 18144022421519) (lf 18144022421519)) (node (lf 140200551866543) (lf 1022431477373730878) (lf 140200551866543) (lf 140200551866543)) (node (lf 15638257865) (lf 936849883871707192) (lf 15638257865) (lf 15638257865)) (lf 3187075))) (node (node (node (lf 1384583) (lf 98965106638900) (lf 1384583) (lf 1384583)) (node (lf 8486285992611741450374) (lf 1035930175722176566) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663115) (lf 7969669057857863204878) (lf 1663115) (lf 1663115)) (lf 8389566565)) (node (node (lf 5436088337) (lf 1135033558861054054) (lf 5436088337) (lf 5436088337)) (node (lf 105015240155303) (lf 1022408384273760268) (lf 105015240155303) (lf 105015240155303)) (node (lf 1761367) (lf 1153018271696814102) (lf 1761367) (lf 1761367)) (lf 1153061708850118846)) (node (node (lf 10268893333) (lf 1026922976333217820) (lf 10268893333) (lf 10268893333)) (node (lf 101716906541208) (lf 1022413883174158368) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332690051161) (lf 8117504229121800667168) (lf 53332690051161) (lf 53332690051161)) (lf 3277113)) (node (node (lf 86441664369572614550798358) (lf 9297969755648862617644) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 401441) (lf 1022435876628267088) (lf 401441) (lf 401441)) (node (lf 1859787) (lf 972891875030270032) (lf 1859787) (lf 1859787)) (lf 94566925828124)))) (node (node (node (node (lf 548875) (lf 138547391594524) (lf 548875) (lf 548875)) (node (lf 6509830175) (lf 954857685445673004) (lf 6509830175) (lf 6509830175)) (node (lf 1630279) (lf 7010429357724455305228) (lf 1630279) (lf 1630279)) (lf 7449731119)) (node (node (lf 13624254603) (lf 102263507484730) (lf 13624254603) (lf 13624254603)) (node (lf 12416524453) (lf 1035930175722487866) (lf 12416524453) (lf 12416524453)) (node (lf 1071971074416656582) (lf 1153025967741452302) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 7986667575)) (node (node (lf 14161191059) (lf 783720896249823260) (lf 14161191059) (lf 14161191059)) (node (lf 11879686313) (lf 1022425976594284558) (lf 11879686313) (lf 11879686313)) (node (lf 53332287348821) (lf 720660609083113498) (lf 53332287348821) (lf 53332287348821)) (lf 3260685)) (node (node (lf 12550627475) (lf 125351037239324) (lf 12550627475) (lf 12550627475)) (node (lf 434205) (lf 1022413883576811558) (lf 434205) (lf 434205)) (node (lf 57731139018789) (lf 1153029267886997542) (lf 57731139018789) (lf 57731139018789)) (lf 3424597))) (node (node (node (lf 7158066364012550996100) (lf 1134993976442454046) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8338730055520019054755) (lf 8486340039101441851438) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489704943750) (lf 693631314737446924) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 17248919785)) (node (node (lf 94567463469188) (lf 963883578881130574) (lf 94567463469188) (lf 94567463469188)) (node (lf 12550758563) (lf 8412679181188222074958) (lf 12550758563) (lf 12550758563)) (node (lf 14295916739) (lf 1153009475469443092) (lf 14295916739) (lf 14295916739)) (lf 16443580601)) (node (node (lf 954846693886673028) (lf 95662612267036) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3557072917) (lf 1022438071625023508) (lf 3557072917) (lf 3557072917)) (node (lf 14765670554) (lf 7010555469509138186272) (lf 14765670554) (lf 14765670554)) (lf 3277079)) (node (node (lf 2214830093) (lf 9297969747952281223198) (lf 2214830093) (lf 2214830093)) (node (lf 8523341879) (lf 1022435874480783408) (lf 8523341879) (lf 8523341879)) (node (lf 108203214782563297027211302) (lf 972874282844225584) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3424613))) (node (node (node (lf 1368199) (lf 810743599364210734) (lf 1368199) (lf 1368199)) (node (lf 8412526037914533249156) (lf 9371783757939645825076) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14027399365) (lf 1153025967607234572) (lf 14027399365) (lf 14027399365)) (lf 2023669)) (node (node (lf 7600842263877932630150) (lf 117656670437462) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8707655931444491223180) (lf 9371981935014948159574) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121510599237781) (lf 6789122477532624715798) (lf 121510599237781) (lf 121510599237781)) (lf 14020088513050675347548)) (node (node (lf 963857191877664902) (lf 1035926877187244060) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 31339772698647) (lf 1044959918186889238) (lf 31339772698647) (lf 31339772698647)) (node (lf 16913244372) (lf 7969849211738563002400) (lf 16913244372) (lf 16913244372)) (lf 3309861)) (node (node (lf 52229017165839) (lf 1134993975838244894) (lf 52229017165839) (lf 52229017165839)) (node (lf 139650796044462) (lf 1022425980218163268) (lf 139650796044462) (lf 139650796044462)) (node (lf 15638241481) (lf 7969930293024530235454) (lf 15638241481) (lf 15638241481)) (lf 3416479))) (node (node (node (lf 1384581) (lf 1026919680013271092) (lf 1384581) (lf 1384581)) (node (lf 1384489) (lf 116554675683382) (lf 1384489) (lf 1384489)) (node (lf 51132727140365) (lf 5903651735997144842254) (lf 51132727140365) (lf 51132727140365)) (lf 2072821)) (node (node (lf 11879456911) (lf 1144052852743716988) (lf 11879456911) (lf 11879456911)) (node (lf 105015105904783) (lf 1022424876948422668) (lf 105015105904783) (lf 105015105904783)) (node (lf 52232641372183) (lf 828744801116946454) (lf 52232641372183) (lf 52232641372183)) (lf 17249067261)) (node (node (lf 10805780629) (lf 117653516156956) (lf 10805780629) (lf 10805780629)) (node (lf 105015911276699) (lf 1022425977802244128) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690018337) (lf 972865486751203360) (lf 53332690018337) (lf 53332690018337)) (lf 3342661)) (node (node (lf 88521357582479) (lf 1135001672419295276) (lf 88521357582479) (lf 88521357582479)) (node (lf 13356277955) (lf 140752723771472) (lf 13356277955) (lf 13356277955)) (node (lf 8389501029) (lf 140751447769168) (lf 8389501029) (lf 8389501029)) (lf 98959536390151)))) (node (node (node (node (lf 1138821) (lf 774706006386376734) (lf 1138821) (lf 1138821)) (node (lf 88521290481808) (lf 9298122878036193493036) (lf 88521290481808) (lf 88521290481808)) (node (lf 98530627489893313900199942) (lf 5682272791614206427148) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1958063)) (node (node (lf 11476885643) (lf 1035930177802911802) (lf 11476885643) (lf 11476885643)) (node (lf 15637881001) (lf 9371972912422530613306) (lf 15637881001) (lf 15637881001)) (node (lf 1712209) (lf 5903633724897170210836) (lf 1712209) (lf 1712209)) (lf 17114783959)) (node (node (lf 12013756563) (lf 94563100622876) (lf 12013756563) (lf 12013756563)) (node (lf 3691421747) (lf 1044959917650018318) (lf 3691421747) (lf 3691421747)) (node (lf 12691792317210304249880) (lf 855768597904474138) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3244303)) (node (node (lf 18143888236557) (lf 1135032458745249820) (lf 18143888236557) (lf 18143888236557)) (node (lf 1024029) (lf 1022425978204897318) (lf 1024029) (lf 1024029)) (node (lf 130307766132933) (lf 828759094768107568) (lf 130307766132933) (lf 130307766132933)) (lf 3211609))) (node (node (node (lf 565253) (lf 783720902088310828) (lf 565253) (lf 565253)) (node (lf 88253503491431971867082756) (lf 8486430111093989425198) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973286983) (lf 7231844329804901122060) (lf 5973286983) (lf 5973286983)) (lf 15906513073)) (node (node (lf 43433863667727) (lf 1035941172919189582) (lf 43433863667727) (lf 43433863667727)) (node (lf 3288703013) (lf 1144027563506270286) (lf 3288703013) (lf 3288703013)) (node (lf 14430134419) (lf 855765299369590804) (lf 14430134419) (lf 14430134419)) (lf 17248755897)) (node (node (lf 1237015) (lf 1026916379263352860) (lf 1237015) (lf 1237015)) (node (lf 101716973625493) (lf 1022405086409916438) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810525) (lf 792721501656055840) (lf 1810525) (lf 1810525)) (lf 3195163)) (node (node (lf 51129237020685) (lf 8486340030305348829214) (lf 51129237020685) (lf 51129237020685)) (node (lf 34638576148527) (lf 140749300523056) (lf 34638576148527) (lf 34638576148527)) (node (lf 9076870068535266394310) (lf 140749300285488) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457383))) (node (node (node (lf 598033) (lf 95666437718062) (lf 598033) (lf 598033)) (node (lf 30239724199971) (lf 9298113875234985246772) (lf 30239724199971) (lf 30239724199971)) (node (lf 15638077641) (lf 1153042460281896972) (lf 15638077641) (lf 15638077641)) (lf 2023651)) (node (node (lf 1140973581) (lf 1135024762902249558) (lf 1140973581) (lf 1140973581)) (node (lf 1433647) (lf 9372081021903331885156) (lf 1433647) (lf 1433647)) (node (lf 121510330671253) (lf 7674566193072293806102) (lf 121510330671253) (lf 121510330671253)) (lf 2089087)) (node (node (lf 3825410071) (lf 6442893340) (lf 3825410071) (lf 3825410071)) (node (lf 93696104730988573316399126) (lf 1022424877887946778) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 69825498701903) (lf 1153025968949411872) (lf 69825498701903) (lf 69825498701903)) (lf 3260711)) (node (node (lf 52228882915351) (lf 9372080983420424912926) (lf 52228882915351) (lf 52228882915351)) (node (lf 516153) (lf 1044959921273897028) (lf 516153) (lf 516153)) (node (lf 109412288176133264657432618) (lf 8117540274411494113342) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3359103))) (node (node (node (lf 1646737) (lf 1135006071070359604) (lf 1646737) (lf 1646737)) (node (lf 7046766631) (lf 1144031961552699446) (lf 7046766631) (lf 7046766631)) (node (lf 1695823) (lf 7010483402019495477262) (lf 1695823) (lf 1695823)) (lf 16980549861)) (node (node (lf 14026940557) (lf 810734797835190300) (lf 14026940557) (lf 14026940557)) (node (lf 8781505959783715651750) (lf 1022438071088152588) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 135804250415303) (lf 855766398881218582) (lf 135804250415303) (lf 135804250415303)) (lf 3416479)) (node (node (lf 14563942553) (lf 139646433067036) (lf 14563942553) (lf 14563942553)) (node (lf 104466155454618) (lf 124805307940896) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332555735073) (lf 1044923081460269088) (lf 53332555735073) (lf 53332555735073)) (lf 3260743)) (node (node (lf 105014032031895) (lf 8412553061706957799468) (lf 105014032031895) (lf 105014032031895)) (node (lf 8338874188302428700867) (lf 140752723837016) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1941733) (lf 140752253075548) (lf 1941733) (lf 1941733)) (lf 102263641554972)))) (node (node (node (node (lf 1138823) (lf 86870478733342) (lf 1138823) (lf 1138823)) (node (lf 10805772432) (lf 9298185928430976794668) (lf 10805772432) (lf 10805772432)) (node (lf 127007083520195) (lf 7010438364923710062604) (lf 127007083520195) (lf 127007083520195)) (lf 17114718383)) (node (node (lf 42333143965709) (lf 1144016568994218042) (lf 42333143965709) (lf 42333143965709)) (node (lf 3959808043) (lf 1144030862041055308) (lf 3959808043) (lf 3959808043)) (node (lf 12396644407632502259728) (lf 7010456383720266088468) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 17249001657)) (node (node (lf 46732801187861) (lf 94564442800156) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170899) (lf 1022407285298987028) (lf 12148170899) (lf 12148170899)) (node (lf 14564368585) (lf 6493992592248802672672) (lf 14564368585) (lf 14564368585)) (lf 3195157)) (node (node (lf 1946378261) (lf 1144052852273938460) (lf 1946378261) (lf 1946378261)) (node (lf 8388976669) (lf 124805710594086) (lf 8388976669) (lf 8388976669)) (node (lf 130307497435301) (lf 8117423173124600873008) (lf 130307497435301) (lf 130307497435301)) (lf 3244383))) (node (node (node (lf 1613957) (lf 94566926090284) (lf 1613957) (lf 1613957)) (node (lf 99517145063587) (lf 9371909855430677545006) (lf 99517145063587) (lf 99517145063587)) (node (lf 7047028805) (lf 720652912501719052) (lf 7047028805) (lf 7047028805)) (lf 17248690353)) (node (node (lf 96216999387275) (lf 1144027564110495822) (lf 96216999387275) (lf 96216999387275)) (node (lf 97318390292645) (lf 9371972926716181774420) (lf 97318390292645) (lf 97318390292645)) (node (lf 51133264076869) (lf 1153042460818767892) (lf 51133264076869) (lf 51133264076869)) (lf 1153056760913395896)) (node (node (lf 84023517546404981246148614) (lf 98959670804508) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 828761849185206420) (lf 1022418280549646358) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 68725987057741) (lf 7674674284960909033504) (lf 68725987057741) (lf 68725987057741)) (lf 3178785)) (node (node (lf 18144022454295) (lf 1134993975838081054) (lf 18144022454295) (lf 18144022454295)) (node (lf 69823216672815) (lf 1022438074040942648) (lf 69823216672815) (lf 69823216672815)) (node (lf 1621353596925313064) (lf 855785090578890808) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 3285391))) (node (node (node (lf 79791760605869320014184452) (lf 1135002772535476270) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 88859811120682653817520134) (lf 1144013269855109172) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893198019) (lf 5682272792713718054926) (lf 13893198019) (lf 13893198019)) (lf 1859763)) (node (node (lf 2214731789) (lf 139646903238752) (lf 2214731789) (lf 2214731789)) (node (lf 34637770743823) (lf 1022399588180606988) (lf 34637770743823) (lf 34637770743823)) (node (lf 9003002018649834406036) (lf 1153009475603660822) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 14093884496544365527102)) (node (node (lf 5972893717) (lf 927843783054671900) (lf 5972893717) (lf 5972893717)) (node (lf 3825655849) (lf 1022438072027676698) (lf 3825655849) (lf 3825655849)) (node (lf 52232641437727) (lf 1153029267484344352) (lf 52232641437727) (lf 52232641437727)) (lf 3309873)) (node (node (lf 34636696838159) (lf 6862999537914772619308) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228325409) (lf 1022438074980466758) (lf 4228325409) (lf 4228325409)) (node (lf 1941675) (lf 140750239809598) (lf 1941675) (lf 1941675)) (lf 3473791))) (node (node (node (lf 7379454317793767374980) (lf 116557158711350) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3825606697) (lf 1144052852273938486) (lf 3825606697) (lf 3825606697)) (node (lf 52232104501263) (lf 720654012013346830) (lf 52232104501263) (lf 52232104501263)) (lf 16443547829)) (node (node (lf 7674638256168252850316) (lf 927828389891653660) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8781505959233624260750) (lf 1022398488803180558) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804116066455) (lf 990874387702579222) (lf 135804116066455) (lf 135804116066455)) (lf 3211529)) (node (node (lf 32437673631771) (lf 1135020364117164060) (lf 32437673631771) (lf 32437673631771)) (node (lf 483381) (lf 1022413883442593828) (lf 483381) (lf 483381)) (node (lf 12986944728738600452128) (lf 1153018272636338212) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3457357)) (node (node (lf 720663361889681550) (lf 927836086473424940) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 55531042086981) (lf 17181728862) (lf 55531042086981) (lf 55531042086981)) (lf 15906676909) (lf 116557158711324))))) (node (node (node (node (node (lf 286727) (lf 9060483100) (lf 286727) (lf 286727)) (node (lf 1318945) (lf 1135001672419475500) (lf 1318945) (lf 1318945)) (node (lf 8412670170696942895236) (lf 5682263784414951669772) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7449927727)) (node (node (lf 9597722763) (lf 138547391594550) (lf 9597722763) (lf 9597722763)) (node (lf 12416524455) (lf 954865382027067450) (lf 12416524455) (lf 12416524455)) (node (lf 131405666967751) (lf 7674701296663068655630) (lf 131405666967751) (lf 131405666967751)) (lf 8523800631)) (node (node (lf 10134659219) (lf 1035914782559158300) (lf 10134659219) (lf 10134659219)) (node (lf 11879702701) (lf 1022413881966198798) (lf 11879702701) (lf 11879702701)) (node (lf 1108004270018969750) (lf 7231844337501482516506) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3178765)) (node (node (lf 102815008776331) (lf 1144030862041055260) (lf 102815008776331) (lf 102815008776331)) (node (lf 8389091373) (lf 1022435873675477028) (lf 8389091373) (lf 8389091373)) (node (lf 1859779) (lf 7969849215037097885734) (lf 1859779) (lf 1859779)) (lf 3490127))) (node (node (node (lf 1335443) (lf 86870344859678) (lf 1335443) (lf 1335443)) (node (lf 12013838499) (lf 963865983540707374) (lf 12013838499) (lf 12013838499)) (node (lf 8486430125394151096454) (lf 6493947545257412608012) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 17248936145)) (node (node (lf 81000834017453136398098436) (lf 139647037456460) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11745452195) (lf 1144052852273938508) (lf 11745452195) (lf 11745452195)) (node (lf 5839167571) (lf 7231844334202947633172) (lf 5839167571) (lf 5839167571)) (lf 17248985305)) (node (node (lf 117110136283283) (lf 810743593928343580) (lf 117110136283283) (lf 117110136283283)) (node (lf 3825639461) (lf 1022425976996937748) (lf 3825639461) (lf 3825639461)) (node (lf 14832722075) (lf 747685505382268960) (lf 14832722075) (lf 14832722075)) (lf 3162391)) (node (node (lf 18143888187405) (lf 7600842271570151194654) (lf 18143888187405) (lf 18143888187405)) (node (lf 8523341883) (lf 1022424879364341808) (lf 8523341883) (lf 8523341883)) (node (lf 1892455) (lf 7969930285327948841008) (lf 1892455) (lf 1892455)) (lf 3473761))) (node (node (node (lf 581639) (lf 1135001673158066220) (lf 581639) (lf 581639)) (node (lf 125906229502117) (lf 954862082686631988) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027399367) (lf 828739303558807564) (lf 14027399367) (lf 14027399367)) (lf 1153052362061512880)) (node (node (lf 113811198828687) (lf 1135023663256404052) (lf 113811198828687) (lf 113811198828687)) (node (lf 130303739076749) (lf 1135024762163822678) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510330785941) (lf 1153006177068728342) (lf 121510330785941) (lf 121510330785941)) (lf 1040507)) (node (node (lf 711652314142883974) (lf 963869282075574300) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1098979476296204436) (lf 1022435872735952918) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 68725718556701) (lf 7231979448788838760480) (lf 68725718556701) (lf 68725718556701)) (lf 3195173)) (node (node (lf 34636831121431) (lf 9298113863140357341214) (lf 34636831121431) (lf 34636831121431)) (node (lf 140200551866527) (lf 1022435875420307518) (lf 140200551866527) (lf 140200551866527)) (node (lf 15638257833) (lf 972878680890736696) (lf 15638257833) (lf 15638257833)) (lf 3219847))) (node (node (node (lf 1646727) (lf 837768495663366196) (lf 1646727) (lf 1646727)) (node (lf 1035920284480454790) (lf 1144016568389681206) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 42336231399437) (lf 8117243010447808053262) (lf 42336231399437) (lf 42336231399437)) (lf 8389566549)) (node (node (lf 5436219409) (lf 1135033558995271782) (lf 5436219409) (lf 5436219409)) (node (lf 97318524477583) (lf 1022413881831981068) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232775721031) (lf 7010591492808599076886) (lf 52232775721031) (lf 52232775721031)) (lf 140754603131070)) (node (node (lf 10805780631) (lf 1035930175722176540) (lf 10805780631) (lf 10805780631)) (node (lf 4228341787) (lf 1022418281220735008) (lf 4228341787) (lf 4228341787)) (node (lf 53332690051153) (lf 936836689732173856) (lf 53332690051153) (lf 53332690051153)) (lf 3391803)) (node (node (lf 88521357615255) (lf 9371756731943835041836) (lf 88521357615255) (lf 88521357615255)) (node (lf 3825606689) (lf 1022438075651555408) (lf 3825606689) (lf 3825606689)) (node (lf 1859755) (lf 1153040265822011472) (lf 1859755) (lf 1859755)) (lf 95666437472284)))) (node (node (node (node (lf 286739) (lf 138547525812252) (lf 286739) (lf 286739)) (node (lf 6509830173) (lf 8412670155297269645356) (lf 6509830173) (lf 6509830173)) (node (lf 47834058006599) (lf 8117234002149041668108) (lf 47834058006599) (lf 47834058006599)) (lf 1958119)) (node (node (lf 10403045515) (lf 954865384510095418) (lf 10403045515) (lf 10403045515)) (node (lf 15637749925) (lf 1135009369001033786) (lf 15637749925) (lf 15637749925)) (node (lf 8781587041621250719886) (lf 972855591146553358) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 2089207)) (node (node (lf 10403111059) (lf 810742494416699420) (lf 10403111059) (lf 10403111059)) (node (lf 11879686289) (lf 1022431474152505358) (lf 11879686289) (lf 11879686289)) (node (lf 103971162662587912732344344) (lf 1153009475872096282) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3326221)) (node (node (lf 12550627467) (lf 126450683084828) (lf 12550627467) (lf 12550627467)) (node (lf 1024053) (lf 1022418281623388198) (lf 1024053) (lf 1024053)) (node (lf 107598678076773038304280644) (lf 140748629196838) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3473749))) (node (node (node (lf 106501) (lf 1134993976576671774) (lf 106501) (lf 106501)) (node (lf 1351717) (lf 9297996778346138517550) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 1153006176397639692) (lf 1646665) (lf 1646665)) (lf 15906709713)) (node (node (lf 94567664820356) (lf 963883579015348302) (lf 94567664820356) (lf 94567664820356)) (node (lf 12550758539) (lf 8486466157483194499150) (lf 12550758539) (lf 12550758539)) (node (lf 14295916691) (lf 1153018271562596372) (lf 14295916691) (lf 14295916691)) (lf 16443449529)) (node (node (lf 7822230218758660702340) (lf 927837185984806940) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101716973740197) (lf 1044959918052671508) (lf 101716973740197) (lf 101716973740197)) (node (lf 14765605018) (lf 7674638256163890004000) (lf 14765605018) (lf 14765605018)) (lf 3293463)) (node (node (lf 51129505521677) (lf 837756396002263070) (lf 51129505521677) (lf 51129505521677)) (node (lf 4228243487) (lf 1044959919931719728) (lf 4228243487) (lf 4228243487)) (node (lf 131407277777095) (lf 1153040263674527792) (lf 131407277777095) (lf 131407277777095)) (lf 3457381))) (node (node (node (lf 1630343) (lf 95666437537838) (lf 1630343) (lf 1630343)) (node (lf 8412526040113556504708) (lf 1135006070465986612) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14564270277) (lf 1153029266142167052) (lf 14564270277) (lf 14564270277)) (lf 2007267)) (node (node (lf 7600842271574581174406) (lf 117656804655190) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1062946280693907596) (lf 9372081014206750490710) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 134704738771141) (lf 7010483406417541988374) (lf 134704738771141) (lf 134704738771141)) (lf 1153060609204256988)) (node (node (lf 963857191810515078) (lf 1135006070465789980) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 34638307581975) (lf 1022405086678351898) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690001999) (lf 8117423164328507850784) (lf 53332690001999) (lf 53332690001999)) (lf 3162407)) (node (node (lf 52231030448159) (lf 1144001175227203614) (lf 52231030448159) (lf 52231030448159)) (node (lf 139650796044446) (lf 1022431477776384068) (lf 139650796044446) (lf 139650796044446)) (node (lf 1908937) (lf 8117504245614475083838) (lf 1908937) (lf 1908937)) (lf 3441021))) (node (node (node (lf 1646725) (lf 1026919680147488820) (lf 1646725) (lf 1646725)) (node (lf 2751782949) (lf 1144030862041055286) (lf 2751782949) (lf 2751782949)) (node (lf 51132458639373) (lf 7010456380421731205134) (lf 51132458639373) (lf 51132458639373)) (lf 2007269)) (node (node (lf 14026940559) (lf 1144052852877934716) (lf 14026940559) (lf 14026940559)) (node (lf 105015105872015) (lf 1022425976460066828) (lf 105015105872015) (lf 105015105872015)) (node (lf 103367511432038939215151174) (lf 1153022669743390742) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2105599)) (node (node (lf 12416393365) (lf 6443073564) (lf 12416393365) (lf 12416393365)) (node (lf 105015911211163) (lf 1022431475360464928) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332689952801) (lf 1153040262600785952) (lf 53332689952801) (lf 53332689952801)) (lf 3162439)) (node (node (lf 105014166282391) (lf 1144008871808253996) (lf 105014166282391) (lf 105014166282391)) (node (lf 14161584323) (lf 1022438076188426328) (lf 14161584323) (lf 14161584323)) (node (lf 7315693645) (lf 990910671586295896) (lf 7315693645) (lf 7315693645)) (lf 98965106622492)))) (node (node (node (node (lf 1204357) (lf 783713205641134110) (lf 1204357) (lf 1204357)) (node (lf 10805821592) (lf 1026915279752134700) (lf 10805821592) (lf 10805821592)) (node (lf 98531217785703672605851654) (lf 5903633720499123699724) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16040911055)) (node (node (lf 13624369291) (lf 1035930177937129530) (lf 13624369291) (lf 13624369291)) (node (lf 1400875) (lf 9298194943326812946490) (lf 1400875) (lf 1400875)) (node (lf 44535523156041) (lf 8117243013746342936596) (lf 44535523156041) (lf 44535523156041)) (lf 16577781975)) (node (node (lf 14161240211) (lf 927836086473162780) (lf 14161240211) (lf 14161240211)) (node (lf 3959873587) (lf 140752723230734) (lf 3959873587) (lf 3959873587)) (node (lf 14564384981) (lf 1153042461221421082) (lf 14564384981) (lf 14564384981)) (lf 3260687)) (node (node (lf 2214830107) (lf 1144039658134208540) (lf 2214830107) (lf 2214830107)) (node (lf 3557138461) (lf 1022431475763118118) (lf 3557138461) (lf 3557138461)) (node (lf 134705812644037) (lf 1153022671488221232) (lf 134705812644037) (lf 134705812644037)) (lf 3227993))) (node (node (node (lf 1155205) (lf 810742499852582956) (lf 1155205) (lf 1155205)) (node (lf 88255274378863047984037892) (lf 9298086850338686091310) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047028807) (lf 7674566187574735667212) (lf 7047028807) (lf 7047028807)) (lf 17248886993)) (node (node (lf 81604190059559036492267526) (lf 1035941173053407310) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 26941055082509) (lf 963886874932985940) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728707) (lf 1153025968144105492) (lf 1728707) (lf 1728707)) (lf 15638143161)) (node (node (lf 47832447049751) (lf 1035923578652311580) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702591025317) (lf 1022407285433204758) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332555767885) (lf 8560081971703559094304) (lf 53332555767885) (lf 53332555767885)) (lf 3244315)) (node (node (lf 6241361941) (lf 9297996769550045495326) (lf 6241361941) (lf 6241361941)) (node (lf 69823216705591) (lf 1022421581366280248) (lf 69823216705591) (lf 69823216705591)) (node (lf 9076870068535266394278) (lf 1153049059767681072) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3228009))) (node (node (node (lf 335897) (lf 954858787440328750) (lf 335897) (lf 335897)) (node (lf 56628540203047) (lf 9371900851529957670964) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638143177) (lf 5534689832924518449166) (lf 15638143177) (lf 15638143177)) (lf 2023635)) (node (node (lf 2214731791) (lf 138547391594592) (lf 2214731791) (lf 2214731791)) (node (lf 34637904994343) (lf 9372081023002843512934) (lf 34637904994343) (lf 34637904994343)) (node (lf 134705007206549) (lf 7969714098252183502870) (lf 134705007206549) (lf 134705007206549)) (lf 14093884496544902529118)) (node (node (lf 5972893719) (lf 138546787041308) (lf 5972893719) (lf 5972893719)) (node (lf 1515577) (lf 1022425977399590938) (lf 1515577) (lf 1515577)) (node (lf 53332689936415) (lf 7674728328156437577760) (lf 53332689936415) (lf 53332689936415)) (lf 3309863)) (node (node (lf 34636696870927) (lf 783720898263105580) (lf 34636696870927) (lf 34636696870927)) (node (lf 516145) (lf 140752723673156) (lf 516145) (lf 516145)) (node (lf 1958125) (lf 972881979425620030) (lf 1958125) (lf 1958125)) (lf 3383707))) (node (node (node (lf 1384601) (lf 1144013270325116980) (lf 1384601) (lf 1384601)) (node (lf 3288670245) (lf 138546787385398) (lf 3288670245) (lf 3288670245)) (node (lf 52232238784583) (lf 7674566188674247294990) (lf 52232238784583) (lf 52232238784583)) (lf 16980549845)) (node (node (lf 11879587985) (lf 86865042718748) (lf 11879587985) (lf 11879587985)) (node (lf 8781442908838841073806) (lf 124803965763596) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 119311441649815) (lf 1153025968278323222) (lf 119311441649815) (lf 119311441649815)) (lf 3514795)) (node (node (lf 14564139161) (lf 963883575726948380) (lf 14564139161) (lf 14564139161)) (node (lf 104466155389082) (lf 1044959918857977888) (lf 104466155389082) (lf 104466155389082)) (node (lf 53332287299617) (lf 140748226543648) (lf 53332287299617) (lf 53332287299617)) (lf 3342663)) (node (node (lf 105014032031887) (lf 8486340038001930223660) (lf 105014032031887) (lf 105014032031887)) (node (lf 1613893) (lf 124809334472796) (lf 1613893) (lf 1613893)) (lf 2072813) (lf 8926101532)))) (node (node (node (node (lf 1204359) (lf 86870478913566) (lf 1204359) (lf 1204359)) (node (lf 1335331) (lf 9371972904725949218860) (lf 1335331) (lf 1335331)) (node (lf 118211393151171) (lf 7969669056758351577100) (lf 118211393151171) (lf 118211393151171)) (lf 16040714415)) (node (node (lf 42334217805837) (lf 113258757996620) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745468587) (lf 117654187327564) (lf 11745468587) (lf 11745468587)) (node (lf 12396644407632368042000) (lf 8117261028144852451348) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 16577798361)) (node (node (lf 83417800140907063963435012) (lf 1026915279751708700) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12550824099) (lf 1022408384810631188) (lf 12550824099) (lf 12550824099)) (node (lf 14564368537) (lf 7010501426313609642016) (lf 14564368537) (lf 14564368537)) (lf 3227925)) (node (node (lf 51129237069845) (lf 8412490003615593103390) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564735) (lf 1044959919260631078) (lf 1564735) (lf 1564735)) (node (lf 9003074085041039229124) (lf 855780692532379696) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3277151))) (node (node (node (lf 1105927) (lf 954857687928700972) (lf 1105927) (lf 1105927)) (node (lf 99517413499043) (lf 1135002771931267118) (lf 99517413499043) (lf 99517413499043)) (node (lf 5973352521) (lf 1153009474932572172) (lf 5973352521) (lf 5973352521)) (lf 1153052362330144976)) (node (node (lf 96217938927759) (lf 963886877416013908) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318390292621) (lf 9371981933915436531796) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933972254741) (lf 140747421237268) (lf 48933972254741) (lf 48933972254741)) (lf 1108019664322756792)) (node (node (lf 84023517546408279848181766) (lf 837768490630152220) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1098979476296319140) (lf 1022421579084578838) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332555702301) (lf 7969822190140798730272) (lf 53332555702301) (lf 53332555702301)) (lf 3211553)) (node (node (lf 18144022454287) (lf 7896134291938117009438) (lf 18144022454287) (lf 18144022454287)) (node (lf 69823216672799) (lf 1044959920468590648) (lf 69823216672799) (lf 69823216672799)) (node (lf 15638257893) (lf 1153025970560024632) (lf 15638257893) (lf 15638257893)) (lf 3482023))) (node (node (node (lf 1106053) (lf 1144009971790233646) (lf 1106053) (lf 1106053)) (node (lf 127005338443943) (lf 9371972909123995729972) (lf 127005338443943) (lf 127005338443943)) (node (lf 1695947) (lf 5903633721598635327502) (lf 1695947) (lf 1695947)) (lf 1728691)) (node (node (lf 3288473613) (lf 139647037456480) (lf 3288473613) (lf 3288473613)) (node (lf 34637770711055) (lf 1022401787203895308) (lf 34637770711055) (lf 34637770711055)) (node (lf 9002984002601856041108) (lf 738672808569372694) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 115457101795695841518534718)) (node (node (lf 3825475609) (lf 954865381221548060) (lf 3825475609) (lf 3825475609)) (node (lf 11511025036863824265240) (lf 1044959918455324698) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 69825364418591) (lf 7674737335355692335136) (lf 69825364418591) (lf 69825364418591)) (lf 3424567)) (node (node (lf 52228882882575) (lf 810742496027377708) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228259873) (lf 124807858077766) (lf 4228259873) (lf 4228259873)) (node (lf 1958115) (lf 1153035866970128452) (lf 1958115) (lf 1958115)) (lf 3506559))) (node (node (node (lf 1138699) (lf 117656670355510) (lf 1138699) (lf 1138699)) (node (lf 7046832169) (lf 1035930175722324026) (lf 7046832169) (lf 7046832169)) (node (lf 100949364644900102929465414) (lf 1153009475066789902) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16443416757)) (node (node (lf 1204243) (lf 954849988058529820) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 1022399588314824718) (lf 1450033) (lf 1450033)) (node (lf 1108004270019068102) (lf 1044917583902130198) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3227913)) (node (node (lf 85231410240267290920763402) (lf 1144027563506122780) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 483373) (lf 1022418281489170468) (lf 483373) (lf 483373)) (node (lf 827491) (lf 1153022670682914852) (lf 827491) (lf 827491)) (lf 3490125)) (node (node (lf 855771900802187414) (lf 963864884029259820) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 97926090784102505085681668) (lf 140753059471464) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16980484269) (lf 117656670355484))))) (node (node (node (node (node (lf 155659) (lf 125353251864604) (lf 155659) (lf 155659)) (node (lf 2214846493) (lf 1144008871808434220) (lf 2214846493) (lf 2214846493)) (node (lf 1026937276495052932) (lf 5903624713299868942348) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 8523735119)) (node (node (lf 10403029131) (lf 139646903238710) (lf 10403029131) (lf 10403029131)) (node (lf 15637749927) (lf 8486457139288823463994) (lf 15637749927) (lf 15637749927)) (node (lf 114912858267791) (lf 7969849201842958352398) (lf 114912858267791) (lf 114912858267791)) (lf 7986798679)) (node (node (lf 10403094675) (lf 1134993975837704220) (lf 10403094675) (lf 10403094675)) (node (lf 11879702697) (lf 1022421578547707918) (lf 11879702697) (lf 11879702697)) (node (lf 1108003719927611542) (lf 7969714100451206758426) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3195149)) (node (node (lf 10671579275) (lf 117654187327516) (lf 10671579275) (lf 10671579275)) (node (lf 8389091357) (lf 1044959919126413348) (lf 8389091357) (lf 8389091357)) (node (lf 1859747) (lf 855775194974240806) (lf 1859747) (lf 1859747)) (lf 3211601))) (node (node (node (lf 1597587) (lf 1026907585519583262) (lf 1597587) (lf 1597587)) (node (lf 12013854883) (lf 95663954509870) (lf 12013854883) (lf 12013854883)) (node (lf 8486466154191170060422) (lf 7010456379322219577356) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 17248936113)) (node (node (lf 774698310208405636) (lf 954876379626373198) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12550791339) (lf 7896161339924160348238) (lf 12550791339) (lf 12550791339)) (node (lf 14430150867) (lf 8117288049742616723476) (lf 14430150867) (lf 14430150867)) (lf 17248985273)) (node (node (lf 117110136316053) (lf 95661135872028) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825639445) (lf 1022431474555158548) (lf 3825639445) (lf 3825639445)) (node (lf 14161633435) (lf 8560036935707285307424) (lf 14161633435) (lf 14161633435)) (lf 3211543)) (node (node (lf 2214830101) (lf 9371729702649489375262) (lf 2214830101) (lf 2214830101)) (node (lf 4228309039) (lf 1022425978875985968) (lf 4228309039) (lf 4228309039)) (node (lf 57731273252903) (lf 936845485825196080) (lf 57731273252903) (lf 57731273252903)) (lf 3490145))) (node (node (node (lf 1171591) (lf 1144008872278605868) (lf 1171591) (lf 1171591)) (node (lf 6641602578041397330052) (lf 8486340042399976734772) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14564270279) (lf 8117423153333391573004) (lf 14564270279) (lf 14564270279)) (lf 1153051262549885104)) (node (node (lf 6420178585566483398790) (lf 1144030862511161428) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 792728653582860428) (lf 1144031961552781398) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121510599237829) (lf 6051252714582900473878) (lf 121510599237829) (lf 121510599237829)) (lf 1007675)) (node (node (lf 7895918115861830975622) (lf 98962489376796) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 34638441930791) (lf 1022438071759241238) (lf 34638441930791) (lf 34638441930791)) (node (lf 68725718491165) (lf 7305766425083811184672) (lf 68725718491165) (lf 68725718491165)) (lf 3227941)) (node (node (lf 52229017165847) (lf 963857188119035934) (lf 52229017165847) (lf 52229017165847)) (node (lf 140200551768223) (lf 1044959920871243838) (lf 140200551768223) (lf 140200551768223)) (node (lf 1908965) (lf 140749837156408) (lf 1908965) (lf 1908965)) (lf 3375485))) (node (node (node (lf 1187973) (lf 98964972601396) (lf 1187973) (lf 1187973)) (node (lf 1035923583082487942) (lf 139646433067062) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 51132727140421) (lf 675618015739559950) (lf 51132727140421) (lf 51132727140421)) (lf 8389566517)) (node (node (lf 9731956877) (lf 1144040758115811430) (lf 9731956877) (lf 9731956877)) (node (lf 105015240155279) (lf 1022418279878557708) (lf 105015240155279) (lf 105015240155279)) (node (lf 52232775720983) (lf 7969822184643240591382) (lf 52232775720983) (lf 52232775720983)) (lf 140754603065534)) (node (node (lf 12416393367) (lf 1135009369000722460) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124557991190806554) (lf 1022421579755667488) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332690051105) (lf 1153035864554209312) (lf 53332690051105) (lf 53332690051105)) (lf 3350935)) (node (node (lf 88521357615247) (lf 94563100704812) (lf 88521357615247) (lf 88521357615247)) (node (lf 1597507) (lf 124808529166416) (lf 1597507) (lf 1597507)) (node (lf 1663147) (lf 990906273539784784) (lf 1663147) (lf 1663147)) (lf 95666571690012)))) (node (node (node (node (lf 548899) (lf 139646903238684) (lf 548899) (lf 548899)) (node (lf 87046200935750735069642768) (lf 9371900847131911159852) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 56630687899719) (lf 666609716973174796) (lf 56630687899719) (lf 56630687899719)) (lf 2089199)) (node (node (lf 11476787339) (lf 102263507648570) (lf 11476787339) (lf 11476787339)) (node (lf 12416589993) (lf 1144016568389992506) (lf 12416589993) (lf 12416589993)) (node (lf 1071971074416656526) (lf 990869989656068110) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 2023655)) (node (node (lf 12013723795) (lf 94561624227868) (lf 12013723795) (lf 12013723795)) (node (lf 797232803100295312) (lf 1022435872199081998) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12691760790363645214744) (lf 1153018271965249562) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3162383)) (node (node (lf 837756402512576650) (lf 138546787385372) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 368669) (lf 1022421580158320678) (lf 368669) (lf 368669)) (node (lf 107598678076773038304280612) (lf 7010591507102250238000) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3424599))) (node (node (node (lf 172037) (lf 1144001175697211422) (lf 172037) (lf 172037)) (node (lf 55528357437477) (lf 9371783754641110941742) (lf 55528357437477) (lf 55528357437477)) (node (lf 4899528773) (lf 6493974566855176880140) (lf 4899528773) (lf 4899528773)) (lf 17248919761)) (node (node (lf 1171471) (lf 113258623926350) (lf 1171471) (lf 1171471)) (node (lf 6862972516324592599178) (lf 9298122896727891165262) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1761491) (lf 828743701605318676) (lf 1761491) (lf 1761491)) (lf 17248887001)) (node (node (lf 954862087049461892) (lf 963865983540641820) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101716973740181) (lf 140752723279892) (lf 101716973740181) (lf 101716973740181)) (node (lf 120960373571738) (lf 7969786161343779700768) (lf 120960373571738) (lf 120960373571738)) (lf 3326231)) (node (node (lf 6241394717) (lf 1144001175226859550) (lf 6241394717) (lf 6241394717)) (node (lf 8523341871) (lf 140749300326448) (lf 8523341871) (lf 8523341871)) (node (lf 135805324288199) (lf 990888681353740336) (lf 135805324288199) (lf 135805324288199)) (lf 3506533))) (node (node (node (lf 204817) (lf 95666571755566) (lf 204817) (lf 204817)) (node (lf 1368103) (lf 9298086853637220974644) (lf 1368103) (lf 1368103)) (node (lf 15638012101) (lf 1153035863212032012) (lf 15638012101) (lf 15638012101)) (lf 2007251)) (node (node (lf 7600842271574514024582) (lf 1035945570965700694) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1062944631225090188) (lf 1144040757645852768) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311307415701) (lf 7231844335302459260950) (lf 119311307415701) (lf 119311307415701)) (lf 140754468897004)) (node (node (lf 1677910037) (lf 1144013269854748700) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730989123407855654) (lf 1022408385213284378) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 69825498701911) (lf 855771896439357472) (lf 69825498701911) (lf 69825498701911)) (lf 3211559)) (node (node (lf 17044242358287) (lf 8486529181489698734110) (lf 17044242358287) (lf 17044242358287)) (node (lf 1144019321196232862) (lf 1022435875822960708) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1908905) (lf 936853182406590526) (lf 1908905) (lf 1908905)) (lf 3473789))) (node (node (node (lf 1253521) (lf 1035926879268028468) (lf 1253521) (lf 1253521)) (node (lf 3288670247) (lf 117654187327542) (lf 3288670247) (lf 3288670247)) (node (lf 100344827939109294114947140) (lf 693632414249074702) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 2007253)) (node (node (lf 10805715085) (lf 774706000279355420) (lf 10805715085) (lf 10805715085)) (node (lf 131404458745999) (lf 1022431474018287628) (lf 131404458745999) (lf 131404458745999)) (node (lf 119311441748167) (lf 7674701301061115166742) (lf 119311441748167) (lf 119311441748167)) (lf 2105597)) (node (node (lf 14563877013) (lf 126450682920988) (lf 14563877013) (lf 14563877013)) (node (lf 102816351084699) (lf 1022435873407041568) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555800657) (lf 990879885260718112) (lf 53332555800657) (lf 53332555800657)) (lf 3211591)) (node (node (lf 105014166282383) (lf 837764093791649836) (lf 105014166282383) (lf 105014166282383)) (node (lf 14161600707) (lf 124809066037336) (lf 14161600707) (lf 14161600707)) (node (lf 8389501005) (lf 1153042465382170712) (lf 8389501005) (lf 8389501005)) (lf 8925921308)))) (node (node (node (node (lf 1335429) (lf 810734803405406238) (lf 1335429) (lf 1335429)) (node (lf 10805821584) (lf 1135001672419639340) (lf 10805821584) (lf 10805821584)) (node (lf 98531217821732469624815622) (lf 6493929530858903093260) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16040911023)) (node (node (lf 7453250302387237781643) (lf 1135009369605242938) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3154485291) (lf 9371981919621785370682) (lf 3154485291) (lf 3154485291)) (node (lf 53331750412365) (lf 675621314274443284) (lf 53331750412365) (lf 53331750412365)) (lf 17249001705)) (node (node (lf 7748434236364146507923) (lf 954857684640038940) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550840499) (lf 1022401787740766228) (lf 12550840499) (lf 12550840499)) (node (lf 14564384969) (lf 140747823890458) (lf 14564384969) (lf 14564384969)) (lf 3326223)) (node (node (lf 51129505521691) (lf 1135033558256893980) (lf 51129505521691) (lf 51129505521691)) (node (lf 8389042221) (lf 1022435873809694758) (lf 8389042221) (lf 8389042221)) (node (lf 134705812644005) (lf 7674701315354766327856) (lf 134705812644005) (lf 134705812644005)) (lf 3277145))) (node (node (node (lf 1220741) (lf 837764097616855084) (lf 1220741) (lf 1220741)) (node (lf 88255274414891845003001860) (lf 9371873826633658515502) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5436416069) (lf 7969714092754625363980) (lf 5436416069) (lf 5436416069)) (lf 17248886961)) (node (node (lf 81605370651179753903570950) (lf 1135020364721520718) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 3288702989) (lf 1135023662652194900) (lf 3288702989) (lf 3288702989)) (node (lf 1728659) (lf 1153029266679037972) (lf 1728659) (lf 1728659)) (lf 1153056760913527000)) (node (node (lf 84022336846697872777953286) (lf 1135002771930857500) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 134702591025301) (lf 1022408384944848918) (lf 134702591025301) (lf 134702591025301)) (node (lf 68725987057749) (lf 1153018272367902752) (lf 68725987057749) (lf 68725987057749)) (lf 3277083)) (node (node (lf 6241361933) (lf 9371783745845017919518) (lf 6241361933) (lf 6241361933)) (node (lf 69823216705583) (lf 1022424879901212728) (lf 69823216705583) (lf 69823216705583)) (node (lf 1908841) (lf 7674701319752812838968) (lf 1908841) (lf 1908841)) (lf 3359083))) (node (node (node (lf 598041) (lf 963865986829303854) (lf 598041) (lf 598041)) (node (lf 88858040197222780681601030) (lf 9298122882434240004148) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8560262142083443769540) (lf 5903624714399380570126) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 2023603)) (node (node (lf 3288473615) (lf 138547525812320) (lf 3288473615) (lf 3288473615)) (node (lf 26941189316623) (lf 1022395190134030348) (lf 26941189316623) (lf 26941189316623)) (node (lf 9003002018649834406084) (lf 8117288050842128351254) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 14093884496544902529086)) (node (node (lf 2214797333) (lf 139646432886812) (lf 2214797333) (lf 2214797333)) (node (lf 3825655861) (lf 1022431474957811738) (lf 3825655861) (lf 3825655861)) (node (lf 69825498701855) (lf 8117450185926272122912) (lf 69825498701855) (lf 69825498701855)) (lf 3440943)) (node (node (lf 52228882915343) (lf 8412499018511429255212) (lf 52228882915343) (lf 52228882915343)) (node (lf 516129) (lf 1022431477910601798) (lf 516129) (lf 516129)) (node (lf 1941731) (lf 1153040264614051902) (lf 1941731) (lf 1941731)) (lf 3408255))) (node (node (node (lf 1646745) (lf 102263507337270) (lf 1646745) (lf 1646745)) (node (lf 3825541157) (lf 139646433230902) (lf 3825541157) (lf 3825541157)) (node (lf 44535523106831) (lf 7969714093854136991758) (lf 44535523106831) (lf 44535523106831)) (lf 16980549813)) (node (node (lf 14027071633) (lf 837756396002066460) (lf 14027071633) (lf 14027071633)) (node (lf 8781505959783715651726) (lf 1044959917515800588) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 135804250415255) (lf 882787996645490710) (lf 135804250415255) (lf 135804250415255)) (lf 3383707)) (node (node (lf 7969822190145161576596) (lf 113256140750876) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 102816283967642) (lf 140752723378208) (lf 102816283967642) (lf 102816283967642)) (node (lf 12986944728738600517712) (lf 8560036937906308562980) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375437)) (node (node (lf 105014031999119) (lf 9297996777246626889772) (lf 105014031999119) (lf 105014031999119)) (node (lf 55531042021443) (lf 1044959922884509788) (lf 55531042021443) (lf 55531042021443)) (lf 1941677) (lf 113258623778844)))) (node (node (node (node (lf 1204363) (lf 927828393717252126) (lf 1204363) (lf 1204363)) (node (lf 2617548835) (lf 9371981911925203976236) (lf 2617548835) (lf 2617548835)) (node (lf 127007486173379) (lf 8117243009348296425484) (lf 127007486173379) (lf 127007486173379)) (lf 17248936169)) (node (node (lf 80999653353768227677749252) (lf 9060483148) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11611234467) (lf 1135024762163740748) (lf 11611234467) (lf 11611234467)) (node (lf 14027448521) (lf 1153006176934510612) (lf 14027448521) (lf 14027448521)) (lf 16577798329)) (node (node (lf 83418980732527781374738436) (lf 1035922479140667420) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12550824083) (lf 1022413882368851988) (lf 12550824083) (lf 12550824083)) (node (lf 977398781112287384) (lf 8560027928508030550048) (lf 977398781112287384) (lf 977398781112287384)) (lf 3277077)) (node (node (lf 1946378253) (lf 9297933719155262193694) (lf 1946378253) (lf 1946378253)) (node (lf 4228341815) (lf 140752723427366) (lf 4228341815) (lf 4228341815)) (node (lf 9003074085041039229092) (lf 1153025970023153712) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3318163))) (node (node (node (lf 122887) (lf 94566926254124) (lf 122887) (lf 122887)) (node (lf 125905692565667) (lf 1144009971320225838) (lf 125905692565667) (lf 125905692565667)) (node (lf 7047094345) (lf 1153011673955860492) (lf 7047094345) (lf 7047094345)) (lf 1153052362330144944)) (node (node (lf 113810124972175) (lf 116557158809684) (lf 113810124972175) (lf 113810124972175)) (node (lf 95119232770189) (lf 9372081013107238862932) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974726248130400632900) (lf 5903651740395191353366) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1153056760108089528)) (node (node (lf 118207768879251) (lf 98961147199516) (lf 118207768879251) (lf 118207768879251)) (node (lf 1098979476296319124) (lf 1022424877619511318) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 68725987057693) (lf 828750298675085344) (lf 68725987057693) (lf 68725987057693)) (lf 3244321)) (node (node (lf 34636831121435) (lf 927828391100006430) (lf 34636831121435) (lf 34636831121435)) (node (lf 69823216607263) (lf 140752723574840) (lf 69823216607263) (lf 69823216607263)) (node (lf 15638257893) (lf 1153029269094957112) (lf 15638257893) (lf 15638257893)) (lf 3252619))) (node (node (node (lf 1187975) (lf 1144009971924451374) (lf 1187975) (lf 1187975)) (node (lf 127005338427555) (lf 9372080995515052818484) (lf 127005338427555) (lf 127005338427555)) (node (lf 13893197963) (lf 6789077437138304417806) (lf 13893197963) (lf 13893197963)) (lf 1108019663920054450)) (node (node (lf 5435957261) (lf 1035953267547095140) (lf 5435957261) (lf 5435957261)) (node (lf 91277957943850287122169894) (lf 1022405085738827788) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 9003002017000365523092) (lf 1153012774138593302) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 141304358953151)) (node (node (lf 5972959257) (lf 963872580610506780) (lf 5972959257) (lf 5972959257)) (node (lf 12416622761) (lf 1022407286104293408) (lf 12416622761) (lf 12416622761)) (node (lf 69825364353055) (lf 891800693458386976) (lf 69825364353055) (lf 69825364353055)) (lf 3473719)) (node (node (lf 52231030431767) (lf 810742497369554988) (lf 52231030431767) (lf 52231030431767)) (node (lf 466993) (lf 1044959921408114758) (lf 466993) (lf 466993)) (node (lf 1958091) (lf 1153042464039993412) (lf 1958091) (lf 1958091)) (lf 86870344319004))) (node (node (node (lf 1006739467) (lf 8926265398) (lf 1006739467) (lf 1006739467)) (node (lf 7046897705) (lf 1135009369000869946) (lf 7046897705) (lf 7046897705)) (node (lf 100949364644900102929465358) (lf 1153012773601722382) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2023543)) (node (node (lf 1543675923) (lf 963857187447488540) (lf 1543675923) (lf 1543675923)) (node (lf 3288719405) (lf 1022401787338113038) (lf 3288719405) (lf 3288719405)) (node (lf 972895731106496662) (lf 140747555454998) (lf 972895731106496662) (lf 972895731106496662)) (lf 3260681)) (node (node (lf 10404098780955983101962) (lf 963886874261880860) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 483357) (lf 1022424878559035428) (lf 483357) (lf 483357)) (node (lf 843875) (lf 1153018272770555942) (lf 843875) (lf 843875)) (lf 3359055)) (node (node (lf 855771900802187406) (lf 94564443062316) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 125908377182403) (lf 5903597691702104670220) (lf 125908377182403) (lf 125908377182403)) (lf 1957999) (lf 117656804573212))))) (node (node (node (node (node (lf 286731) (lf 126452897726492) (lf 286731) (lf 286731)) (node (lf 53328528793629) (lf 9298086849239174463532) (lf 53328528793629) (lf 53328528793629)) (node (lf 1026937276696404100) (lf 6493920523659648335884) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 8523735087)) (node (node (lf 11476770955) (lf 139647037456438) (lf 11476770955) (lf 11476770955)) (node (lf 11879653541) (lf 8486466146488078221370) (lf 11879653541) (lf 11879653541)) (node (lf 131405666967695) (lf 855762000834707470) (lf 131405666967695) (lf 131405666967695)) (lf 7986798647)) (node (node (lf 12013707411) (lf 1144001175226662940) (lf 12013707411) (lf 12013707411)) (node (lf 11879702673) (lf 1022424877082640398) (lf 11879702673) (lf 11879702673)) (node (lf 1777753) (lf 8117288053041151606810) (lf 1777753) (lf 1777753)) (lf 3244301)) (node (node (lf 12550660251) (lf 1135024762163740700) (lf 12550660251) (lf 12550660251)) (node (lf 434221) (lf 140752723410980) (lf 434221) (lf 434221)) (node (lf 1876069) (lf 1153025969352065062) (lf 1876069) (lf 1876069)) (lf 3244369))) (node (node (node (lf 1597603) (lf 1035914784640122910) (lf 1597603) (lf 1597603)) (node (lf 12013887651) (lf 1144009971319881774) (lf 12013887651) (lf 12013887651)) (node (lf 8486466157489772093574) (lf 8117261023746805940236) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 16040730801)) (node (node (lf 79174300680324) (lf 954876379760590926) (lf 79174300680324) (lf 79174300680324)) (node (lf 11745452171) (lf 963883576398102606) (lf 11745452171) (lf 11745452171)) (node (lf 1745107) (lf 720657310548230164) (lf 1745107) (lf 1745107)) (lf 16443580633)) (node (node (lf 810731505810817156) (lf 837765192095219740) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339638464533) (lf 1022435872601735188) (lf 31339638464533) (lf 31339638464533)) (node (lf 14765670602) (lf 6789194540624220913696) (lf 14765670602) (lf 14765670602)) (lf 3227927)) (node (node (lf 51129505521685) (lf 810734800788160542) (lf 51129505521685) (lf 51129505521685)) (node (lf 4228309023) (lf 1022431476434206768) (lf 4228309023) (lf 4228309023)) (node (lf 108203214782563847118798886) (lf 1153035865627951152) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3514795))) (node (node (node (lf 1237127) (lf 1144008872412823596) (lf 1237127) (lf 1237127)) (node (lf 8412490009117514285188) (lf 9297996781644673400884) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15638012103) (lf 855760901323079692) (lf 15638012103) (lf 15638012103)) (lf 974947)) (node (node (lf 7600770206283894702214) (lf 1144030862645379156) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1062946280693907620) (lf 8486529212276024311894) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 134705007239381) (lf 6493974572352735019030) (lf 134705007239381) (lf 134705007239381)) (lf 2072701)) (node (node (lf 963853893275631750) (lf 1026919677798285340) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638441930775) (lf 124804636852246) (lf 34638441930775) (lf 34638441930775)) (node (lf 16980353237) (lf 7674701306558673305632) (lf 16980353237) (lf 16980353237)) (lf 3260709)) (node (node (lf 34636831121423) (lf 9371909846634584522782) (lf 34636831121423) (lf 34636831121423)) (node (lf 105015844126878) (lf 140752723623998) (lf 105015844126878) (lf 105015844126878)) (node (lf 15638241449) (lf 1153049060304551992) (lf 15638241449) (lf 15638241449)) (lf 3391869))) (node (node (node (lf 1253509) (lf 954862085975212084) (lf 1253509) (lf 1253509)) (node (lf 1035923583015338118) (lf 1144027563506122806) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388872717) (lf 1153003977508569102) (lf 44535388872717) (lf 44535388872717)) (lf 7852564565)) (node (node (lf 10805715087) (lf 1144040758250029158) (lf 10805715087) (lf 10805715087)) (node (lf 131403519221903) (lf 1022421578413490188) (lf 131403519221903) (lf 131403519221903)) (node (lf 48934106488855) (lf 8117396137233185439766) (lf 48934106488855) (lf 48934106488855)) (lf 140204243271870)) (node (node (lf 14563877015) (lf 1144016568389681180) (lf 14563877015) (lf 14563877015)) (node (lf 105015911276715) (lf 1022424878290599968) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690018385) (lf 8117540257918819696672) (lf 53332690018385) (lf 53332690018385)) (lf 3195205)) (node (node (lf 105014166282395) (lf 1026915279751790636) (lf 105014166282395) (lf 105014166282395)) (node (lf 4765294659) (lf 1044959922079203408) (lf 4765294659) (lf 4765294659)) (node (lf 1071986468854513834) (lf 1153042464845299792) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 98964972404764)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139647037456412) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88521290481808) (lf 963864884700430380) (lf 88521290481808) (lf 88521290481808)) (node (lf 56630687948871) (lf 1153002877862707212) (lf 56630687948871) (lf 56630687948871)) (lf 1958095)) (node (node (lf 13624270987) (lf 1026922978682372154) (lf 13624270987) (lf 13624270987)) (node (lf 15637815465) (lf 8486529196882861523002) (lf 15637815465) (lf 15637815465)) (node (lf 1071970524325265550) (lf 140747018584078) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 2023639)) (node (node (lf 14161207443) (lf 837764092583575580) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 124804099981326) (lf 1466419) (lf 1466419)) (node (lf 12691792317210438467608) (lf 8117423161029972967450) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3211535)) (node (node (lf 18143888236565) (lf 139646433230876) (lf 18143888236565) (lf 18143888236565)) (node (lf 1024045) (lf 1022424878693253158) (lf 1024045) (lf 1024045)) (node (lf 107598678076771388835266596) (lf 7969822198936891752496) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3178841))) (node (node (node (lf 303109) (lf 1144001175831429150) (lf 303109) (lf 303109)) (node (lf 55528894341157) (lf 1144009971320061998) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436416071) (lf 7010483400919983849484) (lf 5436416071) (lf 5436416071)) (lf 17248919729)) (node (node (lf 25840603766799) (lf 113258758144078) (lf 25840603766799) (lf 25840603766799)) (node (lf 1417261) (lf 9371909873022863589454) (lf 1417261) (lf 1417261)) (node (lf 14430134467) (lf 8117423157731438084116) (lf 14430134467) (lf 14430134467)) (lf 17248886969)) (node (node (lf 954862087250813060) (lf 95663954444316) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 99517816152213) (lf 1022401787874983958) (lf 99517816152213) (lf 99517816152213)) (node (lf 14094516378) (lf 8117360113933724549152) (lf 14094516378) (lf 14094516378)) (lf 3162395)) (node (node (lf 1946329101) (lf 837756398552432670) (lf 1946329101) (lf 1946329101)) (node (lf 8523341855) (lf 140752723509296) (lf 8523341855) (lf 8523341855)) (node (lf 128108608413863) (lf 1153042462697816112) (lf 128108608413863) (lf 128108608413863)) (lf 3424615))) (node (node (node (lf 335889) (lf 837765197128482862) (lf 335889) (lf 335889)) (node (lf 30239724216359) (lf 954862083492184116) (lf 30239724216359) (lf 30239724216359)) (node (lf 14564335817) (lf 990868890144440332) (lf 14564335817) (lf 14564335817)) (lf 2007219)) (node (node (lf 1187857) (lf 1135024762768031830) (lf 1187857) (lf 1187857)) (node (lf 1062946280693858444) (lf 1144052852273938528) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 134704738771093) (lf 7305631311597431685142) (lf 134704738771093) (lf 134704738771093)) (lf 139104597410012)) (node (node (lf 2214797335) (lf 102258474139676) (lf 2214797335) (lf 2214797335)) (node (lf 93696104730989123407855638) (lf 1022413882771505178) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332690001951) (lf 8560145022098342395936) (lf 53332690001951) (lf 53332690001951)) (lf 3227943)) (node (node (lf 34636696870935) (lf 9371981904228622581790) (lf 34636696870935) (lf 34636696870935)) (node (lf 139650795946142) (lf 124807723860036) (lf 139650795946142) (lf 139650795946142)) (node (lf 909421) (lf 1153035866567475262) (lf 909421) (lf 909421)) (lf 3506557))) (node (node (node (lf 1384593) (lf 1035926879402246196) (lf 1384593) (lf 1384593)) (node (lf 3825541159) (lf 1035945568885194806) (lf 3825541159) (lf 3825541159)) (node (lf 100344827939109294114947084) (lf 6789122473134578204686) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 2007221)) (node (node (lf 11879456909) (lf 783713199668314140) (lf 11879456909) (lf 11879456909)) (node (lf 7010555477762724118670) (lf 1022435872064864268) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119311441748119) (lf 7969849206241004863510) (lf 119311441748119) (lf 119311441748119)) (lf 3260675)) (node (node (lf 12416458905) (lf 138546787221532) (lf 12416458905) (lf 12416458905)) (node (lf 104466155454634) (lf 1022438072430329888) (lf 104466155454634) (lf 104466155454634)) (node (lf 53332555800609) (lf 1153042461624074272) (lf 53332555800609) (lf 53332555800609)) (lf 3227975)) (node (node (lf 87421577519247) (lf 837764095133827116) (lf 87421577519247) (lf 87421577519247)) (node (lf 14161633475) (lf 1044959922616074328) (lf 14161633475) (lf 14161633475)) (node (lf 7315497005) (lf 140751984640088) (lf 7315497005) (lf 7315497005)) (lf 102263507337244)))) (node (node (node (node (lf 1597573) (lf 86870344515614) (lf 1597573) (lf 1597573)) (node (lf 88521290481808) (lf 1144008871808598060) (lf 88521290481808) (lf 88521290481808)) (node (lf 98531217821735768226848774) (lf 6789077436038792790028) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 17114718415)) (node (node (lf 1155085) (lf 1144016568860000314) (lf 1155085) (lf 1155085)) (node (lf 3959791659) (lf 9372080998813587701818) (lf 3959791659) (lf 3959791659)) (node (lf 12396576851988690042896) (lf 5903651739295679725588) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 17249001689)) (node (node (lf 1220629) (lf 963864884028997660) (lf 1220629) (lf 1220629)) (node (lf 12148170915) (lf 1022405086275698708) (lf 12148170915) (lf 12148170915)) (node (lf 14564384921) (lf 6125057710773940551712) (lf 14564384921) (lf 14564384921)) (lf 3178773)) (node (node (lf 15944730714125) (lf 1144040757645852700) (lf 15944730714125) (lf 15944730714125)) (node (lf 8389042205) (lf 1022438072832983078) (lf 8389042205) (lf 8389042205)) (node (lf 128108474179749) (lf 7969849220534656024624) (lf 128108474179749) (lf 128108474179749)) (lf 3342681))) (node (node (node (lf 1351813) (lf 837764097751072812) (lf 1351813) (lf 1351813)) (node (lf 88255274414894044227608580) (lf 9371900848231422787630) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 5973286981) (lf 8117288045344570212364) (lf 5973286981) (lf 5973286981)) (lf 15638077617)) (node (node (lf 81605370723237347941498886) (lf 1135020364855738446) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3020201997) (lf 1144030862041153620) (lf 3020201997) (lf 3020201997)) (node (lf 1744981) (lf 990873288190951444) (lf 1744981) (lf 1744981)) (lf 1153056760913526968)) (node (node (lf 84023517438318590189256710) (lf 1144009971319816220) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 134702322458773) (lf 1022413882503069718) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332555767837) (lf 7010591498306157215776) (lf 53332555767837) (lf 53332555767837)) (lf 3490079)) (node (node (lf 1302559) (lf 954849988058906654) (lf 1302559) (lf 1302559)) (node (lf 34638307647519) (lf 1022431476971077688) (lf 34638307647519) (lf 34638307647519)) (node (lf 57731273498697) (lf 7969849224932702535736) (lf 57731273498697) (lf 57731273498697)) (lf 3457387))) (node (node (node (lf 598057) (lf 1026916381478387758) (lf 598057) (lf 598057)) (node (lf 88859811084653856798556166) (lf 1135006070466150452) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302231115) (lf 666610816484802574) (lf 5302231115) (lf 5302231115)) (lf 1859795)) (node (node (lf 5435957263) (lf 139646433230853) (lf 5435957263) (lf 5435957263)) (node (lf 34637904994319) (lf 1022398488668962828) (lf 34637904994319) (lf 34637904994319)) (node (lf 8117540287063797563540) (lf 720658410059857942) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 14093884496544902398014)) (node (node (lf 3825410069) (lf 102259682131996) (lf 3825410069) (lf 3825410069)) (node (lf 31339772813353) (lf 1022435873004388378) (lf 31339772813353) (lf 31339772813353)) (node (lf 69825364418639) (lf 882793494203629600) (lf 69825364418639) (lf 69825364418639)) (lf 3457327)) (node (node (lf 52231030431771) (lf 9371729710346070769708) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228325425) (lf 1022435875957178438) (lf 4228325425) (lf 4228325425)) (node (lf 1941707) (lf 990896377935134782) (lf 1941707) (lf 1941707)) (lf 3441023))) (node (node (node (lf 1646761) (lf 113258623778870) (lf 1646761) (lf 1646761)) (node (lf 7046766629) (lf 1144039658134208566) (lf 7046766629) (lf 7046766629)) (node (lf 52232238784527) (lf 8117288046444081840142) (lf 52232238784527) (lf 52232238784527)) (lf 16443547861)) (node (node (lf 14027202705) (lf 86866519113756) (lf 14027202705) (lf 14027202705)) (node (lf 8781505959783715618958) (lf 140752723214348) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 118211661586583) (lf 972859989193064470) (lf 118211661586583) (lf 118211661586583)) (lf 3178761)) (node (node (lf 1269787) (lf 1035941170838618140) (lf 1269787) (lf 1269787)) (node (lf 855786745484361882) (lf 1022408385884373028) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12986944728738600517664) (lf 1153012775078117412) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3391821)) (node (node (lf 7010483411371519295630) (lf 9371783753541599313964) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 46734412161093) (lf 140752723869788) (lf 46734412161093) (lf 46734412161093)) (lf 16980484325) (lf 113258757996572)))) (node (node (node (node (lf 1335435) (lf 954849991347306526) (lf 1335435) (lf 1335435)) (node (lf 11208532131) (lf 9372080991117006307372) (lf 11208532131) (lf 11208532131)) (node (lf 127008023109831) (lf 675616916227932172) (lf 127008023109831) (lf 127008023109831)) (lf 16040927441)) (node (node (lf 81000833945388945089052676) (lf 138547391594572) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550774955) (lf 125351037239372) (lf 12550774955) (lf 12550774955)) (node (lf 14027448465) (lf 6493974571253223391252) (lf 14027448465) (lf 14027448465)) (lf 16577667257)) (node (node (lf 83418980840614172431630340) (lf 1135001672419213340) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 837768498751226002) (lf 1022418280415428628) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14832787659) (lf 6789149504627947126816) (lf 14832787659) (lf 14832787659)) (lf 3293461)) (node (node (lf 51129237069837) (lf 783713200205316126) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228341807) (lf 1022418282294476848) (lf 4228341807) (lf 4228341807)) (node (lf 9003056068993060733092) (lf 1153029268558086192) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3375457))) (node (node (node (lf 188423) (lf 1026915281966759980) (lf 188423) (lf 188423)) (node (lf 125906229436579) (lf 9371972905825460846638) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047159881) (lf 8117360102938608271372) (lf 7047159881) (lf 7047159881)) (lf 1071986469257216176)) (node (node (lf 96217938911371) (lf 116557293027412) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318390243469) (lf 1026938369496318038) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311307530437) (lf 7010456384819777716246) (lf 119311307530437) (lf 119311307530437)) (lf 1153055660596461752)) (node (node (lf 118208171548823) (lf 927840484519739420) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002839869819446395028) (lf 1022425977131155478) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 68725718556749) (lf 8560118000500578123808) (lf 68725718556749) (lf 68725718556749)) (lf 3277089)) (node (node (lf 52229017165851) (lf 9371873817837565493278) (lf 52229017165851) (lf 52229017165851)) (node (lf 105015911243935) (lf 1022424880303865918) (lf 105015911243935) (lf 105015911243935)) (node (lf 1908967) (lf 7969930289725995352120) (lf 1908967) (lf 1908967)) (lf 3449251))) (node (node (node (lf 1253511) (lf 98964972421172) (lf 1253511) (lf 1253511)) (node (lf 783718705347707014) (lf 963872580610506806) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1663171) (lf 7010438366023221690382) (lf 1663171) (lf 1663171)) (lf 2007157)) (node (node (lf 3288604689) (lf 1135032459349426276) (lf 3288604689) (lf 3288604689)) (node (lf 97318524510351) (lf 1022407284762116108) (lf 97318524510351) (lf 97318524510351)) (node (lf 9003002018649834291348) (lf 8117360108436166410262) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 140754603131118)) (node (node (lf 5973155865) (lf 102261024309276) (lf 5973155865) (lf 5973155865)) (node (lf 12416622745) (lf 1022408385615937568) (lf 12416622745) (lf 12416622745)) (node (lf 12913153249393488019486) (lf 7969930276531855818784) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3178809)) (node (node (lf 52231030431759) (lf 8412526040109193527340) (lf 52231030431759) (lf 52231030431759)) (node (lf 466977) (lf 140752723689542) (lf 466977) (lf 466977)) (node (lf 1958059) (lf 8117540284307098763344) (lf 1958059) (lf 1958059)) (lf 86870478536732))) (node (node (node (lf 1812045835) (lf 125353251864630) (lf 1812045835) (lf 1812045835)) (node (lf 11342766245) (lf 7896134307331279798330) (lf 11342766245) (lf 11342766245)) (node (lf 114912858300615) (lf 1153018271159943182) (lf 114912858300615) (lf 114912858300615)) (lf 8523800679)) (node (node (lf 1812111379) (lf 86867861291036) (lf 1812111379) (lf 1812111379)) (node (lf 11215841098488869093392) (lf 1022405085873045518) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1108004270019068054) (lf 6493974574551758274586) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3293449)) (node (node (lf 102815008776339) (lf 116554675683356) (lf 102815008776339) (lf 102815008776339)) (node (lf 1024059) (lf 1022425978070679588) (lf 1024059) (lf 1024059)) (node (lf 1876195) (lf 1153022670817132582) (lf 1876195) (lf 1876195)) (lf 3408207)) (node (node (lf 855771900802154638) (lf 1026915279751970860) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 954873085387358340) (lf 7674485122781442850828) (lf 954873085387358340) (lf 954873085387358340)) (lf 8523735143) (lf 8926265372))))))
set_option maxRecDepth 524288 in
private def p24523 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x94c43a47b19e0e00e4778805b002a01a412f8f010f620ea41d6884a8f63016c034801504be1ec478288488f631ec4782886c8f63181c33f8e8d0fb21eec3d88f0510d2217c1298d769e0b00d401b8f049e0f3c1c3e9889786fe225a783c7d3006a00dc4398f058cde3872781c38b05253c062df868d1af53bfe775824d05f60b7277ecca91876065c6854eeb8b7e182c31e47818f761e02761c3ad0746213a681c035006600e46518c31032e340a461c4ed0cb91f461c388408f5f3b0c77a429385261d54420838710e2230c3e887ae918719bc1c388708f5f1d543d788408fa300d401b8e1c8f5f0dec44a4755806600dc181829b05910a4e3e885bf11c2216430185b500723bc446f857b1186220c34382530b4e1ebc3df875505263bac4208ef985fa3be2149c85900ca00cc01b806905f60c3416e829305993bd6188835506993bbe2ef864091870eb4461868b11d13bae0198037059d371e1358b9a9b7b3bac02c48c387360eb447486e18c1a1b823e8c8830fa200e477888c311bd35ee30585b2918719bc4388067006e00e4034835506c2371c6bd85891b791f463e888e90fa71a2c75847d19dde22d4307863b0922234c44f8ef50ca619f4346868f11c2233c2ff854d0da61f443e9879f1b12230c77dc5331c31362601a803909b6137428385310ae935de2bd8037007235dc2d385891b113be614a82dc9deb3bbc45a86b51dea234c03380651012086477bc20b1ae53bd6469854d119e144c779c5491c213bbe2388eef0c223bcc31d4eef88e23bcc31d86450bbe3bba779c06500d61282778c57f0cd617142cd4eef80ca00cc01b8069059a0c3276bc51309f51eae3dd87aa8df71ef437d80588933126476b80588f531ea43df87ca84c30b841304edf9dbe3b7435c4eed8f1e1c8e3e087229dbb05bc76e47198f861c62775cee10df13ba607e81369cb7059c0a147059cb61c12773c425091d1d6e3df875a93c30e241c689e08f271ef43c9470d8f821c32772c20d1dc71e4c3de873c8f0b1e14770c7c30e093b7e0b88edd81e601e276dc0f500f13b6628886fd80b21bf43ca4ed78df61ef43c34ed5861601e2769c32106c13b4602282f88e8b1ef43a24ecf81d601e2766c17300f13b2e18184df8c220bd226bc4d70c9a137a745c6191d151b1636283b30f4939b62a38e6c9d9303cc10b478d8f7e1e32763c173051a3b1607b80789d871d74760c7bb0f613afe20f85b09d7b14bc32986e69d773a0c2f3477d8fa61df2738c57d1ce13ae633f85ff0da53ade07480c69d6b178432b852c9d1314ec2f7809b08dd37f60ca81a7193137de6fb83751bfa0c6c744472f8f821cba759c6fd00b137de2f282a9055637da3dbc6110c8117463db85d09d63183436f4e918bea116c7484eaf826633f2756c6910dbd3aae1bb8ea98cb60c6c18e8e859d0a14ba753c4b300511f1e25385268de31bc43e34ea5854a179a751c0c309193a8615283c10c320dbc32a86e68db31b0c36c4e9f8556062c1ba4e9d80e201d41084e9b8c0a1b6274cc60d0dc93a5e3078d1c8f4b1a0c36b46f38de61e9274ac10b02953a4e0ce8c46895312a425580288a070f0c37344fd8a06194c27e46d58c0e1b0c34183b90da93a4630785e688b3117422c80289d1f1b0c3648e6b1d1b1b0c33f85ff0da916a62be85a89d170f0437047b58b02161413046f58dea1ed42e84e89863a3a162308e849d0f024c0c48e8588be00a21f7c09307de044c0144e759cea1f5a741c5830b0a00a2740c6810aae1b4a3bcc7bb0ef139fe0bf8183005139f636186d49cf715fc2fc8d1c9cf3061c7024e6b9cd61f42734c6c3052a39a273bc3dd069939d63df87ae9ce70a6416e4e71881e16a2734c3ad05fa1b6c73482dc9beb129c6fa46d38d861b4a737c5310a4d39b633986ca9cd71f4c3e247578f761d5a734c7570f761f62733c25f0c2a098a732c04904be185471a4e6380b21d8437ec7b90df939861f48422868700dc13f821f04910ce619c864f0685397e07982189cbb1c6472dc7c30e753966256852882130424083865c9caf0c541b74e55806e0a6c11085c5048d394e32a865b09f534ce7298d2704fa34ca729c27904f634fa728c03502d601e2727c21f048d3936337833c9c9715fc2c184009c9335142198d4e9a3b0a7c2f34d179a2e34941358d1c9a2f09c413b8d169c8f012414180789c8b04140934e43820a05ac0934e418096111c03c4e3f86c238f633783409c77041419881269c7303b410740a5806602923a1c7c30e8538ce0248e329c6b09fc71a4e3782de085a71ac049043e098a719c263002a01e2718c049050209923b5c7c10ed538be2fb86710d9938b622880789c5701b428e44eb894614242754e298c36123a713c181030a00a2712c4ad1c0e14bc3b1c45f08450d9636183130d060d943b186d488df125422b846e9c470aa41558215842a14ba710c41b0051387e24a85789c3b0c541a04e1b83f60b940fc4e198a1215d270bc57f0b35385622586b49c27380c3cf41e182660782708c4ad1c1f116c2934e0d88b614ba3b1c7d50f921d8a705c4950ae938260c38e0788b63816256852e9c071f4c3e84e018ce61b3a6ffc6f30fb537f6296865b06e937ee25685269bf314cc25e4df78a5a085625984b50051084e109806d042937d62a385269be7152c22b840f08f5) (q (ReplayFast.packedGroup 6 0x2821a7c10b02890c461aa8311069d3e6e10481e09f3317ec3664f978cf619727cac693083e16c27c9c3bb0f2d1b6630386d88ceb19d43664f9185360b2a7c7c29b05e93e3630c83c10dcd3e2e18a8f1d1cad116622c85e69edf3c741ba46e58dc61b9432a8f6e9e9b184c7a64f898cf2385a7c3c16102853e1618a83749f07090c2ce4f8184a60b727bfc31506e1174630485d09efb0aac1b94f7b82963a5408683709ef31bec38840b18162182423e4f778bca0b2a7bac16702913dce14182649ee301bc03982109edf177c1b74ebb831606241b58eba9edb01c42004f6b8cda136267bc3150679322e67b81c119153da60b181428af315543028e9b092a15e423e4f6784863d962fc85a09ec7186c2f34e138dae384c2bb4f61853e0dba2bcc1c70af13d7e18a865c9ebb0a941e74f5b8bd219843644f59811a03327abc29f1cad3d561548f53855612a27a8c23b058d3d3e20484fa9e9b107c2444f4b8cc61a0428487a10aed39b66fa85d71cd91e863d0879f0de2380c2e7c6c90b9e1b4a71dc4a709a91e2e1f48420897b14e479184951c761f3a251c5eb0a12199c251853307f212f423687790f1502e615380b905e93d260a1801d01993d1e0b583609e8b04243b2c32d024d17263318f2280b30fec3b280588b3717242cd4f43811603127a0c10b1e7f05940a14f3d851a0d8279dc6f90e96095279cc2f505ee0a8c1314f37854a0dba79ac08b01993cce08481268b1717ac2c54df987f2142425186671bf13cc60458eb69e5f022c0634f2d8c323c92795c45b1be93c8e29c8ee98bda1b223d9c4950f653b7607580ca9cd3185c7564e5581ea084271dc6f30ae9386629a8e189c4b042c0a1458b87f2162a6f9c68b0f811f2607480ca8ba30a542e847c387d210923e0c6170dbd1efe0228f2288bb006422e47bd850e39522cdc57f0b351eee3038e688f73012c712436587660d923d9c6011be51e9e01f8ee884c3012413047a5851a3b723cec16506c11e5e36187a48f1305ac71d458b8af6162a08dc02d023508ce0178232846b00bc11a4231805e08c21fdc03107f5028601580a0813b00ac04e409f8056027a051c02b014504e601f8138826f00fc09b413b807e04ea09ac03f0269047e016811e816700f405940b7807a02da05ac03d0169095e020825684b3010412c425580820952090c02d024108de0178236823b00b408e44138086104a20ac043082910460218410882f010c20b46d78d861b5a3bbc7c90eed003e3dc800e8ea31ee43a847478f721d1a384c7b90e111c4e3dc87128ee31ee43b8477b8f7a1eca3a7c7bd0e9d1c9e3de87268e371ef438d476f8f7a1dba3b9c7a70ef51cde3d387368ba31eec2e847698f7e1e223b2c7650ed11d9e3b287968eb31d943b947538f3a1d623a5c79d0ea51d263ce87488e631f0c3b347018f861cc237fc7c10e95016638080588df31bfc02c46f78df20162377c6f700b1003e377800e9d371b0c74d46c98d821b2236dc6c30db516362bd858c8b1f15ec2c7476380961d8a78bc04b1e2d3c4e0228f129cb7011c72d4eb7808a3ada6bdc5811af53b2e14d8eca9ccb09fc7324e678092399a730c04b1cc13a560238e949d0318147404e4f84fe393a721c0351c85391601a8e4484bf012412f42638092098a133c04904cd109602584248853012c21444238096108a210c04b0841109e025842684cb01241324247806e091a054c0330151029e01980a68453161411443f18b060fc2096c035025904a601a8128824f00d409340c9808a0322066c045019905160238144828f011c0a3414b808e052a0a4c0470291032e02280ca818b011406240c7808a031a055c033015504ae01a812a8287011c0a1412f806a04ba2cec57f0b39167e2bf859e8b6716042d945b18b0216c2122c0370489092601b8248849700dc1254401807210021ffc03907fd101601c8404880700e420144078072101a2d0c57f0b413c660228f189de317c477847558bea1d523dac0490f69392e01c8e4a9e53174c7924c3d856a0ac461e4f2784123542792c68b0dbd3c8e062808d011e179a790c4250b060fb432e4f1f982632440cb8cbc9e3b178c15582a90cba3c6e25784b1005137fe2f185e1012a3a0a3c1cdff0f053c6607584811e253c5e23f87629e2b192c32886b49e27023c0634f11808a01241794ebf8cd6171435a4e158d1e183c2c085bf1d7d1afe35f804b09f911f622b849508f9322664482d51b0d166e3358e150b353c3e686819118813c3634784ff0c9a1ae2773c68f0cda144c35c445d8042117477346bf8d1e13f427f83ed08451af635e86490d7d3c2e6228caf0346352a784c17104313c1e0b381650d713c0e35a86b702e60d8265bc66d094e1972627cc4f034e06ac6064c4f996e068c6274f01985e32840d88d4a9d173a2c102820913193a2e4e4820b120935de33685190d6921d6307849f0c81169e30785cb093a18ea2bec57d0c061a1c2d347b18fda150c43c45a784a6169a149c5811e01016e02d875505261ec441ac38f06fe20d23d8cf0300b60a4c15287b08dc31a2c745405b8526016c43a86511aee1b8444b8ec3178d35de3288eb1079121d602d85e305263c0c3d8c033006e0e3c78282cd1065016e1498f031e0e1ec4368805b002a01a4761825f07923c046c3887506fe213a43ac37f1122) (ReplayFast.packedGroup 6 0x3f76087810d0cb93f6e04180e5014d1c563ac87149fb313247244fd59a9e1bba7e9c4bb01fa047a7e8c31706c13ade18d82a906e939260b481289af7169412b4d4f8e461bfc09a8255036e0b44062462b81b200ac01f80fd0dee1c646a2461f8c56187c2f34d45834604726a1c0ff031e047205cc44d01711d4e33c85a08df31d6439642ff8df21d4c17f4d1b875a0e7c1d28a628b5f15cc6f745a3826a002c12a459782de08622c9c071043116462b38da68b0f12b427d44cb8216396a263c073043112fe0768f0889571324249cfa9025219bc08444839b6215ac6d3447f88661bea090c15901fa139c09c40b7897e132c32e408d8856014402a8fd30b26352405b8d29024203dc07480ef1a8e31c4617842f086a01f46a28d43011a0fa41ff84b7099a13146508f011a963fb4234809f0e0e1c0c38d870d023a02d407d80fd036e051466541218242350c21c8d4f016e34a421a86371a8d048605b8d291fa600e40908d47085e10f46a28d4f051e3902090c0b71a5218dc0908e48866f12140644121816e34a421580391fa6012c03c82871a360a04690821d051a34dc1f4847f0b2635241ff8401096e13342c38ca1066e048223fc5931a923f4c21584c5080e147425085c50b4504861938120866f32846a58fd50336340205cc591080102de05b8c2f092602e212dc4c90982149a05cc42b16ca353c724843d0872351c6a180f107d210041ff86770942120c23f85af015502de21580b709263ada05bc3371fa2346c01b8fd3085602dc011801b01f602e4145807904b631c40758d47086a350c2cb8fdd055e091a12dc42b004a096c6a2842d1a86165c200425b895612dc65080970b2635242158b6504b613c47f68f01032e131c7ec45ad8222197212dc28b0046009421285ad0d4e16f432e8319049102e605b80fb1fa2346c01b85931a923f4c2158d4f1c9210f421c8d471a8602e4638807d056a3f6a05cc01d003603ac24280c900f21e2c730861504b613c42d940b7896e0cdc7e88d1b012e0bec2c98d490856124c6a78e49087a10e46a38d43098a3c0405c827f016e31c4242878b1cc213c46bd40b79a42353c21c8d431c920cdc6508fd300aa0144215807d1fda0b543c58471016e1c440a3871b1996166607e811c817339246a784391a860fa421e8d470096328401b8fd308562d9403c80eb18e210042cc8fed0f861e2c309847f0bce088434680290b6602e412f4fed8b26352402a84e109e6353466580fd03b604747d287a69fc7088c12443379fa2346c01b85931a923f4c2158b651fda133426084cf1a8610e421684351a9e35146a3828b009601e47f185ad066e19742cac32f024d0cde145802302120cdc2ca82489fdb3f4468d8fd307ba34dc198812e9fd709fc12f4fe9899a04a27e8c4931fa13f9e08d800501393f4615980970b26352402a805100ae10ac6a78e490872350c1f48fd1096e13342628ca11e023f9c383809d000a001c08e84010e3a161c3a382329fcf025c2c98d490872350c26284cd1e02328425b8fd300aa1c6c08e80fb01fa332c7f2c4f3028d3f8e24f8513084d3f8634d865c9fbf04140944fdd812e164c6a4805500a212dc26684c519423c046a5811d08d21c7438480a28927164c2498d489fb7025c2c98d4900aa014425b84cd098a3284780809d1f3e04727ecc65d0222340211ac23508013f5e07f819702391e6e389879a9fa73f4c6a485938876351c21f85931a9d3f567808749810a029a38fc4230d2613fa11ac5bb0845048602a8057046a04843a4871e9fa7146c2498fd188563ade6a78e490872350c1f483fe8e9701f405a809f0e573b8438745af8bf2179c15e859c8b57046c7d281368b4710ac6a78e490872106c1ff8d428b2718cc6a844ed899204a2249c6ad1aa1086e080817d026e1c9c399408d80aa0144215847116ca10bc249843b087a35146a48d4f009639841f484210b5a16ac27084ed09e6332c6a6847718e2164c32e821b0b4634040fd810103a23f3c0668137185e023c04687250bce3b842c8809f0806067c2628d4a8b4700e402a80511e6a022c08881b7019200a403680e901ca0c5c1118d29185e346c15980a10e0e1c9c3d38ca1099a04aa10dcb65085e351421d8d4908560fa421084ed087a353c73085ad0b2619742798ccb09c216ac2d7804b0072015402b82d11fa2340404581110052086c15185a305e21d2c0748eb7051e1cac0db80790f4e05b465045938b26132c2014fd1885e351421d8d4908560fa42108d4d09e6332c270805500a205dc08081d103f604dc7e78725185e3b840ce809e8b4710ac217843d1a8a353c73085a30b5e095c6904fcf810603940634f1b81e2029a710cf1b1f6a13ec0a08e209f9b0a1c1244fcb8512091a24cc43b0ae6038424c4fc98792030c1e549ef93de0e3c5454fc78cf612a426d4fc5820204d27e1c2a307913f0604080b49f7f0bac1e74fbd8c1e12327ddc43b17cd3ee65eb8b950b4a2fba7dbc4ad09fd3ed678d84fe8f8711043e14fb3843a08c27d8c2bf048d3ebe1bc83870712243a7d6c2e501d20c327b9c38f06fe0e2c4ec42e185c23dca7d5c3151ebb0dd47ae83709f5305b40974fa7853e0dca7d2c7190e493e8e07280aa86230e9c1884fa184ee3aca7cfc7090e393e767598f9c862304cc34483109f3b1e5428647858f0a))) (q (ReplayFast.packedGroup 6 0xccc195865c9fcf3b847f350e188d6027a86fc4c507fd43761958248825704ac19683350cb9436e0e290629a8705546a14087810e02242f350d988ee072405a50d785b602ca735c27f1cd5435623a80b4a1a7073416a80b2a1a307347e050b1805a42c27f4c1f31e851e160828fe8814301f423380a08e6300cc0768078892f10d406b846700fa1e1424b44818902121c2f343fb885a0f9c20883fb0e621db230bc6170dcd0b7e16f82e70bcd433e03880a6a19b139c09b4ee381fe0c9c08d450b841a3b8c28544ed82da13b2715c0711c55432e25285130cda136a72ec20d1cba0472716c0f71c59412e04080b289a70cd4269904a980706940c98c02a19306a40c98adaa18f0b1c16690c581de029a861caed0ae62bba860c16d0d7542fe0458e82a12f425c5bd8329163d42f60698b0aa00717ec3259002a177132484d50b9962e05645b650b788ce0374051508f864a055c08d508ba1162f4421a8be69b8f423c6e38b84a16b0ca47d950b382ba055459350b19d661c7408e50af81ca020c06250ad83522b92855c03700660b32854c3df15c9429e06c90a580fe0272851c3df07c22e7a7e6c57f0b0a3f322c9c0750b25428607180d51615427e2258400a13b08645b1509b82c2040c094509982d208621e2c3c50dcd425e1928323163142560b480ed0431424e5b183dd16c14246075902aa11f09dc1388b76a11b00c40178b7ca11710f421c8bcaa11306940c98b14a10f03640708aeca10b1bec37b87071fcf1c647f3508389a21012840c02d00622c8283ac1a520e941fe00c805d014d2a96328865709f6176c2f08489162e2dac5b48b6d0fd62a945b8507d866240fa83dcbe70ae62fba83cc041007a2c0283bc083019141d60d48ad6a0e741cc5d5826d173541ce13d8271171141c65f68b6d16e2159c5b54bed97da2f842b48be497db15cc2b58beca0df1ca409b4aa588e6138c552506d82c641ae0f5820ea0d30414096470583221c127fcc1611ff11c1606c807f03720274382820ca07f15fc2c2903ea0cf007405350658b122d9a831c14f026d41861f18ba2a0bf194432b84fea0bb02f4246504f8b0216141314be397c62dbc8278b6c97c72f8c2b9857117d52f8e5f1856f17c1416e2bf85850516092282ccbd309762fc23f5cb6709762db23d7c57f0b061314201468785aa0bfa2bec687074a15f412987ae8fcf029c042852e8fcb1f9c3f580788fc71f8c3f28078a0af2fc45f4857316e941562248400a0a70c24148863ca0a30d24598504f8ada2daa819c0352065413603280670431412e0b5812ea0932dec2c48bb495e341245b78af10346064459486c916b141268248add032a069c56d86c915ad41260d5819f03622d2c3648b16a08f094c5c6504581e21282821c557137940f60c2903ca0831574553503f8512092281ec1811d0540ee18183c8968f2f6c5f684e7168d40e6181863ca06f05dc81ac5e10cae14ba819c105010a3a0a818c5e10cae149a817c06f043140b62648fa8a057020c0534f838cf23e0a813c6fd0a15408e2e985d905e94006112831e9c2f17e470b4fe582ce3f927fcc103024d13e622d848c89ef13dc27c865c9e9b0a0c1314ea7820605840a34e6b843e0912711c0ef0149382618d82a906dd23be0b481268d9305b4722465f8d321a9432e463181ce3d0a313c6310c4e179a322c5e505523a9c29345038d9224b428189370c8a23bc2ad865f126a24bc10982090dda35ca32fc503126e191447783af0d9224b4340855b0cbe1b5a494c90906e919162818937125e3824322892920023762494c503126e24bc3228e090d9224b4340839b0dae1f5437890228c8b1b2449686810fc61f943768935030e24247548377073619147358f4c9213179471147ad81e63c22281c6c90c1a1eb434585028f5b24bc49688ef0426153c10486eb1ae51b263d6892e8cbf1f5437889090cbe1b242f689288f5b1eb449b8e09204e1f147018eb91ff224ca813d00b0c8a24d27fcce15125618147fc47ad8dd61eb2805c5f30dda4082775c2931dd6409c140900aa05319a47cc50278c1616fc31d47358e261cd2812c5f30ce93e5e2528f96a047191449a85f3204319a436646458cbe3c8c49446438c8a174c321501f82ca052280ec5e506e9406e0368142a03308ec7fd5017883e1a4c27d4ff99ff21b4a80ac45708f5404e73c81870bca0dda484c38b1212248a704c54d1c1224b2700c5471c0138262a88555125638244775011830e3832807c45b09114036143830c92130c543f287e30a6237dc0c386d1071e24247cac29f079e0dba7a6ce7d1d1a1b5c2fe860512661534495892d1e9a18cc7ca4f4d9d1a1b5c499854d125a116c7a6500b81ee0c323d6c60d1d591dce3b987aca01311342005007881e3a042ab87d90f0211ea6f9c6e91d6124c63748df28cbf24c449a865f0dda17cc3665005894e14a2801c6ed0d9924c632f86610cca24c449185f10b8a1674121838f12110a5e14b8908a0030ea44924f538cb63adc7a983749fff117c20041e1877607827fec65506753fee18a8e1d067605ac0944ff98d0624927fbc6530d753fd60c383ce9fe7116c3e34ff1895a19727c1c5f91f053f8629a86630d913ed62e6805b00f11a9e3538fe08e97067c0e6874a827b008c00e813d1f6939260848e489fdf0c9c1184fed828e) (q (ReplayFast.packedGroup 6 0x295c1c4898ca3cf0e3c1c6898ca087061c8c34e7d8c0e39f2820d0410ab6410a820d041138926be8b783af135d47960ff81fb011603228b7c3a30742272a752c6111d4912c6308916e854f13fc27e8657096212bc02582a6a3c70dfc1bd8a14a3c3062c0c48e82a36b02448da46e38d221b8a8efcd6f1972068c62851dd8722476e1c589449d7b0f0c0c38ebc8b7716ec31f42a7854e179a4eec38d071227728ecc1af1841475e1bd89189e6f05c410b43c187823cda203c44b080d465634883c48b4300e401b85a0859f465416743c58c320f128eac05d0051474e25685d70a5d474630883cea39f0e2c1c8894ca39b021c054508581ba42128e5ce852393178432e4e85862e3a128e3d13f0cb947163478fb6a387026c5324ff78c9a3fda8e0c3cf1ead46fe1c88920a37b193c32a86ba9cc7398c1ad475184aa1d44394490d872224328ddc0ff023546e61c88962a0cf01b483351b788b614aa153c2a7054600a28dac5ad031946ce22d8ea2a3633f6c0fc461b8c36116c2f3518d83ce083a8c5c29b231a462c73282c6a2e704c42824753862e0a748b9459d806e00cc16242cf8ea60b3c2ce51af86fa0dec48f4025804200940c651ad87c20f4c6a551ab8bae18fa674c07300da0c32640d19704763a1c75d4c77851a0c3263accd303b631d2637cc7719aa076c6b64c5d98ba34f466481db18dd31766408ce9039231728d4cc91194e076c62a51a782d63f7a4d4c3891351469614f8f84a3470e344ce51a1854a0dca8cfc909233d4076294852b0cb6407275ec3770bbe179475e519f9d520dd28cec999071229728cdc68f09fd466604380a69b1b36341f08d36a32f431c04282cc9e1703bc05549e39e160e341c489e28b671a342d95195847e00a28c9c3bf22fd33fe67f819d18593c2e4a6838712413c067858f01034e06ac60451918caa196c37385dd0a5d463e0789130a31b0b2c7ed82eea3170b2c7ed8f8ea313011c02281fe9d5724247554ea38c363a8a8c3c2a5077e0dda8c2c08501513fee18a8ffb020a38747e5833c9ff70c547fd824700e60a24094833ca30717d4320518185320c4c129875d869a0b743ab875c9ffb19247fe4f51853a3d428bfc2a51cad24a60c38928a2fb040c0a2517ba03e05240b0833c8b1b17a4330858c9d0b196c18c8e84a2f314a429584b522ef118401451758966117c2935173847608a28b8c5f5053e0b1a77fceff052545be14d85f50bcd3a5e2fa845b1d2d45b600f829d218d3ed62e58fb49cbb055472e450d82b21432095c16b0255191615586448933057424c4f2180963c82890c10122411d2e06b874aa1a70204869413d80ce04f2315c14f0c553e1e0818f86a00f181480350e382ce438a8acc43122b1453e21f914e9db7011c76d4ee382ae3b8a891c0d72245435606b90d4a1b3035c86c50cd82a64332050c0d7014142d613590b48e0b053c38250538bea414a6a2c1551a893f4e0a98fd29af709c46bd4fef84ea3fba8b5c5551f2502c62a980b0a2bf059c8af4fc782463f1a876c0e521d9437614490dca1df0584877478582da1e127d9c26b1f65429e0c890a69f630a1c7d847a7829a1e9a130c28104c11e2601a8788924f140c493516982d23f7a83bc0e520ed1ebe22587ae9ecf19e47b3478b88821e2a78bc4431e2d399610f8e649cc311047304e4f806e393a8b3c61b01860be2640c1c1038a320289fc319227d45961818f90a2731a2c89c51638112029a8b0c6ed20513b361468ecc85c31a34170515f89ea051a871c4ef028d0cd60b5812f066a438a8aec0f10155456e0f78f2ea2b3138c2398410a2af00fc0a986fa9f1309147c48246a2ab09c42c4821d0465454e2eb848ca2a317d431f514f82be14428a6c0ef2261452e0748f42a29303d410c514781e21d228a2c1bb2095450e2e985df058d450634785049c5b03d47844093851e38b2048c0930122179a895c4c5220d19de33b912aa27f0c5c0144feb843e3faa89ec0eb094144ee10a818900513b6e0b18edaa2731bac758446d88ae11b289bc64d0ca61ae289ac5830b02195c32884fb0cf7110c21144d782d2083a17bc4d709aa19ec72242ef85ee177c17741e18ab607822c7c7cd0f56163a899c5830afe100a0f0cf9303c21cdc3ed5131810a0292897c29906c944b60be872f0e2d43c621a83e708e643c22ccc14d0b3144ae2f8859c8b5b044c2d6409f80fa027a817c073205d027e068809ea2530af42f351278ac6157a892c44500f1448e04090d4a243064403f802b01c2053c0dc803f0dde1cbc0be474b88d21d2a88fc69f0d56042288ec0e721d1446e75987950a1d1436286811c8b631a342d851199d661cfc1065117839a05f2167c44d07fd0b1616285d9059d3f1e00e801b0026008c7e351158d3a1972889c6f908294446190811e8e4305c4398450d8e421d9c286510f8d1a098a886c1972201442e2268402a213111c2124e17848a385c124510787d211041ff510588961472881c0dd08ce027a880c07f013d185e3488616a1ff0a4403c434f83c60d3a87ec07d21f7034405a50f98b8a43de2f8863ca1eb1bac74c50f38216051a878c4e9082143be08181f5028943b67e783bf20ed20be0818fe4905b20bc4168078a1d70414276447f808611fa874c013003601e2873c223063d4396008801900f1438e08481288667) (ReplayFast.packedGroup 6 0x12c8924e739cee39ca738c4ad08b6107c80b4e69818a3d0c7be4e138376321a342c4430849180634286009be719bc2f08461238d37268e4852e859f12cc25a84a70bae0b3a530ca610f890a2e145824699030c6c15483768c0318047384a95810a00a2549d22d12ce0e4454b4a8f8cde00dc01a833e951319bc19d833506810b3e23082ce894719bc18a91e709452a1e2b58dc892130dac48444a3894646923b9c447084517ae2f5858b0a661dca542c5f522c92a0611082ac8947128c7ab4a7b8c7618f407b84a08c27367c2c48d78883f184c20f921903de123a530ce030da928a62988f5a93e71f14701889293631b5c498c3af075223ca449c3a90f2d1b661d686d88ee71dcc91b47a381de1d223cfc5f5228619021a8c351081245ca3bbc1872349128e1b58c8088db155423640b181622a22236c209075e384a058c46d136224c453d80b1152a27cc23689b114c21ddc54284a30a122a1c34791b9152619a429980b1152a27cc23687db0de6387c5408e070be61bb43078bf92369128e3bb8a850a6602c454a89f308da26c42bb879f1c062982058d1b915261ba45448df3150e46e45498777150a11b44d88891112619a43458a7b0f822a042ba8457092a1e8c2518781151e02c451486190b3537ce34891b91be62a4a4f9d1b9152627cc73486e9152939a623689b10aaa2a224f9ca8908da26c42a9854f0aaa2a044f98a8694c33e4c5304df58912258e22284249263081c4b14783811606323bbc4bd0eed1dfe34786ba8b3717c42e290f91d7e166c31d8ec70d6d17f67cf85988bef114487f45a7991e070467e446d88da2a2223dc45b246111b62368a870eee11ec5408931152a15342f986ed0b4e3cac54289630a1237bc28e81711ded15d624a854b1df511ee53d849508da2a1c2a5877708f614c42a38a850a1215d43cf8e031d02492a23dca7b08da2a1c3bb847b150a12f66fa85d71c0111ee24a854b08e212dc28485331bd6379471585f688db2a242368a931cd217f43478df3152a15443bf8a8508f6141c53d85331c1612f43cf447b895a1a3c734846d152637cc54a85510bfa13ec53d8a610812115c24a868308f61e0c369477f9cd211b454984710a261294334868f0a8e13ec73084d488db11b453d44bd9c061b4c3418a6088db492c73484ad0aa2125422b85ed0bfa1a3c2368a851fc2198c3e684bd0f02141c7a7847a88db1a3c73484ad0aa2125422b85ed0bfa144c4b184fb08da10243bf4e699502224444987770cd2381c81e84ad0d1e19740c2818108b6183c2f986ed0bce089c714831f0bf60ab24f9ce6915291dde8dc8a9288db14e43bb86f108da3a241cb8f5b07e627ca522c4a50a2613fa4f9c9f3151e3d9c52245fd8bfa28a4303924ba2722a522fec5fd1122224c8ca8a950c0a2a04925845b207a38a425882a313e6179c2f9838f152538a6061845b1c4e106c714524ba32a2a543028e07150149261d789668b471c9c3a785a2a48f01f405952458a421972921c14902861a3c7ee46cb8cd21b2a920c44b007201140748ecc89df1aac277865ca47f36ac65584bb1b3d35666ac8d6b097632a291ec1691c8948ee1ed8dba9ec7473c52e47a9854a3d8a2c6c58d0f523d6a91cc7a30ae9480618192009b7b36f485352138c220a6c18192130595482e1be837b1241480690082f2a3e703f485851af8612482a8b8c65922e1438e1bf91aea1a70354869413d80be04f22ddc5f10b751b6e34086da8b5319fc2d446678cc647ca2c5c6670b15437608790e28447088c86e4fd580823f523bfc77f08f547968f280e903fd313e6278d6d194e06c461c45f7889e128214bc299052d16862fb85a0a46f0fe491752358f9a1de4917523380da1282918c0c31c5148be24a846c8437020410d45ab81fa16aa916c37d06fe266290cc693243148ae18182f2a4530c0c8a85227853a097a912c37d06f2252a911c3e9080140e62fa86112071086e0e6821aa44346dc70684a70a91387e2a88e1ea02b125480a45bb8c1616ea22cc60f08b1311662281b5035a30ba622cd4b0352311290fc44b09b917ee2fd8674a43b1844179521b9cc2136a705c5511c15486620f85048db718142ab86da9467181c519521785360bca90ac5d70bba18f2909cfdb05e50b0615c82c10bcd28ce3028a32a25f181c8974679853e0c32167c679059d1b7e32986dea42304340a5520f8bea18f2906c5dd05e5482e144914320a54826011818ca40f01bc05d8f38a02f12b480b8e06a40b3f740a552038a923962900cfdb059147fe22884a0a3fb395c2ec8674a02f1a4c20f901709961412809c1871d52404a8fdc6050da547e6048818c8deb182422b86f4a3ef177c16551f58bea0b228bbd17522ee149a8c5c5f5059516a62ff85a888ab101422a51718c9615fc727833aa1db3a5c14f8ea50c220c0c8c5846122e20b2c87680a705e603c471a83430b7a45428f9c53f1dd1462e181918aa3e347748f7c95f06fe2632296c5e508be11848558028815302a48c280890a593c2e8ae8f0b0c8147b60c38e58a2df1a4432e4a8d92d60fe44c449afa2de26bc54642cf8b420b3a7c0c29505fa3e028f5c94523d30e1c48c51cb895a13fc0f891cb1c09479e01b8035068145f60b0917ca3c70eb473e4a15a3ce28541c88918a3bb0e441be8a8a93df478c4f74a57a3ba)))) (q (q (ReplayFast.packedGroup 6 0x15f42ed85d50b0216142c1864b0d6218ec31e86cd051a03dc13190e921ca016c0148e7711ce231e5ce85a517bd0ac62be8bfb0d620ac2423c183230d0ac6158884700ea0d840318ac90afa2fbc5e88ab9118e2b341988a3f16552b362f186590baa38fc92e82cc957315f4158884700ea018c56485e30cb215fc2c28247170a38fc4eb82b724b62bd24ebd1bf143d0ac62be85db0bc617542c0806f05120a341418b8517562e6c16382b113d628741f083d304a62dcc5e289d710ea0bca423c57d17a22fbc42388c70b021614131857d1736299455c816f02d62dcc59581a50976260a55cca0d06c129962ed85e30b020114915885c941b17542f190ab0bb601e41859151246e0b1a463cac90cae178c32c85d50c96136c0b5836106622a4c46282cd20660dd2423cac90bb617842f186590baa211c01a8a9306de0dd475d88c594ca23aa423c57d0b0a15fc1238b850b02098c5cd8bef17a2195c3258b2b09b612ec55c88c7118a2834423822f146e294c1af8079060e471a564c57d0dda2fea42ec88711ce094c42e4a7795a60e444cb4a3f897628fc4c147eb8fd62c5a51fc38d072228fc5064a71a0ca2dca0c1c17f03063a0a533cf73249d29961c8880e94b3178c2ea82c714b22af41c78a0c94b3176c2f186591f8e3a0c549836f06ea060c04582f3079d28fe8018abc947346445d44a35971e119c57048479576094c535457d8d5e16042c2829104c6176c2f185d50afa211c46c88db146a172c1af905b14b20e1c9008a16946b176c2f185d5060e0bcc0758640945f0f845ba48478afa1abc35985810b0a0a4413185db0bc6211c17882f901d228bc71b863720ad28be2ed85e305f20bc432886570cb2192c31b9057132707946e448478afa178c2ed85810b0a0a4413188470c6e0bcc07588750d5e1acc5f88b750ad22fe243ac1ed1c6d211e35786b30ca2195c32c864b20ae41640b78ec903ce37222bec57d0b0216141488263145e15f443a86af0d6616042c2829104c6264c1b08a35108e269451f9057173a0b4c31b8bae934b289c1d389a4908f28d414886b310ea264c1b0857d10b628fc4238d1a90b7178c32c85850b06216c513885d073a28b473f8376946b1abc5e3857d90ea1abc35982910b6a0f241e7857d13260d8442381e70b2e469492a48478bc60a4435986af13260d842ea86570cb2192c82b8637146a136c7e38331058e0dd4785818323aa211a51ac6af0afe1acc82b84510b0610024c9c6570afe160c325807502d6100426d487594ce299442e8a37147a216c4c986af0d660f3c43a8a351471299e4c986af0d6629d4443888514d60f3c43a8a3514e129964c986af0d6616042c2829104c616d41e7857d173a094c47388e5157621d45648a358a122fc243ac6af0d66175451a905720be059431b85cb10ea44d251ac6510cae07ac27f457d8baa16042be8675159e0e444c749938b0216141488263132628be5668a3d14ea0e94823499393260d7c35786b3052216d42bf85d5145e28fc82b84510c6e28d453b8887110a29ac03c887514ce17ac5324a3f8d5e176c2ea8a3f0c822e1e07a8596947f0d7c35785d518ee03cc8018f571f6a23ac1bf8898946b0e945e34a2f93260d7c35786b310b628dc42e8a2f20ae28d40388596946b1abc14886510c963b7c82c4a2f90ba216c2bf8a3f0d5e0a442da85d50126114403c8875146a17ac51749938b0615fc88586af0d6616042c2829104c616d4328864b06c23c1c0b5857d20be2e745c38993165a28da5c3c6b30d5e160c2bf910b165a29aa4c9c58104a62aec56483a50a122f0a2beca59159a28f42be8a7492e3264c4c183f912e1211e5c38845108e172a930c57f0b0a45ca92fcb8115be119c5be51c78bb6175431f8bab0afe161403780f1048e471a92ec5e30cb2496e819925986ea2a4a82cc5db0baa18fc3578640965b41645964b5b95ea2d243828b5aa4af1d5442252558bb6175463b80f50c81494e56e8b6105662d728eac5850b0601948ea525180d20194186524f943e0dec54b4f0b8bb61754785524d87e6136a925c6510c961aec31986b8a46f00dc2f185d50596090407880789dab15fc2c28037050e3b5412344f38b02160c2798424a4632ddc2c48b8ea433133485151c98afe0e444c95065a0ca2d728e3cb8505662bd28dcc0c1091946d656c8b4108ce2cf28c8cb1d09762e8a5c3cb87175e0acc57b517984322d823b9c5810b061dca851c44b2265424e8519092a2e70a1c12351658cae15fc2c1864b089613642024dbd96ce2ba45a880d902aa36f28a9c471019542fe08590bea2832ecc5d083e316c944962ec85df0c793e2e33791e71f1543fe87f8d0b033e30ea87fc195035630aa80cd019195206ac6075019834e406263bc0f318ed3b3e2278ecea03306c461d50179ade379c2b58df08fcb174c8a94395872a0e643f2500f901a0e6447450078a261ad22e5c5cb0b9a01e27cfc04b008e12b48a04f7d88ae401a6b8cd710b4a35727b3c60f201d3d3e8ba8e2722f13cae2df85b09deb1a0c1d48ef4847b17e411e916c9df7011c02585049d8312b43478dc89513129c70645a984762a221a8c67f04a61b541dc87d90fae3b043ad83510b513bde28985489d8f3a0c337865d0966129c80c80289d7f159c6a34ebd830e464475e4e89814e02ac2fa80869cef) (q (ReplayFast.packedGroup 6 0x53c590840d0e221d3c12c8301171d103603e85810b06436487d8bcb08e211e433d8bc884b300ac3a28259132e2ed212cc7270ca219642c0864b04de0d2412c86fb027610ac270840d136b3c845e449a581f62d4407f810116422cf401a80471bfd265e3c48e4316fa0c8415b8fb2875709bc1a482548603099c07d80970b021614024826312e228740348bb5174637fc0f382f587c62d9a133c5db0bc6099c17c8a1d05e9099e5838bbf060201f406881b707561c443a7800b0b0216141338b8f132e2cf408080fd06962d44590825504de09ac5da878916f9265e5838bbf060203ec04b8047132e2d446ff80ff006a2c824cbc047177e19442ed86e7045e265c1d4884a932f060c1d1885b87522882180c5810b0a0b4416d8300875716042c280b321ae0b44180c267171d0ac606980df160508be18083ab10b60ac4117839d14920e2c54b485b86020e6c2f1865906dd0ac61d58301074a0ac4180839b10b62692158c3010736176c2f18581056238d4178830324c10ac615886590c960cea443c3a7073a26d2117d003132e0eac180839b0562178c32c857f0b0a0dbc54889f7074a28b4443824b045e2922443c5db0bc6196432591710676498417848858ca2192c35b86b902da172a1d5c88714f222141d58a2706060e3c4f54887910a221c31a8885200627ac180839b0bb6178c50e83ab144e0be44aa8fa323862bda443c88706020ac41e88bba910f0ac4328864b0b6a1bb435b48858bb6160415883010b0a0e6c2f183ab144e0bc4131807300de22145cf83d922f1221615883010b02176c1cd85e30756289c178858504c601cc03783d707b642721d5c885110e0c041cd85e30cb2346c1d58377030626b2180ca530602175432586cd1481294e3768301148329e41c88954943b16042c2828104c5211e42380490bb6178c1df8ed1108f196442349e3a4321aea4e8c0e709ad273e01a85850b06022c082802891cb07d408a48c58b021614142826286030c04462900313c523168e7919c90bb2cd45a485a5167d0c0632582b10cb20cec2bf858506020184123900311890c0632c885d0bc60c041ba88e50d8e2a4a472c6590bc6217418083750b02192c158833b1c6a176c4cb8a2d152e400c930909305e60bc40f683ca860323941808997a416400c91643018562196454785e3060228b41b78183079d0c061588659151e192c19e81051d06022c2c0833b1c6a176c2f182f305f249841809003152e26641df89d11f0e135c1028a5320a22d7a472c2b10cb2192c19e903307220e3c49b8a85124121762c0858505a2099c42e83c9171a094c520837f06f62b4c8018a1c845f0d541178b7a90bb40d42c0858505a2099c158885d17162e341e781e707be2d7a42eca5905a20ac42c0885d04a623940c183cf139e265c5d9820506922d9459d81631d91296616882b10b02296442e825311ca40d40c183cf22822e8431882d5160929662c0858505a2099c5c482b107ba2e2a529cb63034a42b48198b1e948302c41298a2c947f01d403b83608afb110472542b1856215f4725458f82de0d8403785968afb163c158857d0ca2192c22586ed0d6928d651a8bd493af275c5b448e78afe160c84f458f8afe160c158909f056215fc2c1858f11af110420046fd8dfa10fc21e8be08dfb3eec5f7458f8b1e160453b458f856225c42be857f0b063ee4473858f20aa28d22c7c9710afa163c6e382b10afe160c72584050862010c4b8857d096e164c4eb815d0ae6038428888d70df928de2bf858320a928d65f385a5172528360b78e5e93af2d7c2d28b7291cf0ac42bf8583080a163c5bf802f0afa2f7421f89711b8e0ac425b897117220104725807108922f542cb8b6902ba15cc0708ed8918f231c5fd458f8ca2196432582b111ce112c2c090a30512144c790858f0b0a15fc123900312e215f45fd8b9d17be169453b48e791ce163e14486b10b0a15fc1239003207e41f411582b107e625c42be85db0baa16041af89d7146a163c4758ad314f22b3c5068449088218fc7dc83031482094c5c985671731163e2f486610b1e3d6a51ad0030cae192c29884d90c79275e2c2857f0512091c8018a3e930710e421f8bcc92e316042c28f4c8c7b18f44c189990a6a263a31ec63d156e150c567463d8a7a14dc55e42b18afa1944325863d0d6a178c32c85d50dda25c40b5907d05620d841468e43058e0dd453342b192e241f451a80350dda18f415885810b0a0d741318ab9246228dc4758ad314f229641298a4113320c0c1c689d6946f178c2ea838f13ae0b34532925c946b12dc4b8816b0dda178c32c8fdf24b125c6376863d0562195c32c857f0c96136c4b88341146a294c51b8b7d16420ca47b14a378b1228da529cad10716296a51bcb8309762c6251acabd0716294a4b8c6570c7a192c26d86ed056215f42bf85810b0a38d481f82890642091c56486391f620c0c8458971157629ac51b8a9904a628d45c9497195722b345c28b2107f225c41c88aa2970b0abc84081af12e22e3c5e68bcb008209c40ac908492e3195c32584db0afe25c2566cae915de12ec56b4ac98dda16142bf8289048e40fc1af80370afa176c2f186590baa18fc16580f1118a2a4c03c8375010a433a55cc57f147f472456848e78afa3c5231ec57d0bb61754358863d089e18ea31ec1730562) (ReplayFast.packedGroup 6 0x27e31c8bd2801b00343a18117005a195c32c85850b0625c45c78041015e027c5d1826d04ce2d9c0aa83db177e0bc416882d5160e011417f80bf00660394041802911ca031205fc2ff04ce25c45c7809f174609b40208983005a2ba405f8dbc85ff027c5d18971171e00b4020800d0e8602bc136826716ce05545e583db177e0bc416a8b0705a207cc79a847109322f343588bd285e3260c37d871105fe0abc05f8ae91f462c1c8a2918516a1099e2cb809f174625c45c78267177e0b4c2ed85e305e200343a180af1dc2019402e80ed01ce2ba458380bf00fa02740cb8b51207a2c1c5e585db0bc22f3c24681df08ee268a133c267060203b40d78ae8860305bc4b88b8f013e2e8c136800d0e8602bc0208983005a46341078b5103d607b459e8b07029a3de4869426782de027c5d1800d0e8625c45c780af1dc2099c57480ed17462e3c5e585db0bc2178c10781ed160e0bcc5e7848d05aa11dc4954267817e0274852807d16a22c1c12bc1e701ce38da05fc57f0b0a0abc1598fcb16f9027e04f8a0d16cd027e05f8b0704ae2ba403e800d0e8625c45c780af0082260c5e58ee1005a055413381a316fa027c13586fb0e7a1c441a081c706022efa1a0c0b5092a0832180c1b709e606ec59e8f4116a1095e2c2857f1f622df41468971171e00343a18719022e19643258341065242d41578e23010a2d4407f8199023605343ce8b3c824303fc18040bf801a1d0c4b88b8f015e1c64022812116fa02fc5b3815504ae00cc0418e8301f60ca40d2811a84af25c45c7800d0e8602bc0908b7d0dfe2ba2090c045051a0034770857f0b0a00dc81f82471f620c841578ae9035e3f9c852814d16a242fc59e40bf81d20a34006874312e22e3c057898316fa08741358121061a3eb45df80bf04ad1bfe15b90b4817f00b40f281e9017e2d4459e80ff029a0d2c7ea425782de3b22090cb8f16fa09ac10e816f051a0abc7698230815f2f2c2bf858501c6035c06e8ba3160e2ba47d8874f16fa0abc85a400d92e21c9408b802d171e010412b8b3d029a27dc52c86f7001a2f2c06e86ff15d100360068b8f04ae2cf40a689f7005a01043928a590dee033c07e812105a2033c392876d089e110c2288bcd17922f4486684e70b4a06dc057841722a62c1a006cb8f04ae2cf40a689f7005a01043928a590dee033c08b8a5315d21bfc0068bca8dff19642bf858501c603845d18b67051a3ec40b78e3e801b1c9412b8a59167a2e3c3a6876d0242113c2218451179a2f245e884e71af61694006841482432e3c12b8b3d029a27dc01680410e4a296437b80fd0ca219642c0864b14422f3482f8f2117920484866834b036e2efc2798ba301be1bfa510cb8f04ae2cf40a689f7005a01043928a590dee29240b980fd029a1e9c09c81b706962efc2798a211745296659e85810b0610ac4c189b50d662f442198bc90846109424284e1179e2c1c0ed87a6936b10ac32886590b02192c4da8bcc94a72e3c12b8b3d029a27dc020802d14b2294a4dac43120be26d252cc70f019e1bdc4c180eb01ea2c1c5b381c1248d260e4c18bca94a7095c59e814d01fa1c9452981b7179e071437f4a53826e29263af8bce9443037c10b8b66930710ec84586b31799095e2ed85d51442260c12b863e93072f4c5c78a21174609b40b28041005a1abc5e8898314921bdc06780df01aa2d9c58381e9042d29260aa8b8716cd28865e98165171e010401686af14422f443588271179a056437b8a490c722f2a524c0e101ba035c5b38ae9160e07a471c4a4181c208324fbc27104ae2f423afc4e10b02160c27284e9179a258c5e444f3836e13cc58380e905ca3fa45a881b90dff38dc5b344f383b62f3a191c04104e21bda12bc6af17a502565908a1d171e19642c0864b06a602541d5825316fa0cfc193894884ab09541a986510c961eb435d42558c6a2f4a04ac09502b6057c5b387ad17990256191809509e609bc020857f0b0a09547d88fcd15d20c840158e6284ab01045be908d043a3cea04ac4f304aa00d413780410bc2178c2bf858506920d1459e8bbf008e040c7c38e8313ee06dc0fa81f1012a2d9c5838b511f62056c12b904b211a3de2279cbd30c6a18e4845425781a603645838ae903ea0b9404180cf018909563af8b6706a60eac12a8349167a2c845be821d0c96055c840826f008219441918bd314421bbc37f82570c6a2f442d28bc909e6111435d44f38b02160c21284f309c22f345e78569223528864c1863517a1260e21589830866265e2798bc88ebf0d4c1d58255068a2efc1a48b3d01e641b21d5c6590c960cf47e642559642055c1378b7d043a0c9c12a86ff0ebe0d6a191c26f019e265c5be821d13d62e8c1ef832316ce1bfc1d58255167a0d140b1906b177d27ae06f80d507ae2d9c58388ef977e07b410943238e821d7c4cb8b7d009a09bc1ef8b6713d62c1c0688ae90646388c00e89f706b60c8419388ef164127de1a48345167a2efc0b181eb02850c8e15783231f6527ae1ef8b67019e27ac1e88bbe93d7195c0f682e50f923d0c7064997932e26961ee8ba2932f0d4c32c857f0b0a192c7d88fcd15d20cf41ef83d101a22d9c5df8b0702d207b4764474f8106388a180c1550235099e93082af0352027212ccb0701a2025c01e81b70016099c4d281f103ce2cf45e78b6701fa))) (q (ReplayFast.packedGroup 6 0x160c82a8b6a85eb10240c180ad0bb61784248848b05ea0004204857f0b0640242c089770bb617544eb8a1d0c7d0bd6000818305ea178420485db015a1244245903506021ebc328865709f60d3c2064301898e0c045f944c78cae15fc2c1864b080a100422584d8881b12644b9434180be08620c1d03506821034000857f0b06060c8b28400830702b400085db0bc2160451b848d1cc2060c159c2b317ca11d45ed418380021ebc2c08e610cae194427d834f093228dc55384c7000200e445586ed04262ab40c1837f14fd131e5f48bf90ace2fc224ccb470932138c2728b3e89332f5c2748b42869f058c1a7440d8682000458b83db035e2b721edc57f0b0602147b680a686b7011c085828a86830004082834109a240c2180c5e1020a0d0426880ad0bb616042468e6105660c021a0d13300ea04a2180d2190cae19442c08e6109f615fc2c2858317d62f642718aab080201dc2268bf50b4a098c5cb42f58bc2195c73742b388ee11e45ea42598e56027212ac73502f9092e3288657008e012c28041178696213205fc1031d05002e1b1834b129d000e1908ff88003178432b8527179e00045908003001640d48758bcd0ad22d9c04fc1692291002e5e7800300162f3408b8001164200d432886570cb2192c6e4914715d208c458380bf00ee01840378073207a08445b381c909421034238809e846301144e7411789c2138c04a8bc8817f2f3c2c08583017e44d4553842908f22f2205fc0ad179e000459080350bb61784238848f0886025482f8edb16ce0724206809f8f36157a04ac5810b061a12006ca0f01362a6a005c0011642194432b86590c9602fa001c6510cae19643258dc9012a2d9c08b8bcb179e00045908035020a43ac5e6815d001600343c7870d0e46000c02390bf1d062c1c03d90d880072f3c0018001164204143288657167a13fc04f9062812b045c5e58bcf00022c8432885db0bc2195c2c0858302d2084c10c81b700e2039c81b8b07091a2d4423b8423012a2f242828b3d09d22a9a08bcbcb179e000459086510cae19643258567179a02fe8758dc8813f232c4e2828b139e0964574409597962f3c0008b21006a176c2f08047217e078c583848d08ee26f2006cbcb179e0004590843b0a1e1d7c00581031679002e5e78001164200d42ed85e10b02160c270875f09c62cf45e4804722fa10a48dc8e82800700045908035038a072459e8b07008e42fa000c00d176a002c5d182f500162e8c0068bb5012a000457480ed00162e8c0068bb502ae16042c28213036e079c0f581ed16a22cf45838bcf01fe1d7c09b872904321c4c039826321a62e3a000c0030002065c0d18b5116ce027c057c1e70425027e006800b17462ed404ac3d7177d002e0068bb504aa000c00081a516cd000e0068bb5022e09e413a8ba307562df2000c003179600345da815700022cf407e834102361c740058747015d002e07e803f179600345da8157005a16042c187170e3a1c8c759842b211610bc5e4842509c204e41a488c5171d00060018bcb001a2ed40ab8117005a011c04f80bf0ec21c741ed8001160e00f437b874304962df41938ee302362d4407d800b04620a2c57482b3174602541ad428b8b0a160c0198a948497000c5e583db005a027c0068bb502ae0004583803d0dee3b8405f871d008e045c2ed857f0baa16142c180370756092c190811b01f6001407f802916a20214574809d055e0a2c31f424b801a045c1d58ba3007a2ed40ab802d0afe16141a1824b171e0abc3434001817e1c74023800d176a055c0008b7d006e42fc5a880ff064a046a000c0bf0e3a0c045d1800317960f6c04f8047001a2ed40ab802d064e3b8c08d8b510002002c85f86f700661d0c57482b304610c06023800d176a055c08b83ab16fa0c9c771811b16a203ec18090be87b700345da80e301c22e8c12a8b66817f000c5e58747017e02be07180d7015e2e8c5838b8f067b0a0411bc2e30f6902fe01680031796027c0068bb502ae3acc0208b8f001a2ed42bf80bf06862df419387e8817f045c32c85810c9638d419f409f885610ec21789971799000e0068bb502ae045c01686590c9602fc19e8b5101fe000c190833f02360eac38e8ba3013e2c1c01e80d51d660f8c5b380f5043205c40b189b4813f003408b86590c96000c19f83ab17462ed41f183d711de2d9a001c00d176a000c5b3809f20c1000e0068bb504aa12645be833d16a203fc0068bb502ae0d0408d871d0e122e8c0018ae905660f6a001d15d174612645be833d16a203fc0068bb502ae0d0408d871d0e8e1c6405f8581055e08dc7d98fef171e000c4a484c7118a2f42263c00d176a055c01685b713d61bda24cc00d176a045c1d589a487b701fc06d809c868300341928bb4867b00345da857f0b0a0d045b380f5067a0c841938b7d098e092219ec00d022e1964325833d067e451c5da83db012a24e21edcb7d15d2178c2ea8ba305920acc485433d86822d9c8a38ae907b600345da80bf02ae00b42bf85810b0a0cf482d824b06862f441578b8f1fce010437b89490b6e251a19ec00d0cb2045c325833c87b700345da80db04aa2e8a1a0c00d07be2ed205fc27d04f22f4431b8ba2801b02fc5d1800d07c22d9a006cb8700190c0603381ef02850bfe1728fe885e318dc31c8f1484cf400c2a440bf801a) (q (ReplayFast.packedGroup 6 0x16142bf8fb11702014c2c48be703060cf45c980450066020c74180cf0cae178c32c8b5506ea04540c980bf00162f0205fc28f0066194432b85810b060b940ab91091c8205b427f404f81c210040008585000615fc7d88b8100a616245f38183067a2e4c10e80450066020c74180fb009a013c06786510bc619643a087470e3a02fc5a08d4f080a0d245e08bb705ca1abc7f480c90f820dd47e440bf806602fa029c0e10b0a000c2bf8fb108022e040c1833d17260874022803301063a0c07d804d00a62f0411987410e8e1c742028b41017f0d6c05f9089164a0ca408d4405809a013c067834b1a9d08ce10e804f04660abc71140538006014c14680e10b0a15fc7d884011702060c19e8b93043a011401980831d0603ec026804f019e195c32c82e506463eb47f480c502ae2d0408a82af036e39441198be5088a1d045f0872309ca04da029c40101c2014a06fc04d00a2037a200c00301a6424431c8b1287b712141e3c5810b0619ea191c1f505ca031206fc0df026d0ac61f38410846f1d4409a40df8e521dc4208400381be0384158823721222e9a000c00111ce000a130c4331d65014e1ef8bb6800700042bf8583201213cc191800317de09c44b88b9480070c8c279840506460f6c138840109e6000451b800304c22e4c2b9805284c325c4279405384c2014c02782690afe161458d907315c2371c59a81a3207e091c19082af1fce1c1439d8b4d041a07040e18b0105fe2e32130c053009e09a42bf858512e22c6c5708dc7207e091c19082af20e6068c7f3873b041a25c41ea8b8d036e178c32c85810b0a09847a08375169a0f1c0dd82e516010f6e200832300a6013c13484f3000228dc37e80030bc615fc2ea858520f62cac1ed903f048e0c8415781a508fe2bd41658fe70e761e4410681b707aa2f14263901f09c2143a263cb4916b6070458882ff81d20bfa23fc4f3064610161ed857f0b0a3ec44b8907288030c8c279907d07b725c46e34323800240c42bf8583210600042bf85830b6e0c8c5938003216613cc2af819f000228dc5f080e10dfa14045ab840107b62bba200c3230006000451b86fd21662c9c5f080e109e6157c0cf802d0dee1c645f78bd708fe1cf426381a30c5635141068b4301f606dc79f4323898e13cc0008a370dfa157c001857f0b0610142be8323033e057425b83530d0a3b62191d031000228dc37e84f30abe160c2bf8405096e13442be8323080201d4038819f000605741ed8fdb014e007403d8511005a140437d902716a62bf438884e109ce435459781b7028914460ae8b23162a2be413d85110e210c8e0cf800302ba000451b8323164a00b4813468783224402342c02d005e00ac24d8ad6833f25c40cf45118f261442191c001146e0c8c5ea4501831e14022bec001146e000c06781832056421a2afc57d0001140607f90b0898f000c0008a3717d9126e56f907d15c90c8e2718be485eb064c17a40bf808e02fa17ac1ad16b109ee0dd9122846f037c06c8ae2833f010c0208b908307038485e41578bb6178424490768007000413d800105ea060c57f857f0b06402451b8b73046e2d7413b802f008a00e42c0858516d610f40ab921916da067c5b0868501c60c8c3a291571662040c741808324a63d345af80031f650c8e071878709360c8c5b7449b8afe160c8414323a4322db42b6849b08d23f6c56e419f82ae4864328864b0d76055c02285830b0a00e45b5819f01ba2b74041802902062cc490c8b6d0afe420c5b7856d067a03a432886570b020a34728844116d2275c28084e71581067e11b8b5d067a2d7c10e80e902ae48645b6823116e62dac21e8277005e011401c85e30cb216142c1819f15ba020c01480fb02062cc40a98fd506962d94172907706ea1bac7e4419f96be010490c8b6d16e62dac21e8b5d04ee00bc2bf858306463acc3ca819f16c6101425b84d1229e15b45b74323a4322db40af8b63033f0a34728844113ae2d2c2bf85810b0610142688b6f08d2067c4b6415796e62dac21e8b171fb62b7406e855f0646055c0ac8b6324822db2191c23716ba0cf45af821d00822dcc13b802f007215fc2c186f70e320c8c5a585b71fad0c8e19e8b5f01d201142c28583011642fc0148b3101f63f541a582ff16c908de1918237098d1a16328864b0a0e1aea11bc2370ca2192c4f14323846e194432587af0d7508de5b98a3716d615fc2c28289207e41f41238321162e239c5b681591fb600b4157843d0bc6175456e82cb01ba06bc7f38323046e2d7a17ac00111ce0bd22d5c6570cb207a40f2811485eb0004725844d1e29060e0c1800105ea16042388e610565122e0a685aa86032bac23c8af285eb28dc00041838002060c17a8300869f176c2f0848c860315fc2c188d716d10bd6000827b8afe160c2c984008307060c0568001007219442ed85e10baa192c20482f506020d3c51b848b04f648643fb86bb0c7e164c3d2427b869e28dc5f384330bc210242ed80ad0916178c2c0827b1782157c50e8a3517260be416d8a308abf176c2ea863e84f72c942f085db015a122c2c0858504f6098451a897684f72f9c01e80ad174e428413d855f11ce2f840ac8685081a42c45a080fb03d63cfa342c57f0b0616de25b84048abf15fc2c1909f09e7194432586ba881b05348f9434f8afe160c80443018afe) (ReplayFast.packedGroup 6 0x7fa0bcc0350026005401b83bf02f232da193c301064600e401a90cb0f8a380c19380178022019c032801700d201ac71984250652055c23d833d867a23242aa8820867b15342ad88228653004434186d31d720ca430288b08653004434186c51f261b5c75c8827073622441529166864f0c8c149824d0d1a160400886830f961d6c65b830f07520d32191c66d007200d486587cf0de61f14701801110f63a0443b887d0a9a129c26e84db1b1214c428384910aee1fb48d98207102d0c06180875510750c06180837b10ce3c14445430187261fe217cc755107d051625384da802305140088035007219b425384dd0a8e403c92b42f1806a00e433984a70a8e1372008c68b0cda004401a8039094e0f1426e85470fba0e44414421783aa073466b421198f2074462d420f894e13720c1c37f244900463458f8d1e5a00e401a868b0cda129c26d86b10022004c0db818d006a005401b8dc902f30ce418f4145842e1a2c1e2868b002600440c1817900ce01943fc881f040a083c34580350066004c10886e905f20512108c81f0c32019c01a803300263ab40a2c8bb028a21e40998f1e82f31a2c30c806700d605e428e8ead0dd20be20bcc1790ffe1a2c10886e9023619a43e088050d6a1fcc3fa85b50bd508463ff83c50fba0824033806504220be43fd85090a9e35a20bcc0670d1601ac17882f90a3a05e217cc3c50026004490181839f1a06320bcc2f10d160f147c6806700ca084401a8033002600440c681790a6e082c681818305f2152465242f9832e12ec61a4179806a2234411820502f2060c68142f180ce019430c868b078a084401a803900d201ac37486690dc23ab428e86b906c217ec178820b1ab10bc644683811079085e10b9257101a0e4c43942338cd63d9210bc2330dda085c4744259806a00cc01c8c31035e328a119c23311d217ec422806700ca00cc40688a111b2086404d820b187508ce10e8315112d087633791e6842f0e4440641839a0a12ec64b417f80fa034412c924682af055c454854d1159055e2a88557119104e637686ca823719c42d04115809201142f285dd05f1037e220922281b705fc18e918681831304267865c817f1a0c4a740838cde24ec334805387162592027c01b024d002e00580cf0bc2195c3f3404da0064572005c04d01b6013c029905f012a020c5d28b3701b62ea427380d11606194432b86590c96002c06d80d11606000c5b080cf00020fcc32b864b09b62c7451c897d032e02645a783fb03ca11c4797408380a6013c1784053809e013406d80d101ba000c067800107e6195c32c864b16d62d045858ba717c20cf45c98083176e0d24029816909b62c941d5833f09762e041938a4280a72f845a086510bb6195c2f18659042e07b40f28be509fe1b9c0298bc081070cf45c98be1168219442ed86570bc619640b78875042e2f040f2834b17ca13fc373805386ee139452f83a3045d013e026804f01ba000c5b580db0f5a2e9a027c0cf1e12013a028c00107e61624918904906922cca027c04d01b603440018aff16c20f6c0018637067a275c5b98b69008a2cc422780cf00020fcc32886570afe16045b8850509d22b1c46690651d9a0a1c1d5816d1d9d0136027804d15d62b640018add0ca2195c2c0858300a613fc02884450846020c56a80d50f5a2b8a041c04b00062b7432885db0bc619642c2858303da07942d580c101862b9c1bb86e700523b0c117405395e619442ed85e10cb216042c1864b012a10a47908aed091a3a8c03b844503da1ed45778ae715c213942b3834b14d901460018add02d2033c10c404f809a2bac0018add019e194432b804f1e6e13fa027c6510cb216043258e9d1e41013656c800107ce013c56b80fd15e613a40299035009a2b540ed847901bd0136274800107ce000c56e804d00a2033c3188f2f08e2037c20881dd0eb22b9c39682eb02722b841a48e3715c9014e274800107ce10240018add0ca2195c32c864b036e037c180899315a9013e56c808300020f9c56c804f15da035c56a823115b60404579847303a2037a027c0cf009e2b5406a8ae315e618dc57a8ad5006a102400086510bb6178432b857f08f214142478aa91156162424d83530c722212027c6510cae1964325800b84623722001c0510002036406980030016421c56a8637067a2bd457083db15d60f9c2d2804f15b2014c56d8101037202fc20a86f920c502fe1ed8aeb010713a4579405380020f6c57583e704622b5c57981c509d2444c3d3404f81b2002c00190870c6e2bd40698ad5067a2b841ed8aeb0b4a014c02290bf009d014e000857f0b0200dc02988dc809f002c06c800301a62b5419e8ae1210e18dc57a83db15d6169402280010ca2195c2f186590afe160456d804f006a05841ba80b106c62b9c0fa90ef09f62bcc76781bf050e2734029c58915bd013e06c800b0006034c56a9087019e2b6c56b818f067a2b8431b8af50bc619643258375009e00740298ae703ea3cfc57983ab0676425c0df88f080a716041b181bd016223d42d280c1078e2baa027c33d15c218dc57a80450b020c8c5738363037a1fbc05888f51d0616940a0809515d5002e00180e1019e10040c1804501060cf45c9804f00a6002c19183d51781014e2c2857f1f622e048198b25216a0abc8a6400b81c210045a080030002))))) (q (q (q (ReplayFast.packedGroup 6 0xa2416245a381fa423a11bc0f1233102ce0a9850f1dda00da003c101222d001613685a30e2202cc0028007046d1b960b684cd22090f0e1e186e48f230a1c04945bd8d1a16f433586b68f1f110c242913c8f0f127c82e47658b8a18ea3b0c68b0d711d7e2e28f828afb02140c643b9877215f22fcc5f9053e46941219196802300447674755802242fa3a8c011108d172e00885ca8e9f0044763474d802237ca3a3c0111ced1d060088eaa8e7b00447a7472b80222422382c0111c51116600884588dff00448cf46fd8022389a367c01122ed1b2e00890128d8b00448e542a780220a9a343c0111d091a1600889288cf7004489f4673802244ea338c0111d99191600886448c63004481e462b80223d52300c0111ea517de0088ea88bd7004471045e980223dba2dbc0111e390fbe00883ee8b5700443d245a1802237da2cec0111d0d12a600884a8842b004410a459b8022391a014c011005101e600880788afb094c2be458b8c1a474218ec011063a0c6c14f84588afb180473a86da8aef00442278ec48adb054409a44ef8d1e13ba009c43b00250f1e1e38fea8abf0c547c545578bea484a17dd21905f5151e1d488868a5b039c43a44418a9a11021c9c0ff07250bf607582fc856310b41584121831e0482288c0d3228913760689246898f19bc67b44af8cde3d7a255c64b0c9a1924267812a893719bc7fd44938cde45ea23fc5d70a59110629a8f4a884b0afc8a6425988ce0962193c1db029a03f4274832720dd004e2b38012866f0e4419b441f8d1e3e5a20aca611dd110362f18376880b30dc6b084671aa91006025804709f90fee0e381c318c90f8e02580451ac631e423a8d5c87b715b46b143c78022184471a868d0b7e40e47358e4f0cde166a1d9c16d09920be40b684aa872b042c80d8f4287270664847433f8cde0cfa1c0c18f1dc50d8e04081bf22590cf6772850e835700442fb40a381b206ac05140c182da0304249433b837204da19bc38b06530e3c48543278e261dc405a800908210c8e0b587648603072410642fd890a031a17dc4cd02da112c28e869f223e04ac25783fe85e312943478ed6852b15448fd428f8d321a942d6425981b21a1a119c16d0982124a0bcc01123c23fc208dc68f0cda401a08cc65b0c9e149c2eb86ce812719bc19d406b80d635441eb8d4080d70f8c91d406981d60cda032c1f11e81016e0178fa0806f054c09b4035802201e4766828f0d6d00ce00880f701263b3435b401382b213940ed850f1dda1e9a008d13900660044009889680673c14032401180ca19bc01a80371c3a402c44a8011006600dc1bd82c510810046008900b002623a42fa805a80230044928405ba0161bac02d406787863af2032d00b00ca21c400988730dd6016c2fa823280cb402c009838b11d21bac02d85f50fa100e662082b71af100560cb8d0c8027004c01c83ad002a0a5430382fd00ca478c3ec875705ba402c126829311c2094c441406580261a0c441867f0d06005415780110be61bb47758880802b004c80588410b3a17d417d90ab002a0a7c44a4015a01600e43038013002200d400a803700d20ed41bc88710672097c441835305261a0c8c088e0807300e433780130022216401a80371c3a213c1bd88310dda17ea01cc011002621640bc801100ca01ac03480670fc6212400988590236215c01a803902321bb465a83f910a105e6178885282af1a040ab4013802609640bc825900ce0194034806b072909660098f051069004e01a803704b219bc70e82590bea004c33786c7006a00dc01c91e70672196c02d86b109b60dfc445425986fe17d4855829f0716218a10ec60b1e55055e2a686d28027004c33184b70022212c1d68069002a097c01c8ef1052621fc44085e90f623a3a009c01300220dfc1c7884f10620a7c2fa90aa80271b543ea86f10cce0e2c432866f006a00dc1bf8e1d111100463aa80130022055c18a838d06f61fba0abc21d0021004e009884107221f82009c11b107e004c033806510721f8441e821907f2082c12c40118026055c00887551066019c0328035007220e43f0883d04320fe408c820b194505e61c5883280230e1c1c788710cd21bb40ab80130022019c034836110be0ea40bc886d1d1a1f643d583010b6a162c4324301802612dc033806b0d6e1af417cc68f0a3905e634685bf1e05055e0ab8869023605e44388233871e20ca0abc38702ad05e601b80390465004e18082f10026055c1c78178841f0934149417980723bc446f415780723bc417c4017807e1032009c013006a00e4180866d041e005c2988f5b05e2220a00bc01702ae14c47ad82f111a5055e01c80350cda083a00bc011007200d4865866d02ae005c3ed86f302f20bc43368011006a00e425384dd1b12136c29884910a0e227c40485771c16081c45a91b3105105e601a80391eb614c41074017802200e401a90cb002e055e2a68157094e0bc47078a29119d030e3308f22802f224c008401380221f147018327002621e444988bd0aa215342aa88a51176207c22d84ad1c0e061c20f888b11820ecc74640138f8a380c01c803521960c8c00b868d0b0200440338013028e0d4c194833d007200d486580670026051c0bc80c28653004401c87c51c0600dc3cb834719ea336c2df858919f5030e01c8035219600440ab80c3209a) (q (ReplayFast.packedGroup 6 0x36c46c5814d068e00122a0c543137215044e147e787ba34f2234c5830b0217842ed8df4880b101423487e6834321440d08ca50326326a0d0c1ad0342325a428c1b3034a214218fd0e7063e089c163487990f2342c66c81d11ae522260758f4290f321e40dc81bf19f9064687f8d6f18a2064468948878a922216253852e910707240e28c669103219469a40e3836606b465440d781ae038c63f487f8e9207e243ed01923bd21c666c8d7303b631ea23dcefd08f621c464e487b8352069460745438a8a150c4db48799986071468a446988d211946184877834631020d5c31b0051069e0378748832b069c0d58cb9032a327243ad0e3121e0e3c4b245a58b4a36ca1eccd3507b2364a439c03911d9069e0d5818f034e344a0d5c1ab1a1521c60d18c2a8b4b35f42d28da090db3ebc1c689d8800b0354002434986960d246dd434599e633741a28cea90d30f446ce48678c32032a3e4c2e50f911fd63fa8d3507be364a41fc841107d00d607780348c27184c6d945bd8b7a38d2280c5011955170e2e1807890cb32ac0c78d0c904712bc411485390ca06b44294865985a06d4697486390c606940d48c0690c730b40d78c9e909b0544426485f834206d46104841832606b442042639c6a098c19f485986fa0e441c689f48937126c7264857866e247c1c3894a8937126c19c4853835230fa425d097085e212a428c1991a0d213e72683390cb20b0a426c3490009212e2c08b7116c62da45988b5f13ae13a41a48a6e909305b47ef4847862e0cfa2fec043007e333a16ac5fd05aa476464b484586fa0e444d948418352309a41fcc37033a341a41ecc1d0346324a41dc38b11e120e65b781a1169520d616288330b290b362ea85e3059920ce2ea85e3059516560b681090b2a0302418c5d71eed20a62e991f6904f20a44138c05036a3292414c1a9034a06b46054827836606bc61b482382da3cca050c00113ae2bfc5b58b6901422b72410d0f303fd207e2a389ab074626b2161c2c3225112a601484a907e1205e6b18c7308f2356a280c1550a01201670b8fe3100920366948d3103ba331a404c001058a2b8c5d5837116f11fe63fc8c728387072462c40598372070c0e28d10801300c437d870708d643840048058900b161432e47b588ca2a7a367c56b0ae636a22d7c7b50b5d1b1636786c484b3343462082591b3d1ffe02480788ff71fec3ff80dd01ae2ff23ffcc3301a231ca3fdc0d901c2034c5ff47f999a2076c6b147f7808a039403c444d8ae2369a11ac44d07d208d23fac3e107ba35023f9c1c9038232523cbc1c1183d0986021826085d70bac7f54017807e00b400b86ef096e1c8c28e84e10f4d1c563d38fa50b311c16192848a88eb11d48918715056107ae0f58f86865f19bc197865c8d9f09c413e8d1e8d8b34941378d3e85030b8c140825e8bfb06a460142d583320674602400585aa001223dc191031e303a0ddc211037606e40df8c64864f11e4193421188f606ec108447b98d232f40ed8d08885f10bc4d3820b11e110be104820512890f162178473064d0d462fe809c861f0c3c1a88c5108ca312a1a8c46708d23772187cddb189a11ac6f34039987a00e200ac0151881046618a86cf12ca1bb418a86cf12ca257c4a787f1078a0c5c32d86550c9e255c75889670f2e1f5c3ed878d0de61fcc08c8e6d0a62256c23d895d061e25642a88e0b1bb2141c362430f862a1fc4343894f062e196c32a830f1ce21c140588351124d11ee4a789670d06153427585751bb210244ac847b07911fce4af88f504260f2c79346cf862a257c32d8315062e0f144a7913912ce1e5c3ea86f106321b3c1c78f5b121e1d7c4b047978d0639f43cb916b124e153447a87f312b91b3e3f885310d9d1fce8ca89670fe215444ac87051c190f1618a87f5129e1fcc32a83a50752249c1e289668feb1fcc32a87f5078a0e741cf89248feb0e741d189548fe71fcc1d0839d11e51fce18a88f5074e253a1f5c32d1c85088e6b781b5187506ae6b7819b195105be0b780f5035500460228010816f112c34f86ab0446197405b83ea8fdf12942f582270cb902ce080843b01651be607884490941142e0ae850a8827139c8ac86f921b5028621683e708ea0284209870b8eb21c2a286c4e701fa143210bc1710a3906ee0dd82168fdb326468081a318491fa66a58caf031e343a131c22504c50ec61d889548fcf354c2358c32880701d40938402832f065c0c88ca08fc706bc0d48ca68fc3432c06f82f089b3136461781af194113660d284d88b5f16bc6f44371856e16241b847c18d1e29123dac56b0ad2378a1a6c68306991ec62a9854f155d1ebe2f989bf1396152c4e345f3a08215542a8854d1375172613e9120880f131420344f99982070463642e985d23c642f3437194260dc43d844bd8c1e13e220ac7db0de6387a1b8c371097a282a1b8c9ff0f6a14cc3e089f106e244e450d85c90cc61f1470189e7082a45ac4ea83bf1335126e18b824686e30dc44ef838912350dc63f083150f5e28642f98e0906e2380424d47e18f8227c23eec4ad22dd1f460c385a08f830dfc3dad00b14311d3622f874c8f6328643d7c3911235135632e84d507e600023d5c06d06c1136665081a918110a0e12f8283050a1ada201d21f09b10fae1f584028f4b01fc0ce817a8f370a6c9134795851a) (ReplayFast.packedGroup 6 0x3ea409e486d86fa21b235fd0cb1cc20bc2223c4fd0d7e13fc2238ff68a7744e429d47ab80de1eaa4bdc1730a3925de2a091488a77402c29d897587120e4452e453ba01623bc4ba83890a760e4452a453b830e48841058391149614ec52649758712402c4b9c37d0722291a29dc53b08290d0602e834092db33a472f4415882a3a024a4c163028d24e624a8f7c8ecb17c43b2489f808a012c44f487d99fe064c0d48c22874b0e943018f808d930e345034685830e17dc342419190fa1b240c849298cde24a226dc65309b524a642c86b8921f05947f6485b875a216a477d00b11de243c8f7491b8caa1ae2487c115121e061c8d28751a016285208ac9dd22c2295a06dc1870ea2036c1df84b11902118422f8115005123be0c388ee921f402c8ee490b8c2a16c226ac65109a9242637e8e0c91e315242944679854a19e2477ca57234a2852474c6110606460a3f6cf0f1a69065e32a8fec831f1fb40cb8c2f031e3022473c79d03f123267ed81fc8fcf23243f346318cae194431848e5879207fa3f1c7e318720694606487790ee2b3a206c82103f908a6154831b045102263a480a7011222121bbc40d0cb60dda206c8e50cb21032472c4af1e0518c632c86311b9121366438db91b3633c46c280d581aa21323dbc5d70bba18ea35bc66f1c9a195435b44dfa0461eda0e7c8bd09bd06e60e781b91a99238627284e3199d237e45a8d0103ba32f246ec66f240923663258657249a00021cfc39f13420e744cf43778c560dda197c833065e0b1226ac64b0cb2195c26a48bba34239a22d7c8d90b5e22ea46cc5af1ad5235e1bd90a491a708848b948cf8bae177431f41cf8372073a0e6cc871a22073467848cd8c1e43dc82a48c987c20f7c6c841c7838e06f470941c79a22071c63641b98372016466081cb197d23163549114918320a48a848bd8bb2177c31f48bb9ae6159c6b248b583a2075c665473587c20f546ce41b9837a06e46784007800e1cd4868456d868e15b2456c7f318ad1e5e61c8797180121d66438cf103823532438c6871c9915662f98ac513961564558415f82a6057c66445bb82b6053c67241cf9a12073c66b4561893a127c72840df81be16ec3e14223844606a40d68c5081c7038c6b781a519710c2e2b0830a8d431a8434a865c8ac321c42b485611a9521c66e885651a910ab60a88cd2844f2a04156822701251916224844307e1168611c8092810f179c0438a8088ff17641794113a062044a201cbf717e215bc5ba43dba3ae257a147c28f08fd044e8058112861735346e9856f1bad0b8645684028227044c50a830b0b4206240c581130bea45d40148a57063638243a78f5104761d4c1708ffc861747c4089c30b022616840c38189080611fc32288b507b6228242cc35f10e1044e089863d90b221d229bd1bd012511fe29b847f0ad215ac6ef45379ace35b42b38d6087a3172c35a430b822614dc2d08187031222b414786450c72228422d85250c7a0f44257869906161f9e3f38d308c7b215c1c6853b0712276a29bc1130a6d0a3e45e828e8a8301d49194537a1c621d41c6853d13e9044e08985a11d2e061c29b840307a222d229bc8ad02263a5c2d0818722ea062c0c480291c120a7c2fa85370bba128c87683ce8a6f1f1c450863d0be60a3a089c1130806044c2fa85410bca177423090c70a6e0c0c5428557046e4544458c5bf1c69150608984b10a6f2a4c2a083c9235a14dc6a5454187460eb45158391124d14de1ea8dd11b3215cc31c8dca896b0a74014447f9bca15cc6f544039ade37b42b48df087b7116c1e8c7870be6271c2a589be879b0f341e983d11a4d0f366c683dd1a510c2e2b783e107be363a089c11311590a3e45d83db1ad1044e45885f51526100c08985f3096a0c2c23f83ef022204141478f6b1c9a14da185c4b10f8e0f341858540896b14a429584b508fd044e22d91b70c1e149c08991f8916317d439e8403804645b411e823b0a6e1f1c33684a71c76100c7ff48ad915a22c245ec5610aca158c6af48bb8ade15c46f045378306224c29e85370712294245acdeb1ada15cc1f08de50c7236b2458cd730ade37ba456c5610aca35aa454c39106fe257a0eccc7903b2335a450c62311411b2e1df86ca914b175c2ee8640907b20f466a446b9542026c50b4465800211ac2328aec914318b42f3489f8c1e123a44bc453089e190a44ac001087210b45ee48918bc218c4702430b84120ebc6a64305860a0c1c03c430986120c2c03c488d87e63bc2441c60f2356122243bca8b147644bc539487186ba01e227cc01f24110b5e80b82d71aca15946f442d78ac615c46b942d398de223467c81c119190a0e0ea8c70844b322416982d718f9005600a8caa842321dc65541c3844a0a0a0ddc1bb042213e40e281c28677040419d45a78b4e21c23d8c8f912f615544ba45a79106169a2a0c54111210c7632c831c8603034c18041bb82ee06ea3c3c5550f610f1e3078786864701241e34107820e0c8a19dc14f06750e560f783948467194c1194755808a1d52019c44f0065224e4ad895f0a6a2592448c90511fe14d447d488d838a0724631439f874a0e7c4d5488b8742492200bc14d002d0f666ce8ce1068e364a035c06b07b236720d8cc1303623242003c081000d214621983268a8715c4520400599fa32ec6e28c8f1bb2))) (q (ReplayFast.packedGroup 6 0x12643fe40fb800210d421b8be081cb42cc85c404d80020fcc3f5403581f600d4716803501f619642bf8585034e1ac43d680e50126013441986be834f00d407d87ad11cd039601a80a90425013601a84bf01f500d607d800107e619442ed86570cb217542c085850b0600d422780e5009a0acc4618849020a08c428981a70d621ab431c8093065e3e24030806f0052117425041a781f6039402688c321d6088a026c0e501f600d4026914705ea20e2026c4c90099039601a8459228e09ca01ac03501f6178407288c3109243ac3e340e5806a194432b86590c96268c6e4403581ca02a407d8659034e00d4117c5db0baa18ea0d3c6b11c99039607d86510cae16042c181a70a2a1164139835b0a0a108c1a780e50e91069e22c80fb0b02160c4b18035045e1ac481a835b034e1964726857f0b0a413c124884a845f03ec2ed8f25082608ba01ac0fb0bc21acc22986ad006a05b4136825b0a3909b632886570cb2192c773887f1b9100d607d86ad0d66176c32c85d504da116407d86ad0bb63c9411784530ca2195c32584131df6145c01a88e6882711a42f98bf8856740b4578426d81520cfc1d5864081f703ec325841281f703ec4659035046209b4279924b00020fcc328865720e20d3c3b984fb11de45f424c89c5154e2a6c15991b515fe0714587426d81f640d411888cb0b021614325907d234e12dc25d8f4d20f2267c1368dc70912011c3188f868913000421b86510cae13fc0058489012a1262136c99f0b02161407d90351c863d3446584bb06ba469c25b907d0d5e18dc13680471d4e158489a426d932e09b45d7499f81f640d411885810b0a3d3483c8001119612ec21b907d059a469c25b80310afe41c43fd899f1b8e3b640ae89a196ba2b741b88b72933f175435790211429265e00084370ca2195c2c0858309fe002c4cf910909321222465c0fb0ca2176c2f08657206a08c4819835b00c6012c77d8499091e232c82290708977265c5b64489800200c47ce815d134103ee32580fb0827084c1a0863087eb18c410940fb8bc2195c29380fb08b10a2e2a68551115503ee81a88d90ca2195c2c08583009a0d6c83884ff11de03ec2148fdb069d03ee32b865106b613fc83888d900020fcc2ed85e10afe2a9424484991f9e2afc4658ab3154e0fd414582b301f62c2c5878b0915f6104c586411f8976047a026c04d0a91268e83f90329343054c598499f808200fc59a499783522bba473c5db0baa1902139d0891696066458b426d84e609b45bb48c3a1922b740ce8b4a90ff1944325884910db469c35c40878586021a15fc2bf2019211e00d805f025121060788e888fcb31540d78bfc8d7f40bc123434b86962d8c0a88b308697053c0ad8b38868f184479c425f9fd6211c12f4345868a0d1c1a545bb8be2393a05cc5f10172415432141978cde065a13ac27d04de09d46ba453b89a2152226dc829058a20c473d824888b341d456e81af162d0d2633c862f0bcd0ab600f8019003a0a8422c42359b0e0d2467941a1918621046544191885a10dc5eb415f88b6150208dc15f0b760ab469d40e38c92136a054c1a10b1e1afc054811b032214ec0d0811b015208d407146bf8a7602a40d0811b01c608d4816887a85e33f6c43f42358f561aac3a487e481c702a429d812d01c614ec77b811b815214ec096811b10f5068e865823505e1065665881a31a99046e0d0811b0f561d2208dcfdb0a76068435f868f0152239c14886b5023619a40ca47a3899e208a0d0c7a3034202a429d90210bae39e443647a3815240a40d0434b869635fa0d0c1a1008e267a0d0c53b0152265c773812d1e1a1eb40d085490f46209a4cbc9970682267e3428972832b15240ca499b81da02224cbc0a90fe9264e8a3887a834315240d048c3834a0664685487b90f630ec0d78ca8912337646ea85671b9d21060c98c9c8fcb474c36647b98c9e129490d8e5288eb11d46d345c3a046170a349ccef190a36dc6c180d51b2d08961128d9d1afa0b6c63f44759b4231fc6cf84751a1919362ec8eee828322948ff9214815314ec0548141051a210435891c4863f1a3c29084fe828302a431a853b0d2605043d681e30c9a1dfa0a0c53b02820c7c34987a301511a4e29d80a90f7203cc3d6902f0682164c03c813f0d251ee635f82d5015246c4023862f0c4a1ee432586308f7303bc8cc46bf825a14ea0c0c1810352064c60841819826067465e40a9828214ec2568e111bf639648f6818101520c7c0f189770d1e233c35684fe863f04b441340a98bc2175c25680a9228e0c7c35088ce825b1a3c7fc87c102590506376853b0282148c35f889f1122183c0c2868f0a9219b43e085130fde07bc2f388a10fc91afe37681410302061c29d88c30d1e3e7c2a488910d7e1ee465b48c39ff21f0483441418dda0502349c4ad09fa1a4c27f41418a76230c02381411ff2381c2a4866d1d821afc2fb87b9a0020a4a349c6930f71230e3e08548827b04f4656485f830e0f2238fc71f09f904be2b3812e8c9b192432684fe8b870a6c2e182c8908304fc1b0483f907e210442f419b9a02066c65044f189e2230a4c1c5671a59170e7c78e6505dd057e0ae815e8b67170c2d9497d8a2e145403c45c38b82170a19bc33713c1216e1d1885a92e70e244b9413d9a7a068c621412f8876409a096c12f025a) (q (ReplayFast.packedGroup 6 0x3f6c60c40e592ce0e744aa404d8372039402645718bea09b22b7ca27073a28b2286c0a11c991416474835b1e323b2a27fcea71c9913ee04782668343264c0d044f7871e23b2012c02500410bd633c82f485db3b7417682e8855b03ac797400180020ab2279c0011081065e0008196869300041a444f1800213c2277c0010f451356000890e8977000479944b98002208a258c001118912be00088dc893300043504493800216a2244c001114112060008e9088d3000432f40878002021a233c00123f11196000919888bb00048e642c380020b0a22cc0010b290ba600082e8886b00043ee40b7800202da217c0010fdd08de0008236884700043d442c180020b02119c0010465030600080c0876700041d9441f8002107a209c0011fe1100e000924287fb000427743f5800249121e8c00121d90eae0008ea48123000404843718002186a1adc00109610d3e0008e96866b000419a434b800212ba19ec00109010b7e00082de866700042d6432f80020cca095c00102550c76000911e85eb000431342cd800213da15cc0011fb90ace0008e48850b000430f428380021a9a13ec0010f7d09ce0008cb682130004084426d80023472133c0010bcd096e000865c84971a3c49442319f0e068a117c5d90bbe18ea063c14b0292007403680c6845b0774664422b8c2248a20ebc3fd048d0086010802708be085207dc0fb09b1074e2fa8f570b16128a0e3c391234505d60928174838300040b58f451189069e6098cd108ce33320cfc8ad235106560ca8c75039207146304195991635a207dc0fb0fc506461d1894e812b46f4726405981520252026c1b9009a237c02c8cbe8273000434e8334824f0a1413140fb8396077c3f240e58396237a068c0d101ca075c0e581df18d1039606881c71a12074c63c40d181a203941418d0081cb06fc0e48c6a81a3071c6a640a3832a311a050c64f123502561c889a880f73f6c0dd814920ce052a028c8cd0c85013e9088492809b06fc45a403b8bea0c7201ac2b911a500ce18a874e8063057419e400b81fa070472e400981ee113c3384003908a24141bf88f480030024001805d1e120002004c0030496012c0238035034d000e000864b07e90006004804d0c7200240198659009e024c93082af0afe16147d8803500060134356807b009203940258895000200c401d804700160d2c37b871900a23b8402280a1012a43ac1398465014622742b88aec812b0004018800b06961bdc77084132151013e01a80090066000c02686ad00f60124072804b112a0004018803b008e002c1a586f70e32014402f804e80a3012c02480470cb215fc2c083ab067e425c430886b10de014442e8bbb0b462caa03dc009006603ec001809502da034475a8fdf0a3201ea07dc0090baa034409c8003012a05b47e6812704da007486240d18006025401980d100110396072827d04e22e2a072cbbb04de2e6a068c4c90cb240b4049826724c1025601980090006013435680350756425c32c833f00020fcc2bf864b128e29c4318842e80f71964726809302da3b52026c03316ea0f7c5de4033801216142c08f4d051a000c35981730d6200d4328864b00f603dc0198747009901ee00186b30d6208ba026c581118e201a004c00301ca1ac48494003806a000c92580d1012a40d400184f30c96194435c86ed0a6208c408285b5006a15fc02687fb0a9212dc8388801001208ac03d40958006492c2114009931216344c64003800640d4004907d0afe451c07d80951e2903ee357863701cb28bc5d740958c7211a407240098006002411885810b0a05ac7a69079020a41f401a80010afe3f7c25b804d059a1fec03d9057069e1abc04a407b859a00041f980350afe16142c1896b1312200c48c925f005208b415b807b15ba2bbc0ae80fa809b40cc838880280130024001907d000215fc02686af03220d3c166809581ca41ec1b8809483230024001907d006a178c32c8375059a0f6a072c2cd000215fc4d0404d8012415c2f1865906ea175432586cd000641f416689ee80130134001907d006a00041f9857f00121abc53890711311034626a8be3065d013600486af0bc619641ba86ed000641f401a80010afe013483d80950b1226441bf8960812b2e0c2b98b80809b00d48f740098006415c328864b04b605ac01a880307a1000e01a800101ca108c22e845905661abc0018b6d162e01345b78b73086e02541ad89710eaa2b745af8aff20f209c40688008812b00045b68437006a417c59880950a1a2da2001c2b30d5e108c001819105ea18e441941918d5e15fc1f086391011000e22c80e508461174159835b20be02540c8819f00061abc000803107e6194432b857f0b021614325918f09120a244028fb106423d3483986f70e32100c21a856f07c22ea221ac0350b0210d44c544898bc6175431c82c6880700045f58b291fa62d12159c45908062364159446987c2202222eceb508b3402c46c8548886b0004018819f03223ee425c8ed8884741c446c8035065d104e00090a5216e2d521a7d0c315b90cbe000857f151a25fa17ac00107e617542c282891f110ace01a800107e62cb44bf419183220002139c3df177109b616685e30cb239141ba863c81f703ec01a800100621bdc76c8ee117c2440c577425b8bb617540778640849325741bf8986834f) (ReplayFast.packedGroup 6 0xc60038d35036e3a9c27082cd07fa36c46d08dab0ad210c40184057800e02aa02ac16b005e0d82020ccab110203fc0be4037800e064c69a4015829e3f12003cdb103c6338401781b7006e36ac0b880571a1a04040038c7f008a039c00881ed0e8e01e46d38d9d1b42112c2748d9f21e21dbc3ac87990e5a01042b687a7016636ba003c0571a1a00dc6d5817103c63384017805509c213a46d0804b088a1d1c3908217019e03d44778da70ac6152c6d780070992005202ac0ad00ae00dc6d581b700aa113c225844508e901560f18ce100ae343408080371b5605c401781b700aa01e43908e2d019e31046d384771f821d2c3888daf0e4e04dc3d38151016732ac6c9831d1fb1015602b81e319c2343408081b7009601746d0847901661ca402a85971b2502ce389877121fa448c1588c411b4e05646cf4057806e36ac02b8da7016632ac8758daf0ac623ba059c1e518fe015c6d3847701ae079c6ce80371b5605c40f18ce1005e06dc0a680fd078a368402584450e8e1c8462090fd0e221c6c39381370ada13846c98e2b0f5612dc888405783ce36740f28c7f006e36ac0b881e319c200bc07a844f0ffe01e46be82ef05b6045a01bc1e319c206dc27280371a1a079463f805702d232ac3d380130e52369c38980b30bc23102059c1b721fa11c42a040578b260d0401b8d0d03c633842728153007e00bc08e805704321cc48b4809f019e310425b8da7005604ba01bc1e319c213940db80b31b4e078c6708101006e1c9438c80f50b2e027c6c98393195502ce27285670165015e02b81e703c633842728153036e04740f483d902761cb43b3809f0b22143a0f4c11d0f1235e413b826b1b6635f4024816f1b4e159c477411d83ce36740f28c7f03c633842728507005e32ac07e80131b4e03d408e80790ffe10046be82ef05b62152017c02f205e02ae1ef8d348087010c13482611d6636cc218842d1b56367c2e3840680ab078c6708151036e04dc2748db0808306dc8938da108e636c2017c1b71b2640bc69a805503d202ac6d08da701c20a4408f82891af200bc037807700e6166c6be804104d207ac6d785ff089a44640a7815d02aa33846d58cab02060bec2558d9f0c26167c3da41eb84d201bc3a48d0d03d6053c0ae815519c236ac85d8caa83d7038401780410dde1c3413d85e68157364c8178d3503d2369c070829100aa047c1448d79005e01bc03b80730b3635f40208269036e07ac75986f70e7e1d0c1f387491a1a02ac88384d1096e1402055cdb31af2367c8aa82af01550f9e6d785ff0a8509562b58db083d7053c0ae815519c236ac4178caa83d3015403b90451b2601540ac81b7205e34d423882890522184c08f806f1b6609a43079053226219047d18d0d18fe3f04388877b0b71056637c860f09e5047e6d9843d087210cc6d38d9f1b421be41f4805080ab40bc08f80551b61047e62081a91a6901566c9902f1a6a310406c82891af200bc037807700e6166c6be8041052236cc13481b703d236ac02a84390866367c6d083e9205e34d403b90df0c6101560db82691b260a446d9806f00ee01cc2cd8d7d00820a246bc802f205e34d462080d903d236ac0ac80550dee446477085651b5e047c68681f121d6338400b8caa823f310401c90a680ab34d402a814f02ba05546708dab195601940fa810305f636c468687ed1d4e3f9463f8d9f09c236842d2811f08f21c2c20b41e982ba10fc2b4911882b340bc39a8d34823f310403f80d921c242ec6d7411d995610ac2278449088636ac6cf923f1b4205641f3847909c610443b68719023a047c19080a883c7058c109821903d632ac0f18d0d01fe36c407680f5002a07a46d341eb84aa364c0f5886884ab095484d8ff9065a107a12ac103129107a60db81e918fe035c040847704aa02d2320c0d901a631047d18c7e8c77042c0f18f688c6336bc2da85ff037e189e47788fe8c3f06fc47f461b98fe3f6c62045ff835a36ba0dfc1bf19c207146d842eb84ee09c46bc82eb1af906fe0db8db1037e34340858f3f0bf7080c3fa45f3829e05546708f871955179e7ed8c7e8bc742bc78c835b1f45178603a85db9e36457482280018bea00022eac565060116d62b28db08b6315cc6e145ad8ad615a46df45a9879e162c17943b592a626644c389790772265215fc0ef057d0ec61da83b08b4738d410f8e670b610f060ce88d70f490e8e15c8e5a87131a3c3e083351e1906f661c8c29037a311a118c68f0cda0d9415c823106fb3cfc8de4179878205e455b83a312fe0e4455a417982f223bc4e0417992fe06dc368817906fa2a0c1c4838d149e4704504417982f225fc1c48a4e82f305e41e0ca09071a25fa0bcc37d150629a418a83c1156e464c4e091a502ee19bc45f897f040a0784559868f02f10df61be897e8b2b1a3c209458d895a1d34702450386fa27b227dc96909f60e344fd44fb92d245841c88a9c894b079c8d243a38dd240a21bccf5909f603321b2c68f0cda129412d4297924e163449286ed0b2a24dc4978927074615342a8892d125612b470a8e0d126605dc2ff836506f20a5c2fd89228747249c2ca89370a060f241d18dd88b2b1f4c49386e90b1b0dfc49a458985de15ba2c2c32d0b07130c234456f9a3615ba2c0c62504cd15be42d856e896b0a8425a457f809a3d2406841b998be)))) (q (q (ReplayFast.packedGroup 6 0x238a024c0492016202a040c495102d012689c880f1006012c0248045008e0d0404087df0aaa169c1048cd71a46357410e8f9f100e1ff46b884e70d5a0652040c341008a011c0fc837f030e1fc203fc5ed246a3f8203ec11103560632035c62f04cd016e2b5898280af19bc33d825a80ab007c33d88590b41010e2478045095100f60c1803d12e62592020c6490b2900f64b9838b06fe24ea01bc5ed0c0a1b0429c85511e461f343e287cf0ef21e0470186f308de11f474d85790da605fc16c86470de900c62fa8303242e087c163402f875e298a016c2090799005e016801711de00c44a2804f005d00c6376902923d100be00b8627130a1bb401786e1131e156c7578950805f23bc376802f23fa19d479483ce805f1bb481491ea802f19a437684ad0d1e3e6400b402d8dda257c1bd90291231005e48c83db070e0d2c4a24015840a002a009c6910571003e1d184f51ee9002e80589c9072223fa003c00b1a6a001c109400b8016369c00b8007037e00b2005c00b002e06fc00388f68017003c6d580131a1a18c48758cab089e00bc62080d90056001c2f981bf0406002c63f8045011603ac17e8db11b4201ac67080fd09d2418c394804300f205cc3fa400b8406002c67080150fe9002e0178c4100fa003c6d580131a1a18c48758cab01b2005c00385f3037e03f4005803109c204dc24587251dc20e1c04e4031889e080c4bd87f4801700bc620807d001e36ac0098d0d0c6243ac65585310922036400b81bf17622eb425b84c50016166438a83511b3e1c5c2f784630e1a02d426e854b0ba248e2017c017002634340df8007228e369c016c25511fd005e0098d0d001e36ac01e85fe8027003c6d5820302ee00dc00987ed10ca13b41d9801d219d004e01784b70bf600546708101007e003c6d58173002600c400385f3037e1acc6d9811f002e25ec27081370e52016c6bc82890fee086c63f4017801e225c6d54015801e36ac0038056802700bc25b800f1b56001c620801502da3e1c67080171b2600b4009851c805b003c6d5842b089e114c6d385c91b65005e003800f1b5600547c38ce11882010403b842b089e114c2228da71b66448413b82711af2168c6be4015802e310403f8177001e36ac00385f3037e32ac07f806b19c20054020842b089e11146d38da104b2448438387030e4e1c34397813521aa05ec0168c7e8083003c6d5802f096e004c4bd401580d6338465580ff002e367c620807f005600c401780070be606fc6c98015221a0fdc02a803f01fe1c6c39386fb02420d5c09a40158e0e0104393801480d7003c6d58203000e1fd402bc1670d56100a00bc037005e12dc0078dab037e080c00387f5002e152471780b680831c1c38d83550241004e08080070be606fc2708013026d00de0178007037e36bc2ff88ff0a6623da018c00701c203640698da71882178c63f402f800e06fc01785ff11fe00bc2da8dae805f003c6d5802f037e001c2648179041623ea009c0130e4900be1018177110232ac07f8d430e2e1cbc017807f0102186a017c1bf02f900b61ac839d1b26367417586b31b65005e162887280273b8438080d90781003e0038db1001e13842728ce122fa32ac0d280071b6215a430f400f9b6215a40df800711fe06fc6d88569000e2714283800f19c20e241018cab110208447ed914718fe004c6d3400f800e3e1c01b4007805a001c69a88ef0906001c0078c7f005e00440b681731b2601ac655800f18fe001c0f988811b621e3c00b8ce1036e36842748704802f003c63f80071a6a07d439a400f800e34d40078d0d002e33840f88734802f36c40038d35001e3434016863121d632ac01880d3005e06dc020817300ae1aac359869f1b6621446d0912b1b3e10e400b827704e235e46be821f1c2e14841974057885611141938da08083001c3fa402d9b62001c0168d34807b43ac01b4031801e34340038d35006200de0d28caa806336c40038d350bfe43ac016cdab0ad223ba007c0ad000e05dc0fc800f213600dc0078177000e34d40699005096e36c40818161000e34d40db84c909a236ac6cf81470ad210dc270850a801f05dc0038d351956220407f800f06c636c2007c00f19c232ac0038d3502aa05dc440802f23760c843ce87f4801f32ac07f80071a6a05540168177110200c404080d3007a02b40db813103ee0e6c02087390e761cfc38687230e5e1c6405a833b002a05ec30486890626003c14c83930eb9010665580ff000e34d40aa81771102020406981b7041a010402ac73302f9003e2708471049e0944759800f0856102c1f284211b4101060038d35195605540bb8881036e1c6c3938d4323760cec00a84b70a120c841aa84e11b56364c0b98a3f0a3900c6003803102ee02b40fc4031800e34d4288870d0e7200c47538db109c201046c9810700aa36ac0ae856903260c0202ac103095643748af825a80831c3439c80071a6a056c0208dab217636bc2ff85d48083001c69a870d0e72056c388879302ee15a4180850f0fda10ac21d85db1b4d00c60038177110234d42888cab02aa1c4438d91bb064200c4017879d1b260e046bc85bd068500c60038d350a221c3c380808102ee06dc0208d7d000e34d4288870f0e021c443a2808101a606dc01b80571b26015419683210cde0cc46bc8fb300623384080837b02f5) (q (ReplayFast.packedGroup 6 0x2a0c4ce0909f101260248d491d7e35320aad01d0316062417f81548317095c0c4d01d0316062470491750051095e134901d0316098412b90c51839098680e80af02b20982134ccdf02b20f841098cd484c30b4c03e4257835202bc66a4155a03a337c1f083dd19aa095c673413788521152096c33710ad00de8058037129501fe336860f08b61a3c70383650a2604b43e087e1066617c42e28267012204dc1be4037806e0dfc49d834f065100de01b900b129500de1308943127e44e44a686c3127a115c2f6807f002e251c29c857b0cc2030c01b87cd0f8a1f3c1c185d10f02380c379893b052e15e40aa407f8bda44e44a6860500fe1a3c77880170a260fcc2a885390b0e48bc20487750efa4052130c93f2272253400b8e810fb21f543bc86f1127a17b429c80c3245e22344a3407fa016250403f8ef3127d01fe00b894b127a01fc1f983f91de2251a0ccc9af033107960f2821284b3032c307827c849712cc1f841c38016092c00a40558c9e070a018c6110061009e013805480ff14fc03f40e180c6038212ac27f0b45094611984ee849f08cc25c42358bea0f420aec66d02b9082628c851b00bd078e1a28234835f31240d78cb28027050c009814883af121c17481e306790756294900503a3194c15941b98412005a0d2c99b22d1054e22490550cee0ffa06ec3311e8d033e01381d6811b03c402f401580163e1c1098015007f00fc04681c5039206e2046c8751fb6311a01fcd4d199630bc0ed8fdb18e100561098f870332041400580170056005401f81a521d608146a6808d1a92076c0a984e518e2022c0c6852103a2446c06780dd01323cbc6a3848509fa13ea0e8c26903a234dc26983eb0f1212c412d8e09221e345a0e8c27904de382440682811a410736171914a834b005c1098097188900566658015002d066600581a50332084c06841998016066400b8fdb031e3dc474e8163223a3da20d2c213009906667c3804d09ae039c0e6819903aa074462f419998d6076c65f41938332064c0d28c988497092c1dd83b71479092e51283bd14e9092623d8016843f0ebc1d38a74843701b42bf4211840a0f3200bc0171152084200bc017142a086c14b8611042217d408891da843708448ed86272272086c4af831505a206dc00b8f951429086e1bf8210842f002c105807c842b061c05a415582aa01f2108c01713190836805824880673a7c019420386060a6c8fa41f7840207ec07380c881370d9c04d41f5823216520f6c49f029d03860c580e083371fa46fe819a833334040cc8ca08097012c69d8d390ace34f2055c179015507ae18a81e98cde16520b7c64d02de44920f1c5df0bb203ac13e41d385ae23ba03ec8f32016241489c890703a627cc03e41d383a6240c89c890703c623e42a8800a83c744e44838e1511fa153400541d3a016241403e87c51c0644e448389311d1901f641d84f70d8e000c47b85f91202030c0054019803201f202bc01900ad015600c8054837f00642c641ab803212d2012c0190049065600c81d280430064010417f803221c2004c019001105f600c824a82df00640b7417b803216ca0bcc01912f905ae00c868482bb00641bb415b803224220acc0190fa1055600c86ca82a300642b0414f80322162089c0190225053600c8304828f0064184413b803212a209bc019085d00ee00c803a826b00642bb41318032172a019c019006504be00c874c823f0064167411d80321d0208bc0190e79044600c84a2820f0064395410380321bfa080c0190df903fe00c868681fb006433d40e1803219ca06cc0190e61035e00c855e81a7006431540b78032180205ac0190bed02ae00c85ea813b00642f4409b803216da040c01907dd01e600c85aa80c700642ce406180320852014c0190051017e00c807880bb1b3c6d1405b8d9e3692025c5ad0b623702024c0491ba615cc6e640498ad22a1a023c2730a910116698805b1a5500661a0801880370304726401980920064022801b0a8a14f444e404580960114307845b091d006e00d806100ba3e7c023405d80ba018c00d84a10092027402f820b07c5017e030804b043a006c0558049103a22cc05481871d7202043ea40478516027200dc06101560064024805d008a011c1698523113e02dc00d91470112211c0cf805f115e229c10384411f3e22aa02fc049034a0f8a00dc0490036017c02e8045008e018c05a879702521344250809b03520f8a04dc05d00c612840248045008e22bc44d8207013631e46ab84970ff102de2aa855d115d02d63f180488103006402486f107323d6c1c2888f0ebe20da030d13911b6012402f806100ba018c05a882d040e02ac45180190a7a012c022804705a6148c44f88b90942020205ad1390156061c44c8049070a0062059c1c518e102ae89c805f00ba018403180b5015602cc41640ab816a011402381bb0032206405580490a8a206a055c019009202dc00c8049055e02ac40986d50faa1bc41cb8f5b104a20543af8810816f0e6440840b5808a011c0fc409d91de002a00cd139009202d40238341008a402c41581bb003600640c688d50416012c47585551aba0e3410e8f9f108623441a7809c816b402c89c80450682011c0fc918910be02ac1df863c8167011402381ba815b181c16e83dd069902ae14d83030c223c4204ec8b7081e) (ReplayFast.packedGroup 6 0x9a6805891e84b7402c4a94259a016261a129d00b12c9091e80589808437402c4ca4211a01625e20fed00b12dd06f680589988333402c2a44183a01629f20b2d00b140504b6805899c8243402c4c840cba0164882029c6eb0d621eac01e80cb00a61d2408140cb947e1eac79e8625051a0d2403c81650206117c22d85230a4a1c7c0894053a016014c35788c1025901d68058856807b402c01e4053a01618b43118053007a09b4096405380a6116c3d584a080a71a6437586b10886161c35886a50d3201c403a8449201612ec10c814503f9004e068804d036e014c065866f009e004c348861700da219c37340cba01603440db8fdb019606f40298f7f064201347c382d5111635346888cb102421c7438490a7055e18f2065c053036e01340658e07009d032e06580d1036e3f6c0268f8705aa040c1088198819703440db8fdb009a3e1c16a80cb06e646847bd86171eb1032e06881b7048e060c30c821b0195060e37386910305091e30b8183841a153c00b405381a206dc7ed804d1f0e0b5480580370306215c7d38052842306dc108423982d20a2a0eac66f03a908ce068857d01f5082e805890d13d1075e0dd80d10dba12ba0a6d00b029a2b3c2a78aca829b402c2aa855b15850476805863c80bb0c54298805d20863eaa02ec31504e61a341b291a500ba0f3c08e405d91de2a24805805d052e0ed41c7814d122e248448e8939122501761c6805d029b13ec4fc89d3140227941dc8a0480bb05341c8805c829b402c10583911422105450f405da0161b2202dc06d00e20e6c2b78611029a481a022c04500b615a402e415183ae0bb20a0c151028108862c082ca842f0c5c24942118aa61ec2104c7870ab1081628f812e83d711a472641738d1e05ca0e9cdd51bb215a46a8402f8a8e207c1d0802e8373153c7cd41978626094c3018e7282fb0e341c3803680cb01940dc8216803b008c00e833300c105ee6718d37038a36e20b9c587083612b4703818500ad05461a983df079905061e683d51b1904e60368e24826b184431f91510b7609a2091c4c9046623c207bc5c100ea01c430a890b02f6106412e802880b7016c69840f18a420d2a069c32d0b06469a067c46706d602e6291826680371a5c358801a813b3a4c6884077832e13fa034c1410a5d0196102821680a318743148266806b002401a83150c86014434d86b3003501460f58009006a0c5481286432272044c023869d0fe900d6004805100ca01a401a822f1cae01dc2c588ef052243ac16b407780ca002401a87b7204a0c54159857100ee08242d78a1480ef002401a822f1cae0194034866f060e01dc35a868b1fe901de1838009006a08bc72b806500d2014418a80c121d61a2c0e983ce806b0194028812500120c5409885c5060e00d472b9139079e0a4434d80c0806b0c5406980350962024a034c009062a0dd405b85df045e12c43b28035012501960288315001201941ba85df045e1d9401a8139012501960288065204a19bc42491a7005a07f2032c3150cde1a3c1b2825b013a08cc43640518fa60c5471e800900a201941ba4051862a38f400480511cae01962ef8765006901460048051062a393403282ff0b5e01a402880090b5e0c5471e81b72326189c15f887a80a3014418a8e4d0cde12b4037c69f04b50146037831505fe38f4004805105ae0c5472690250d3e011a037c3151c9a00242d788ef0b5e019417f80698b4e002a028c4bd030e156400b84250fc5009e78c80eb07560962008c08b05fa13f2004c0090cde004403a806d06be00b4013817d0c661dfa016c6eb0ec1009e004801106be131c0b48125201607f2008c011004e0d7400485cd0d7a1bac18a8ff700ee01bc15984a1005a40447ae402d898e0dac04f816b005a0f341088216805b005c016807c804f1734004835d0d7a01dc0378027062a0dd4031848880230c54337859500120c5489c801101ee19e417a8e5706ea02bc2918112802344e40048315002205ac72a8f5d0226451c12b80690662402c0048315008e152434e869901c6449406784491cae014405c858b14f501a6004913902260c547ae914704ae407c8058e3d02a20ab429084690b4e09da008d13900120c542638093002203d407880eb0226095c0b5900b00d214ec77840699c9e091c11085a91c11004618a84c72272002402f81310892110c35e816b1caa3d7408981051fbe08e4291848880130c5433780690246393471e817300120a24008869f0d661ac412d91250646395c2c582f30dbe0f3a091c31502da04d409142398bca0aac154813a826b0acc09a412385020c5434f80930d2e0c8c347869b0d16048c0b68069089e449490a8375020a162c1e782f301160ab417e801104721474372804285030c540604123862a3d5c72b917f01821a7c34d869701260a048924069830e38b48c9844f062a46941ba8eb70bbe179415582b902da030417c8123099a457c09d806903f10ae67268e3d00120a2412386b121f10ace1468790852316bc477428b82da044a140c0f720190646076846481cb03941d4819084fb0bbc112829684f7247c29c891084ef071c03e40258696009402b42718f961f5c2e7426f8cde1aec346826284d70cdc12b897284d3174c23f42619c12136a12bc29f231507f62a48112833f46a43f98c53038a067a0c5c1fd01a2))) (q (ReplayFast.packedGroup 6 0xaa41118f190911002e4e88f871fb60604041808b020a06340088c13035a30748758c1b0ad2002c0e58c1905fe0272008cfdb1f0e06040458105031a020c0d481b519aa43ac291852119a60044721878907d6469c0128cc509a21a2c15b802b19a2069c2b389fd1ec20bfc12b402b8116063444482ad05fa121c8bf80431f7e08a2008c1a91f0e3f6c0c081b519aa43ac669808b020a148c015818d0106046c0568889055a0bf41598011054a11c42fe8ccf11c2333421884fb05620a1404c876b00f21bba056c181035206d466a808319a243ac66985670016022c082818d063e02b47a18ea1009e0532056c0e9013b095c3a84083983e06a466b40799fb6060404181cd00f21b1413a81a9182d020e69981a9182a09e460b40798116063479882ff22960a1c22d818905ce45fc0418244802742bc0098e6901d202b2009d0af00f2004c1cf809d00f901e6857914b015900160f18005144e1534511406f84121eba01cc21302e201bc35880390d3e14542c780790dc60d740a780d701b2039c08e85c3058a15bc7f58331035e09f201cc171016602c434f86b10d6635dc03c80b7007201bc2cb84bf00fe047407385c30ade06ba05bc69f0d621acc037902f030e0572059ce2b043102c6358806f1d31026e1398e2a80df1ac42cb858f0cde05c4038821303ce02c418a806f06ea194c05b809b0a3902c610980b101da03cc07a852d023a20a4418848d0d66163c07980ed023a0b14195882900e219bc29683c90d3e485c12a832f07da13c421040b181da03cc1e1811d10523c92056c0b102820f4c0594007815a001c058814101860b1402783d3017e30b2061c28901b902fe68c82b704d102b61ea80b0800f02c40a083d3000e21f442980ad10c502c605881410167007400340b187c234a461782b50162013c0a080b304d2048c03f40b39a5230bc15a80b1009e09a47ab807e81633544617814109b231140ce8d01015b469c2c28e4281231794906408385820b0c12b406780ba4012032d14b04ad013e041804f07160e4401b877706fe04647b085f50b160442027c39106fe0e2c041803702320e3c027806502b201f410980670122245a033c751071e0e4449084e10d02044c283827b08d901961c7839101060e2c01b837f0232013c4908067122a024448b805d041605dc0c3807d00ca0782048c391071600dc1bf811903d1019e1c78391071600dc1bf81190cde019c2ca891680cf1d441c7839101060e2c01b837f0232013c490844102d60192027c66f0d16019c21a834b00fa013c1058917094e04cc08189150a42055429a875081070e4403fc0910dd601fc14b811d0bea0c0c14d82c7010638d42ab40838bea2a1430880b280ff039403f8299010606f412d86830daa0c4c3ec87d70eae1d6c0cb80ad041e086a048c11d2272024414b807f076217d41bf8299037a096c30386830daa1f643eb87570eb63bfc0cb821a8123184408e85f511d208dc542408386fe01fe00b807f2272259a03fc08300fe2562041c25312ae17b405f85390c0a154436987d90faa1de4378922f01860fcc778896080ff024404180b1041a07d403f40b182ce1f147018091094e02fc368854d02ae3ae436b860701620a5c149821d04ba1074445815b00f9059e12989570a723ba4061866512c200dc3af811c817f0244041867d0d0219fc10680b10a2616fc04640918122256c0b3820d0a9a02fc1298663051a09c43c684eb08121e8470c84910aea3d9c4ac4167817e059c3e28e030332384414a895882cf256c1298667012104de166852a825719bc00741238f2a098208fc6110bea23a411b8202816708dc2df822a8123060c1c88956811b1aec00e86b480ef3a9c726807702ce46f2029c4a51ead00e684c80391c561a5c26484c1200a149c097923c8073014c264909901da03d426684cf01e60234128830f106a116401c85031221023684c869b01e603d432140539c564262019d0eb0245008e8a182c50f3e46bc90784510119007e0ed80b2803b1bac00f80530d321ac400e8113095a04bc293401d80a6008c00f86990d4a1ac4102801d06b6024401983c90ade047c09580491e3618e4023832b058904ae2b783c9002e064c0bb88a90555047e1ad85f505420004244822120ee0124042818a80670c54019409180a60d7c2c281288047014c34c8023094e0d2c08e40238332008a035c49d03d9008e35886a50d32014c00f86eb023e008c72c8112804745d40358023051e04aa011c6230c5a024401180568257209c00b411f8d62007c8ae80f7851e1d42035c1090256008e2568112803f084c00f805306be1abc2cb8e5f01ea22f200fc06b003e14ac0c3811d00d6045c34c805306be0d747e88273042d007e375845b12ee007c35788ce803f014c34c806b22ea045c00f80570a4a047c22d85dd0bae1a941af835d1fa2104c26a827300461ac435780790c7204dc07b8c7703ee044481d406b8d32014c0b5820500d60b3c197859701da0b1408e406b8c4a01aa167c69900a6081429082cc8247402c091427ba01609ea023d00b008d09ae805826a859b402c44342bfa0160ed20e3d00b038d016680580588573402c4ba42b3a01614ea001d00b00050abe80583368557402c43b4291a01623c2146d00b11250a2e80588448503402c5194277a016480a136d00b1d15) (q (ReplayFast.packedGroup 6 0x2294467921d0d5e16fc093405da27200ac00c80a9234a01741e488c880d344e40158019015246942ee8611059a01a2030c02b003202a48d2830300c101a6019856f0792066a030d139005600cc81d856f032500ae011802b1f0a0472015c0a90031008e01985d90bbe00ac011845d05a9017601983c90ade063a011c5e50bbe15c401e802b00660b5415d82bd109e13cc1af8069004500ae2f2802b053a0a84030402b80660064054808100ba0474263800900550206506896d0f5a393419c87bd237901a6357915080bb19340b78e2d0a1900ce0198018809b1a8c0404033813602a4019832d013219bc0268dc909860cd2026c0990ca60664054803322721a3c02e86991d4e02ac02683c91c3601a2019c0330ca614bc23082910152383407f913901360264337859500ba3a9c05581f905e20324032ca85023900ce05480ff2272026c04c80330cde06fc6e482051d4e130c0268065226d02ae0fc804d01760f2204dc1691cbe027c054866f0132026c102809d914a1a54467409b910a07442974029803a00a432140998132425404c8e591d4e46c400c4099803220fc0ea80a8800b0bbc1128004812f15bc1e481d2811f02dc09e408391de070a040c697021213b203fc0b3033d01a6065806880f7137c35681ce80f3004c00c817f015100be009802f0796025c7ed84d880e3012408e835b0add019600e804f020e061c0288ff70521013e08e835b079100de018884c802f313c0e581dd0139004e0279139037a01e4001808100fe01e4001804f227206f4032812100e20964340855b002e26c43eb87db0ed21d6c39b8083048e096c188807b002600da041c017009e37e40fe4071895a1a3c03f834b00e1019603f804f00ca09a433580830b2a0c540be4083809e44e40de80790006005c2aa8ef10be201fc032826904b21a04041845b08460a5c3dd824d00ea0a4c00487c31ecd020e0279139037a096400b8ef104221e2c36d821d0fb2086c3c087b303f902061dd825a80f301fc027825b009e44e40de8071062a410c14b83ad01320a040328269002e08442a886d90fb21d5c77c824d074a0a4c10d4071806e013c032838704d1019603f804f227206f41a78211002e154403880650d1e47b410a804680e3013c89c81bd069e084412c8e810fae1d6c038877701b600dc14b825b057e083c77a4071802e013c89c81bd069e08442a8806584da084c6b9800f00310166147802705ed011601a8074803f17d414d811f060623a4282815106464872008c01f0021009e0af8266804318b40134019826e008400c84ad2336006413b802108b608c200cc2130032116c00180450206031c01e80d103ae0f2a022c21308b617742eb8003009a06ec7ed87c906f2040c7c8811c804311840108059007a03f40224059816a0116109845b00b20114001801903761a5c04d8f12808b01643e08276803300640228059820604ac01e404590f2000a00cc00310f200640878291021a01647c3800300ca0d9402240658b5e092202cc45b1e32016200ccf8708b6052c72d801904ed016600185411caa06ec0a18541000639540dd814904ee04341b2401f80b2007c62f81c9199500c601885670d25018e2b7884d0062159c34984c5052601e425e8426806333b46c08c831b2a03546da4011815a21d2007c0310dd617d414f821300223e1c00e8481098e003c03280630a4608f418d916d02260d0c347858705261d8c78b80710106458c627801680cb0044085800f053e01442b8837d0b160dba008c2130dd6019434b86b10d46093c00885150a2e104c0a383690281004614f84c70006120411a8f35015600441b483f480cb084c01886eb0bea0a7c8e28113003a02e431287e6806300c47ed8a8500c900c63758003010200c454280b080630a7c0188e568103023c2aa82b9009e06f2018c3690dd60f3c2c5830306b600c48a3915101021262008c011033e02cc01b40b782f6072c11640b383660b4a058c29f1cae44e41e740ab836e01bc05580ad87f60762055c1b700de21d2026c04d03f6000a04bc003046603ec0858097007d02760d8883c80fb1ee40cc4059803e072c0ef8c5a80571abc45e4003809e000c02c807c800701f4001802b071a04b204cc1870195023e08a8016810716543518047051d003e351800e80f70e9c0dc40298d5200a200fc1dd003d015632a805480630a8c0184075855e01d203cc45f0495019e1cd8588808b06dc03d40438d1e02aa015c777032900a634e81c0804b1a3c22340198d1e19b40d1808c802705dc033401198ba0c940cf400b909216ba003cf871fb627440058011000e013407488bb05150046008800b002603a417280c5011e0b32009cfdb00160044081811d10620b32005c0111fb6022c082818d0a461484005888905fa0acc15283f100320dbc17f800904d5002e0458105031a004487589d100163f6c0128029009200ac12b81c704d607748bf8012805743ac2d7808b020a148c0c68f31229618bc2114029811604140c68029229645fc08a40298116041404e818c804b27447ed82ff011604140c68257002243ac13587510b5e011406983dd009500464e8800b1fb620fc8ba82230116041400c8029031a062417f8257002203dc3c280c10d321f9c0e381c5080a0e340278164802327447ed883f011604148ba8029031a) (ReplayFast.packedGroup 6 0x26000400c8187000a44e40014005803200040c38212800300640028007034a001400c8007020a000409484a7227200f40449147230a03bc014800d06b60f240a040078032001408280010252129c01e866f0012002c31d80af03ca027c8178e5f043200a400385bf0d1a0232003d139000e23bc0db834700b6099401b400d813a04ba004c019000a041400081290012129c89c8007030a00f48758519022e45d43e3831700ae175c2ee82830d2e29ea005d139000e23bc00c8005020a000409484a72272001c01e800b0bae17942ee852308be04bc02c811705c20a3c34a8153047e4152005d139001644e40068065012d00360028019020a000409484a70a4e13440049139000e061401e866f003a18cc24486bb0efe1a3400684a1084e03ac09d8fc30819003601e84430c8a04ec0d582a3044d002600c8005020a00040949139000e116c7f983c721d6086447780090017013c0384009807a00640029139000e041400081291fe643ac22d83c702621274035805f0a6e090408e4005a272001400c80090c22002c006874901de461400e9182801b0194004400ba272001401e806b12ee00740d04009a272001401e80190ade0f24004806b228e25dc26c4009a2720014003803d0cde00740048595062e015408b8293001605cc03e400ba2720f242b7803d000a0d7401c86b302f213640778642801344e4002801d079215bc01e835d000e000400c90f311de224401c86b3081a190c11780e9061a12048f24005800a002400580a10c6a46f2005ce4d00790026002800f0526001c00488ef000200f4006800b002204c404a401181d6016c024400b800e0014004800b001a00640008820801b003c00c81f30019003e01e800f0b9a09fc8de833e801f00f413185bf04dd00361e48611242e0472005c03d0cde0064347877f0d7218a42df81270c3a18d400583c903e207cc04882a6801700f4337877f0d1e1ae431986350c3a16fc00081310c520064903800b03de03e4256812f010e0ce2005c03d0cde1dfc00081310b7e07fc05e8024801300140038001003218ec05781e51cbe086407a88ef036e00f472691bd0b7e049c02d8036800b0014003c2130005001601e8e4d062e045c0db803d1c9a0c5c00080190a46066428990f311de04040028007230a3f6c1ad88e4800f006400081990a2643cc0db88ef007a393418b8101000a131418c8523030a04ec28c80070f1e013c0ff4007800221ec356811d028e2302002c0190002144c8798519007a02bc0f28e2d0f5a40bc03d825f00c5000601e801900e601b41af80012262001424d8e4d0b8a46f40b8851b0332209a002c03d024a066401e835f02d205b4337802d0006001411c4001a2720004181856f207600f41af80070c4200240b8816d0d36393432d812f0019002600080070c6a006401e863722720c0c81d835f014239340b481250016020a003d139007a0d7c00491bd1c9a05a40b08006801300f40008303001238c43a9835f02e205b435b913900060c0c2b7903b007a189400c810108be003642784d8801300f41af80730cde0a4c2df868d2182097a000c5f5227201cc00082930b7e182c3cd802722a10006004851b03320004004803d00e60d7c0b682630ea6045c00140098002000c01e835f00e6006400288ef000e07bc0f883470ade025c024863300ed001e00188ef007a0d7c0368175000600640c280070ade0f240cc830a800f029c54240058d1e04fc7db4001807a0d7c0368073003218ec057817102d2079410982630ea6001401280010085001601e835f036e43d4033884d11de00c400286331fee46f40f54003800e0f2c0038019001204143c18f870022000a004c019005e001e0048007003e00640078003001a0044712806d226203ea006c009000e007c0018fdb001a005400b80210032022c290852300360eac066860f04ce18fc1b68498802b0064712839500da0a941b8915a801b006400f85d70c5200342658f411d2a46f47fb868f008e149a006c5f100323f6c0048007003e003c001801703321f8400a821f007e028c006855b08d5005600c8fdb0012000c003801f002e007404780210c5e003c00a869701e201d200ac20700462032004c007003e00640018f870012004400e8015009a148c00d8021040e2034025802387ae012200dc019229618bc16f40158032001c8ba818901c10026001821f0029001e0118019020a0f3c2c58369003e003c00380750ea2002400d828f0a42034c0678499012618bc09a4007800e008e00c836b06d2007c0118fdb05fe209c3f185230912014402381990d2e1a3c071806f01be220a011c01906d60da400f800f004600ac3f1852309123ef4023804100dd00ae8c2801880470064001882700fe021409c80a4803f007c0118044803f000c01a801900ea007c7b0803b1e6a004432a864f00323c1c7124017802e3c02011c01f079d006600c802b0bea008c01980530596283403c40538056006410980a900a640bc2c9805d0bea03640c88fdb02c618341e4820080bb006410980a90cde008c308802b0606164c1ad85f500660644164823b04863ffc02e8f09028a066408b405d805617d41818023059200641ad80e701ea487445888ce803301840158023231600ac00c805d0bea008c034826700c202a401982371fb6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24523 : (runProg 6 (evenMask 217) (s24523,get4 s24523 0) p24523).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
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
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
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
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h30 h32 h64 h78 h91 h96 h102 h109 h111 h112 h120 h124
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u94 := (R u30 Z1500 30)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s24523 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4023 u78 78) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z757 u111 111),(R Z5133 u102 102),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R Z1761 u102 102),(R Z6728 u111 111),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u53 Z2818 53)⟩,⟨⟨(R u1 Z186 1),(R Z4350 u91 91),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u68 Z1002 68),Z5537,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2007,(R Z6989 u111 111),Z2007,Z2007⟩,(R u57 Z3011 57)⟩,⟨⟨(R u1 Z398 1),(R Z4745 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1211,Z6050,Z1211,Z1211⟩,⟨Z2239,Z7298,Z2239,Z2239⟩,Z3359⟩,⟨⟨(R u109 Z638 109),(R Z4866 u78 78),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u30 Z1508 30),Z6378,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7599,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4086,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z843 65),(R Z5208 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1813,Z6764,Z1813,Z1813⟩,(R u120 Z2892 120)⟩,⟨⟨Z251,(R Z4510 u102 102),Z251,Z251⟩,⟨(R u117 Z1059 117),(R (R Z5692 u102 102) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R (R Z2078 u102 102) u112 112),Z7073,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,(R u124 Z3089 124)⟩,⟨⟨Z466,(R Z4767 u78 78),Z466,Z466⟩,⟨Z1288,Z6138,Z1288,Z1288⟩,⟨(R u109 Z2328 109),Z7414,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3420⟩,⟨⟨(R u30 Z662 30),Z4923,(R u30 Z662 30),(R u30 Z662 30)⟩,⟨(R u32 Z1556 32),Z6458,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2611,(R Z7672 u64 64),Z2611,Z2611⟩,Z3759⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4182,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z901,Z5312,Z901,Z901⟩,⟨(R u68 Z1848 68),(R Z6828 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u120 Z2909 120)⟩,⟨⟨Z322,Z4570,Z322,Z322⟩,⟨Z1115,(R Z5797 u112 112),Z1115,Z1115⟩,⟨Z2166,(R Z7185 u111 111),Z2166,Z2166⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z532,(R Z4789 u78 78),Z532,Z532⟩,⟨(R Z1339 u94 94),Z6210,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2366,(R Z7443 u64 64),Z2366,Z2366⟩,Z3488⟩,⟨⟨Z710,(R Z5014 u112 112),Z710,Z710⟩,⟨Z1594,Z6578,Z1594,Z1594⟩,⟨(R u124 Z2700 124),(R Z7720 u111 111),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4256 u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z966,(R Z5426 u91 91),Z966,Z966⟩,⟨(R u117 (R u109 Z1917 109) 117),Z6912,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u4 Z352 4),Z4702,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1160,Z5978,Z1160,Z1160⟩,⟨Z2189,(R Z7237 u64 64),Z2189,Z2189⟩,(R Z3259 u125 125)⟩,⟨⟨(R u68 Z574 68),(R Z4820 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1441 u91 91) u96 96),Z6302,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2455,Z7475,Z2455,Z2455⟩,Z3585⟩,⟨⟨Z728,Z5086,Z728,Z728⟩,⟨(R u32 (R u30 Z1620 30) 32),Z6654,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨(R u117 Z2747 117),(R Z7834 u111 111),(R u117 Z2747 117),(R u117 Z2747 117)⟩,(R Z3978 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4042 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u32 Z768 32),(R Z5150 u112 112),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1765,Z6739,Z1765,Z1765⟩,(R u53 Z2822 53)⟩,⟨⟨(R u65 Z208 65),(R Z4374 u102 102),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u68 Z1010 68),(R Z5567 u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2024 u111 111),(R Z7008 u64 64),(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u65 Z422 65),(R Z4751 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u120 Z1221 120),Z6074,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2243,(R Z7304 u111 111),Z2243,Z2243⟩,Z3376⟩,⟨⟨(R u109 Z644 109),(R (R Z4883 u78 78) u112 112),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u32 (R u30 Z1512 30) 32),Z6402,(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩,⟨Z2576,(R Z7611 u64 64),Z2576,Z2576⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4114,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z859,Z5230,Z859,Z859⟩,⟨Z1817,(R Z6776 u111 111),Z1817,Z1817⟩,(R u120 Z2896 120)⟩,⟨⟨(R (R Z279 u78 78) u102 102),Z4518,(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨(R u117 Z1067 117),Z5719,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2117 121),(R Z7081 u64 64),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u124 Z3093 124)⟩,⟨⟨(R Z488 u78 78),(R (R Z4772 u78 78) u102 102),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u30 Z1305 30),Z6154,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),Z7425,(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,Z3427⟩,⟨⟨(R u30 Z666 30),Z4950,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u32 Z1560 32),Z6474,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2639,(R Z7679 u111 111),Z2639,Z2639⟩,Z3778⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4190,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z914,Z5339,Z914,Z914⟩,⟨(R u68 Z1857 68),(R Z6855 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u121 Z2930 121)⟩,⟨⟨Z330,(R Z4594 u112 112),Z330,Z330⟩,⟨Z1125,Z5810,Z1125,Z1125⟩,⟨Z2175,Z7191,Z2175,Z2175⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z544 u91 91),(R Z4794 u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1349,Z6226,Z1349,Z1349⟩,⟨(R (R (R Z2400 u78 78) u102 102) u112 112),Z7456,(R (R (R Z2400 u78 78) u102 102) u112 112),(R (R (R Z2400 u78 78) u102 102) u112 112)⟩,Z3495⟩,⟨⟨Z714,(R Z5040 u112 112),Z714,Z714⟩,⟨(R (R Z1601 u91 91) u96 96),Z6602,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u124 Z2706 124),Z7782,(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4290,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z970,(R (R Z5466 u91 91) u112 112),Z970,Z970⟩,⟨Z1939,Z6917,Z1939,Z1939⟩,(R u124 (R u121 Z2973 121) 124)⟩,⟨⟨(R u68 Z366 68),Z4730,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1169,Z5998,Z1169,Z1169⟩,⟨Z2207,(R Z7245 u111 111),Z2207,Z2207⟩,(R u124 Z3291 124)⟩,⟨⟨(R u68 Z583 68),(R (R Z4840 u78 78) u102 102),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1485,Z6322,Z1485,Z1485⟩,⟨Z2461,(R Z7480 u111 111),Z2461,Z2461⟩,Z3641⟩,⟨⟨Z736,(R Z5100 u91 91),Z736,Z736⟩,⟨(R u65 Z1689 65),(R Z6670 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2758 53),(R (R Z7841 u64 64) u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R Z3987 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4052,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z806 u78 78) u112 112),Z5163,(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1787,Z6748,Z1787,Z1787⟩,(R u120 (R u117 Z2836 117) 120)⟩,⟨⟨(R u65 Z218 65),Z4402,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u68 Z1016 68),Z5576,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2030,Z7038,Z2030,Z2030⟩,(R u121 Z3037 121)⟩,⟨⟨(R u65 Z430 65),(R (R Z4756 u78 78) u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),Z6094,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2268 u60 60),(R Z7367 u111 111),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3385⟩,⟨⟨Z654,(R Z4892 u78 78),Z654,Z654⟩,⟨(R u32 (R u30 Z1516 30) 32),Z6422,(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩,⟨Z2598,(R Z7640 u111 111),Z2598,Z2598⟩,Z3726⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4122,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z885,Z5263,Z885,Z885⟩,⟨(R u4 Z1827 4),Z6785,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u120 Z2901 120)⟩,⟨⟨Z301,Z4534,Z301,Z301⟩,⟨(R u30 Z1087 30),(R Z5737 u112 112),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u121 Z2125 121),(R Z7142 u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u124 Z3097 124)⟩,⟨⟨Z493,(R Z4778 u78 78),Z493,Z493⟩,⟨Z1328,Z6174,Z1328,Z1328⟩,⟨Z2348,(R Z7431 u111 111),Z2348,Z2348⟩,Z3443⟩,⟨⟨Z670,Z4974,Z670,Z670⟩,⟨Z1564,(R Z6491 u64 64),Z1564,Z1564⟩,⟨Z2660,(R (R Z7686 u64 64) u111 111),Z2660,Z2660⟩,Z3789⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4206 u102 102),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z928,Z5380,Z928,Z928⟩,⟨(R u68 Z1863 68),(R Z6880 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u4 Z335 4),Z4616,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1129,Z5862,Z1129,Z1129⟩,⟨Z2180,Z7196,Z2180,Z2180⟩,Z3211⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4806 u78 78) u91 91) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1367,Z6262,Z1367,Z1367⟩,⟨Z2409,(R Z7460 u64 64),Z2409,Z2409⟩,Z3503⟩,⟨⟨Z718,Z5056,Z718,Z718⟩,⟨(R u32 (R u30 Z1607 30) 32),Z6622,(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨(R u53 Z2736 53),Z7787,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3880⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4306,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u4 Z980 4),(R Z5480 u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1977,Z6937,Z1977,Z1977⟩,(R u121 Z2977 121)⟩,⟨⟨(R u68 Z373 68),(R Z4735 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1177,Z6014,Z1177,Z1177⟩,⟨Z2223,(R Z7262 u111 111),Z2223,Z2223⟩,Z3331⟩,⟨⟨(R u68 Z590 68),(R (R Z4848 u78 78) u102 102),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z6338 u111 111),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2469,(R Z7486 u111 111),Z2469,Z2469⟩,Z3647⟩,⟨⟨Z743,Z5109,Z743,Z743⟩,⟨Z1706,(R Z6686 u64 64),Z1706,Z1706⟩,⟨(R u120 (R u117 Z2780 117) 120),(R (R Z7850 u64 64) u111 111),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,(R Z3996 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4064 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z5181,(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1794,Z6755,Z1794,Z1794⟩,(R u117 Z2847 117)⟩,⟨⟨Z243,Z4420,Z243,Z243⟩,⟨(R u53 Z1038 53),(R Z5671 u102 102),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2055 u56 56),Z7059,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u124 Z3085 124)⟩,⟨⟨Z459,(R (R Z4761 u78 78) u112 112),Z459,Z459⟩,⟨(R u121 Z1271 121),Z6114,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u124 Z2282 124),Z7399,(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3413⟩,⟨⟨(R u30 Z658 30),(R Z4903 u78 78),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u30 Z1520 30),(R Z6438 u111 111),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2605,Z7656,Z2605,Z2605⟩,Z3753⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4142 u102 102),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z892,Z5284,Z892,Z892⟩,⟨(R u4 Z1834 4),(R Z6790 u111 111),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u120 Z2905 120)⟩,⟨⟨Z310,Z4552,Z310,Z310⟩,⟨Z1103,Z5778,Z1103,Z1103⟩,⟨Z2147,(R Z7169 u64 64),Z2147,Z2147⟩,(R u124 Z3101 124)⟩,⟨⟨Z517,(R (R Z4784 u78 78) u91 91),Z517,Z517⟩,⟨(R Z1335 u94 94),Z6190,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2362,Z7438,Z2362,Z2362⟩,Z3469⟩,⟨⟨Z706,(R Z5000 u102 102),Z706,Z706⟩,⟨Z1571,Z6518,Z1571,Z1571⟩,⟨(R (R Z2692 u56 56) u60 60),(R Z7702 u111 111),(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4246,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z941,(R Z5402 u112 112),Z941,Z941⟩,⟨(R u117 Z1909 117),Z6901,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u4 Z345 4),(R Z4670 u112 112),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1143,Z5962,Z1143,Z1143⟩,⟨Z2185,(R Z7201 u64 64),Z2185,Z2185⟩,(R Z3235 u64 64)⟩,⟨⟨(R u4 Z561 4),(R Z4815 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1399 32),Z6278,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2419,(R Z7467 u64 64),Z2419,Z2419⟩,Z3550⟩,⟨⟨Z722,Z5074,Z722,Z722⟩,⟨(R u32 Z1612 32),Z6638,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u117 Z2741 117),(R (R Z7795 u64 64) u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3884⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4330 u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u4 Z987 4),(R Z5508 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1995,(R Z6943 u111 111),Z1995,Z1995⟩,(R u121 Z2981 121)⟩,⟨⟨Z384,(R Z4740 u78 78),Z384,Z384⟩,⟨Z1181,Z6030,Z1181,Z1181⟩,⟨Z2235,(R Z7287 u111 111),Z2235,Z2235⟩,Z3352⟩,⟨⟨Z602,(R Z4857 u78 78),Z602,Z602⟩,⟨(R u32 (R u30 Z1501 30) 32),Z6354,(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨(R Z2478 u64 64),(R Z7511 u64 64),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3675⟩,⟨⟨(R Z753 u111 111),(R Z5127 u102 102),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1729,(R (R Z6706 u64 64) u111 111),Z1729,Z1729⟩,(R u117 Z2786 117),(R Z4010 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4024 u78 78) u112 112),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z758,(R Z5136 u102 102),Z758,Z758⟩,⟨Z1762,Z6732,Z1762,Z1762⟩,(R u53 Z2819 53)⟩,⟨⟨(R u65 Z202 65),(R Z4362 u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u68 Z1004 68),(R Z5544 u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2009,Z7003,Z2009,Z2009⟩,(R u57 Z3012 57)⟩,⟨⟨(R u65 Z415 65),(R Z4746 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u120 Z1212 120),Z6054,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2240 u111 111),Z7299,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3372⟩,⟨⟨Z639,(R Z4867 u78 78),Z639,Z639⟩,⟨(R u30 Z1509 30),Z6382,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7600,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4094 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z845 65),(R Z5213 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1814,Z6767,Z1814,Z1814⟩,(R u120 Z2893 120)⟩,⟨⟨Z254,(R Z4512 u102 102),Z254,Z254⟩,⟨(R u117 Z1062 117),(R Z5707 u102 102),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u57 Z2086 57),Z7074,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u124 Z3090 124)⟩,⟨⟨Z476,(R Z4768 u78 78),Z476,Z476⟩,⟨(R u30 Z1299 30),Z6142,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨(R u109 Z2330 109),(R Z7420 u111 111),(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3422⟩,⟨⟨Z663,Z4926,Z663,Z663⟩,⟨(R u32 Z1557 32),Z6462,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2613,Z7673,Z2613,Z2613⟩,Z3761⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4184,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z908,(R Z5317 u91 91),Z908,Z908⟩,⟨(R u68 Z1851 68),(R Z6836 u111 111),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u120 Z2910 120)⟩,⟨⟨Z327,Z4582,Z327,Z327⟩,⟨Z1121,(R Z5800 u112 112),Z1121,Z1121⟩,⟨Z2169,(R Z7187 u64 64),Z2169,Z2169⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R Z540 u91 91),(R Z4790 u78 78),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1340 u94 94),Z6214,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2367,Z7453,Z2367,Z2367⟩,Z3489⟩,⟨⟨Z711,Z5019,Z711,Z711⟩,⟨Z1595,Z6582,Z1595,Z1595⟩,⟨(R u124 Z2701 124),(R Z7724 u111 111),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4258,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z967 u91 91),(R Z5430 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1931,Z6913,Z1931,Z1931⟩,(R u57 Z2952 57)⟩,⟨⟨(R u4 Z353 4),Z4704,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1161,Z5982,Z1161,Z1161⟩,⟨Z2194,Z7239,Z2194,Z2194⟩,(R (R Z3260 u111 111) u125 125)⟩,⟨⟨(R u68 Z577 68),(R Z4821 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u30 Z1450 30),Z6306,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2456,(R Z7476 u111 111),Z2456,Z2456⟩,Z3591⟩,⟨⟨Z732,Z5087,Z732,Z732⟩,⟨(R u32 Z1623 32),Z6658,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u117 Z2748 117),(R Z7836 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,(R Z3982 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4044 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u32 Z774 32),Z5151,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1770,Z6744,Z1770,Z1770⟩,(R u120 (R u117 Z2833 117) 120)⟩,⟨⟨(R u65 Z212 65),Z4382,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u68 Z1012 68),(R Z5570 u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2026,(R Z7028 u111 111),Z2026,Z2026⟩,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨(R u65 Z424 65),(R Z4752 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u120 Z1224 120),Z6078,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2264,(R Z7306 u64 64),Z2264,Z2264⟩,Z3380⟩,⟨⟨(R u109 Z645 109),(R (R Z4884 u78 78) u112 112),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u32 (R u30 Z1513 30) 32),Z6406,(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨Z2581,(R (R Z7631 u64 64) u111 111),Z2581,Z2581⟩,Z3712⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4116,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z864,Z5233,Z864,Z864⟩,⟨Z1818,(R Z6778 u64 64),Z1818,Z1818⟩,(R u120 Z2897 120)⟩,⟨⟨(R (R Z280 u78 78) u102 102),Z4520,(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨(R u117 Z1069 117),Z5720,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2119 121),(R Z7117 u64 64),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u124 Z3094 124)⟩,⟨⟨Z490,(R Z4773 u78 78),Z490,Z490⟩,⟨Z1316,Z6162,Z1316,Z1316⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),Z7428,(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,Z3428⟩,⟨⟨Z667,(R Z4952 u91 91),Z667,Z667⟩,⟨(R u32 Z1561 32),Z6486,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2645,(R Z7681 u64 64),Z2645,Z2645⟩,Z3780⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4194 u91 91),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z915,(R Z5361 u102 102),Z915,Z915⟩,⟨(R u68 Z1859 68),(R Z6862 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u121 Z2932 121)⟩,⟨⟨Z332,(R Z4596 u112 112),Z332,Z332⟩,⟨(R Z1126 u94 94),Z5816,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2176,Z7193,Z2176,Z2176⟩,(R Z3205 u125 125)⟩,⟨⟨(R Z545 u91 91),(R Z4797 u78 78),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1358,Z6234,Z1358,Z1358⟩,⟨Z2406,Z7457,Z2406,Z2406⟩,Z3498⟩,⟨⟨Z715,(R Z5041 u112 112),Z715,Z715⟩,⟨(R (R Z1602 u91 91) u96 96),Z6606,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u124 (R u120 Z2709 120) 124),Z7783,(R u124 (R u120 Z2709 120) 124),(R u124 (R u120 Z2709 120) 124)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4292,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u4 Z973 4),(R Z5472 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1942,Z6923,Z1942,Z1942⟩,(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨(R u68 Z367 68),Z4732,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1172,Z6002,Z1172,Z1172⟩,⟨Z2210,(R Z7247 u64 64),Z2210,Z2210⟩,(R u124 (R u120 Z3295 120) 124)⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4842 u78 78) u102 102) u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1487,Z6326,Z1487,Z1487⟩,⟨Z2463,(R Z7482 u64 64),Z2463,Z2463⟩,Z3642⟩,⟨⟨Z737,(R Z5101 u91 91),Z737,Z737⟩,⟨(R u65 Z1694 65),Z6674,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2759 53),(R Z7843 u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R Z3988 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4056,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R Z5172 u112 112),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1788,Z6749,Z1788,Z1788⟩,(R u117 Z2844 117)⟩,⟨⟨(R u65 Z219 65),Z4404,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1023,Z5579,Z1023,Z1023⟩,⟨Z2031,Z7049,Z2031,Z2031⟩,(R u121 Z3039 121)⟩,⟨⟨(R u65 Z431 65),(R Z4757 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),(R Z6098 u64 64),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u124 Z2271 124),(R Z7394 u64 64),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3386⟩,⟨⟨(R u30 Z655 30),(R Z4893 u78 78),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u30 Z1517 30),Z6426,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2600,(R Z7642 u64 64),Z2600,Z2600⟩,Z3727⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4126,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z887,Z5266,Z887,Z887⟩,⟨(R u4 Z1828 4),Z6787,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u120 Z2902 120)⟩,⟨⟨Z302,Z4536,Z302,Z302⟩,⟨Z1088,(R Z5754 u112 112),Z1088,Z1088⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z7144 u64 64),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R u124 Z3098 124)⟩,⟨⟨Z512,(R Z4779 u78 78),Z512,Z512⟩,⟨Z1329,Z6178,Z1329,Z1329⟩,⟨Z2359,Z7432,Z2359,Z2359⟩,Z3445⟩,⟨⟨(R u30 Z671 30),Z4977,(R u30 Z671 30),(R u30 Z671 30)⟩,⟨Z1566,Z6498,Z1566,Z1566⟩,⟨Z2661,(R Z7687 u64 64),Z2661,Z2661⟩,Z3795⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4214,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z935,Z5381,Z935,Z935⟩,⟨(R u68 Z1864 68),Z6884,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u4 Z339 4),(R Z4666 u112 112),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1134,Z5868,Z1134,Z1134⟩,⟨Z2181,Z7197,Z2181,Z2181⟩,(R Z3232 u64 64)⟩,⟨⟨(R u4 Z555 4),(R (R Z4811 u78 78) u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1394,Z6266,Z1394,Z1394⟩,⟨Z2410,Z7462,Z2410,Z2410⟩,Z3505⟩,⟨⟨Z719,(R Z5061 u102 102),Z719,Z719⟩,⟨(R u32 (R u30 Z1608 30) 32),(R Z6626 u64 64),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨(R u117 Z2737 117),(R Z7788 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4310,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u4 Z982 4),(R (R Z5492 u91 91) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1982,Z6940,Z1982,Z1982⟩,(R u121 Z2978 121)⟩,⟨⟨(R u68 Z377 68),(R (R Z4736 u78 78) u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1178,(R Z6018 u111 111),Z1178,Z1178⟩,⟨Z2224,(R Z7264 u64 64),Z2224,Z2224⟩,Z3337⟩,⟨⟨(R u68 Z592 68),(R Z4850 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6342,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2472,(R (R Z7487 u64 64) u111 111),Z2472,Z2472⟩,Z3651⟩,⟨⟨Z745,Z5110,Z745,Z745⟩,⟨Z1712,(R Z6690 u111 111),Z1712,Z1712⟩,(R u120 (R u117 Z2781 117) 120),(R (R Z4002 u78 78) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4076 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z811,Z5182,Z811,Z811⟩,⟨Z1802,Z6759,Z1802,Z1802⟩,(R u117 Z2848 117)⟩,⟨⟨Z248,(R Z4472 u102 102),Z248,Z248⟩,⟨(R u117 Z1053 117),(R (R Z5673 u102 102) u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z2056 u56 56),Z7064,(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u124 Z3086 124)⟩,⟨⟨Z461,(R Z4762 u78 78),Z461,Z461⟩,⟨(R u121 Z1279 121),Z6118,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u124 Z2284 124),Z7402,(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3415⟩,⟨⟨Z659,Z4915,Z659,Z659⟩,⟨Z1553,Z6442,Z1553,Z1553⟩,⟨Z2607,(R Z7657 u111 111),Z2607,Z2607⟩,Z3754⟩⟩,⟨⟨⟨Z88,Z4150,Z88,Z88⟩,⟨Z895,(R Z5296 u112 112),Z895,Z895⟩,⟨(R u4 Z1836 4),(R Z6792 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u120 Z2906 120)⟩,⟨⟨Z315,Z4554,Z315,Z315⟩,⟨Z1105,Z5782,Z1105,Z1105⟩,⟨Z2151,(R (R Z7171 u64 64) u111 111),Z2151,Z2151⟩,(R u124 Z3102 124)⟩,⟨⟨Z518,(R Z4785 u78 78),Z518,Z518⟩,⟨(R Z1336 u94 94),Z6198,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2363,Z7439,Z2363,Z2363⟩,Z3470⟩,⟨⟨Z707,Z5003,Z707,Z707⟩,⟨Z1572,Z6526,Z1572,Z1572⟩,⟨(R u120 Z2693 120),(R Z7704 u64 64),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4250,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z950,Z5407,Z950,Z950⟩,⟨(R u117 (R u109 Z1911 109) 117),Z6902,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u4 Z346 4),(R Z4672 u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1146,Z5966,Z1146,Z1146⟩,⟨Z2186,(R Z7212 u111 111),Z2186,Z2186⟩,Z3237⟩,⟨⟨(R u4 Z563 4),(R Z4816 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1418 u60 60),Z6286,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2420,Z7468,Z2420,Z2420⟩,Z3575⟩,⟨⟨Z723,(R Z5076 u102 102),Z723,Z723⟩,⟨(R u32 Z1614 32),(R Z6642 u111 111),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u117 Z2742 117),(R Z7807 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3885⟩⟩,⟨⟨⟨Z175,(R Z4334 u91 91),Z175,Z175⟩,⟨(R u4 Z989 4),(R Z5527 u102 102),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1998,(R Z6945 u64 64),Z1998,Z1998⟩,(R u121 Z2982 121)⟩,⟨⟨Z387,(R Z4741 u78 78),Z387,Z387⟩,⟨Z1182,Z6034,Z1182,Z1182⟩,⟨(R Z2236 u111 111),(R Z7290 u111 111),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3353⟩,⟨⟨Z620,(R Z4858 u78 78),Z620,Z620⟩,⟨(R u32 (R u30 Z1502 30) 32),Z6358,(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7521 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3677⟩,⟨⟨(R Z754 u111 111),(R Z5129 u102 102),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1734,(R Z6710 u64 64),Z1734,Z1734⟩,(R u117 Z2788 117),(R Z4014 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4026 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u32 Z761 32),(R Z5137 u102 102),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R Z1763 u102 102),Z6733,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u53 Z2820 53)⟩,⟨⟨(R u65 Z206 65),(R Z4366 u91 91),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u68 Z1006 68),Z5546,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2010,Z7004,Z2010,Z2010⟩,(R u57 Z3013 57)⟩,⟨⟨(R u65 Z418 65),(R Z4749 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u120 Z1215 120),Z6066,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R Z2241 u111 111),Z7302,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3373⟩,⟨⟨(R u109 Z640 109),(R (R Z4869 u78 78) u112 112),(R u109 Z640 109),(R u109 Z640 109)⟩,⟨(R u30 Z1510 30),Z6394,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7602 u111 111),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4100,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z851 65),(R (R Z5215 u91 91) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1815,Z6770,Z1815,Z1815⟩,(R u120 Z2894 120)⟩,⟨⟨(R Z275 u78 78),Z4514,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u117 Z1064 117),Z5708,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 Z2112 121),Z7078,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u124 Z3091 124)⟩,⟨⟨Z482,(R (R Z4769 u78 78) u91 91),Z482,Z482⟩,⟨(R u30 Z1300 30),Z6146,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R u109 Z2339 109),Z7421,(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3424⟩,⟨⟨(R u30 Z664 30),Z4936,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u32 Z1558 32),Z6466,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2623,(R Z7675 u111 111),Z2623,Z2623⟩,Z3762⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4186,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z911,Z5335,Z911,Z911⟩,⟨(R u68 Z1853 68),Z6852,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u120 Z2911 120)⟩,⟨⟨Z328,Z4586,Z328,Z328⟩,⟨(R Z1123 u94 94),(R Z5801 u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2173,Z7188,Z2173,Z2173⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z541,(R (R Z4792 u78 78) u112 112),Z541,Z541⟩,⟨Z1346,Z6218,Z1346,Z1346⟩,⟨Z2368,Z7454,Z2368,Z2368⟩,Z3491⟩,⟨⟨Z712,(R Z5022 u112 112),Z712,Z712⟩,⟨Z1599,Z6594,Z1599,Z1599⟩,⟨(R u124 (R u120 Z2703 120) 124),(R (R Z7731 u64 64) u111 111),(R u124 (R u120 Z2703 120) 124),(R u124 (R u120 Z2703 120) 124)⟩,Z3873⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4266 u102 102),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z968 u91 91),(R (R Z5453 u91 91) u102 102),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1935,(R Z6914 u111 111),Z1935,Z1935⟩,(R u57 Z2953 57)⟩,⟨⟨(R u68 Z361 68),Z4706,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1163,Z5986,Z1163,Z1163⟩,⟨Z2196,Z7243,Z2196,Z2196⟩,(R (R Z3261 u111 111) u125 125)⟩,⟨⟨(R u68 Z580 68),(R Z4824 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1473,Z6314,Z1473,Z1473⟩,⟨Z2458,(R Z7478 u64 64),Z2458,Z2458⟩,Z3613⟩,⟨⟨Z733,(R (R Z5090 u91 91) u102 102),Z733,Z733⟩,⟨Z1659,(R Z6662 u111 111),Z1659,Z1659⟩,⟨(R u117 Z2751 117),(R Z7837 u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩,(R Z3984 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4046 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z780,Z5156,Z780,Z780⟩,⟨Z1773,(R Z6745 u111 111),Z1773,Z1773⟩,(R u120 (R u117 Z2834 117) 120)⟩,⟨⟨(R u65 Z213 65),(R Z4394 u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u68 Z1013 68),(R Z5571 u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2027 u111 111),(R Z7031 u111 111),(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R u65 Z427 65),(R (R Z4753 u78 78) u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1229 u96 96),Z6082,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2266 u60 60),(R Z7342 u64 64),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3382⟩,⟨⟨(R Z646 u78 78),(R (R Z4887 u78 78) u112 112),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u32 (R u30 Z1514 30) 32),Z6414,(R u32 (R u30 Z1514 30) 32),(R u32 (R u30 Z1514 30) 32)⟩,⟨Z2582,Z7634,Z2582,Z2582⟩,Z3719⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4118,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z877,Z5234,Z877,Z877⟩,⟨(R u4 Z1822 4),Z6781,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u120 Z2899 120)⟩,⟨⟨Z281,(R Z4526 u112 112),Z281,Z281⟩,⟨Z1070,Z5723,Z1070,Z1070⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z7125 u111 111),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R u124 Z3095 124)⟩,⟨⟨(R Z491 u78 78),(R Z4775 u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1317,(R Z6166 u64 64),Z1317,Z1317⟩,⟨(R (R u109 Z2346 109) u125 125),Z7429,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3430⟩,⟨⟨(R u30 Z668 30),(R Z4965 u91 91),(R u30 Z668 30),(R u30 Z668 30)⟩,⟨(R u32 Z1562 32),(R Z6489 u64 64),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2647,(R Z7682 u111 111),Z2647,Z2647⟩,Z3782⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4196 u91 91),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z917,Z5371,Z917,Z917⟩,⟨(R u68 Z1860 68),(R Z6873 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u121 Z2933 121)⟩,⟨⟨Z333,Z4602,Z333,Z333⟩,⟨(R Z1127 u94 94),(R Z5846 u112 112),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2177,Z7194,Z2177,Z2177⟩,(R (R Z3206 u94 94) u125 125)⟩,⟨⟨(R u4 Z548 4),(R Z4798 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1363,Z6242,Z1363,Z1363⟩,⟨Z2407,(R Z7458 u111 111),Z2407,Z2407⟩,Z3500⟩,⟨⟨Z716,Z5042,Z716,Z716⟩,⟨(R Z1603 u96 96),Z6610,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u124 (R u120 Z2710 120) 124),(R Z7784 u111 111),(R u124 (R u120 Z2710 120) 124),(R u124 (R u120 Z2710 120) 124)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4294,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u4 Z976 4),(R (R Z5474 u91 91) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1945,(R Z6929 u111 111),Z1945,Z1945⟩,(R u124 (R u121 Z2975 121) 124)⟩,⟨⟨(R u68 Z371 68),(R Z4733 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1175,Z6006,Z1175,Z1175⟩,⟨Z2217,Z7259,Z2217,Z2217⟩,(R u124 (R u120 Z3301 120) 124)⟩,⟨⟨(R u68 Z587 68),(R (R Z4844 u78 78) u102 102),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1490,Z6330,Z1490,Z1490⟩,⟨Z2465,(R Z7483 u111 111),Z2465,Z2465⟩,Z3644⟩,⟨⟨Z739,(R Z5103 u102 102),Z739,Z739⟩,⟨(R u65 Z1700 65),(R Z6678 u111 111),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2761 53),(R Z7845 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R (R Z3990 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4060,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z5176 u112 112),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨Z1789,Z6752,Z1789,Z1789⟩,(R u117 Z2845 117)⟩,⟨⟨Z225,Z4414,Z225,Z225⟩,⟨(R u53 Z1027 53),Z5580,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2032,(R Z7050 u111 111),Z2032,Z2032⟩,(R u124 Z3083 124)⟩,⟨⟨Z436,(R Z4758 u78 78),Z436,Z436⟩,⟨(R u121 Z1268 121),Z6106,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u124 Z2276 124),(R (R Z7396 u64 64) u111 111),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3390⟩,⟨⟨Z656,(R Z4896 u78 78),Z656,Z656⟩,⟨(R u30 Z1518 30),Z6430,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2601,Z7654,Z2601,Z2601⟩,Z3729⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4134,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z888,Z5267,Z888,Z888⟩,⟨(R u4 Z1831 4),Z6788,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u120 Z2903 120)⟩,⟨⟨Z303,Z4546,Z303,Z303⟩,⟨(R u30 Z1090 30),(R Z5772 u112 112),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z7151 u64 64),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R u124 Z3099 124)⟩,⟨⟨Z514,(R Z4782 u78 78),Z514,Z514⟩,⟨Z1330,Z6182,Z1330,Z1330⟩,⟨Z2360,(R Z7433 u64 64),Z2360,Z2360⟩,Z3446⟩,⟨⟨(R u30 Z672 30),Z4978,(R u30 Z672 30),(R u30 Z672 30)⟩,⟨Z1568,Z6502,Z1568,Z1568⟩,⟨Z2666,Z7699,Z2666,Z2666⟩,Z3801⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4220,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z938,Z5388,Z938,Z938⟩,⟨Z1865,Z6886,Z1865,Z1865⟩,(R u121 Z2938 121)⟩,⟨⟨(R u4 Z340 4),(R Z4668 u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1135,Z5954,Z1135,Z1135⟩,⟨Z2183,Z7198,Z2183,Z2183⟩,(R Z3233 u64 64)⟩,⟨⟨(R u4 Z557 4),(R (R Z4812 u78 78) u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1395 32),Z6270,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2411,Z7464,Z2411,Z2411⟩,Z3539⟩,⟨⟨Z720,Z5067,Z720,Z720⟩,⟨(R u32 (R u30 Z1609 30) 32),Z6630,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨(R u117 Z2738 117),(R Z7790 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4314 u91 91),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u4 Z984 4),(R (R Z5493 u91 91) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1984,Z6941,Z1984,Z1984⟩,(R u121 Z2979 121)⟩,⟨⟨(R u68 Z378 68),(R Z4737 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1179,Z6022,Z1179,Z1179⟩,⟨Z2225,(R Z7269 u111 111),Z2225,Z2225⟩,Z3341⟩,⟨⟨Z595,(R (R Z4852 u78 78) u112 112),Z595,Z595⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6346 u64 64),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2475 u64 64),Z7499,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3671⟩,⟨⟨Z748,Z5113,Z748,Z748⟩,⟨Z1720,Z6694,Z1720,Z1720⟩,(R u120 (R u117 Z2783 117) 120),(R Z4006 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4080,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z814 1),Z5186,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1803,Z6760,Z1803,Z1803⟩,(R u120 Z2890 120)⟩,⟨⟨Z249,(R (R Z4488 u102 102) u112 112),Z249,Z249⟩,⟨(R u117 Z1056 117),(R Z5678 u102 102),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u120 Z2062 120),(R Z7067 u64 64),(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u124 Z3087 124)⟩,⟨⟨Z462,(R Z4763 u78 78),Z462,Z462⟩,⟨(R u121 Z1280 121),Z6122,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2290 u112 112),Z7409,(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3417⟩,⟨⟨(R u30 Z660 30),Z4919,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u32 Z1554 32),(R Z6446 u64 64),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2608,(R Z7659 u64 64),Z2608,Z2608⟩,Z3756⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4162 u112 112),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z897,(R Z5297 u112 112),Z897,Z897⟩,⟨(R u4 Z1837 4),(R Z6805 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u120 Z2907 120)⟩,⟨⟨Z316,(R Z4562 u112 112),Z316,Z316⟩,⟨Z1108,Z5788,Z1108,Z1108⟩,⟨Z2157,Z7173,Z2157,Z2157⟩,(R u124 Z3103 124)⟩,⟨⟨Z523,(R (R Z4787 u78 78) u102 102),Z523,Z523⟩,⟨(R Z1337 u94 94),Z6202,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2364,(R Z7441 u111 111),Z2364,Z2364⟩,Z3471⟩,⟨⟨Z708,(R Z5005 u112 112),Z708,Z708⟩,⟨Z1573,(R Z6530 u64 64),Z1573,Z1573⟩,⟨(R u124 Z2694 124),(R Z7711 u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4252,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z956,Z5417,Z956,Z956⟩,⟨(R u117 Z1913 117),Z6906,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R (R u121 Z2945 121) u125 125)⟩,⟨⟨(R u4 Z347 4),Z4674,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1151,Z5970,Z1151,Z1151⟩,⟨Z2187,(R Z7226 u64 64),Z2187,Z2187⟩,Z3244⟩,⟨⟨(R u4 Z564 4),(R Z4817 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u124 Z1435 124),Z6294,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2421,(R Z7471 u111 111),Z2421,Z2421⟩,Z3577⟩,⟨⟨Z724,(R Z5081 u112 112),Z724,Z724⟩,⟨(R u32 (R u30 Z1617 30) 32),Z6646,(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨(R u117 Z2744 117),(R Z7814 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,(R Z3974 u78 78)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4342 u91 91) u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u4 Z990 4),(R Z5530 u102 102),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2001,(R Z6970 u64 64),Z2001,Z2001⟩,Z2999⟩,⟨⟨(R u1 Z389 1),(R Z4742 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1184 32),Z6038,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2237 u111 111),(R (R Z7291 u64 64) u111 111),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3355⟩,⟨⟨(R Z621 u45 45),(R Z4859 u78 78),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u32 (R u30 Z1503 30) 32),Z6370,(R u32 (R u30 Z1503 30) 32),(R u32 (R u30 Z1503 30) 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7577 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3680⟩,⟨⟨(R Z755 u111 111),(R (R Z5131 u102 102) u112 112),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1746,Z6716,Z1746,Z1746⟩,Z2806,(R Z4016 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4032 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z762,Z5146,Z762,Z762⟩,⟨(R Z1764 u102 102),Z6736,(R Z1764 u102 102),(R Z1764 u102 102)⟩,(R u53 Z2821 53)⟩,⟨⟨(R u65 Z207 65),(R Z4368 u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u68 Z1008 68),Z5554,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2013,(R Z7006 u111 111),Z2013,Z2013⟩,(R u57 Z3014 57)⟩,⟨⟨(R u65 Z421 65),(R Z4750 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u120 Z1218 120),Z6070,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2242,Z7303,Z2242,Z2242⟩,Z3375⟩,⟨⟨(R u109 Z641 109),(R Z4874 u78 78),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u32 (R u30 Z1511 30) 32),(R Z6398 u64 64),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨Z2560,(R Z7604 u64 64),Z2560,Z2560⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4102,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z854 65),(R Z5221 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1816,Z6775,Z1816,Z1816⟩,(R u120 Z2895 120)⟩,⟨⟨(R (R Z276 u78 78) u102 102),Z4516,(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨(R u117 Z1065 117),(R Z5718 u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z7079 u111 111),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,(R u124 Z3092 124)⟩,⟨⟨(R Z487 u78 78),(R Z4770 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1302,Z6150,Z1302,Z1302⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),Z7423,(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,Z3425⟩,⟨⟨Z665,(R Z4945 u112 112),Z665,Z665⟩,⟨(R u32 Z1559 32),Z6470,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2635,(R Z7677 u64 64),Z2635,Z2635⟩,Z3763⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4188,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z913,Z5338,Z913,Z913⟩,⟨(R u68 Z1854 68),(R Z6853 u111 111),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u57 Z2920 57)⟩,⟨⟨Z329,Z4588,Z329,Z329⟩,⟨(R Z1124 u94 94),Z5802,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2174,Z7190,Z2174,Z2174⟩,Z3158⟩,⟨⟨(R Z543 u91 91),(R Z4793 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1347,(R Z6222 u111 111),Z1347,Z1347⟩,⟨(R u109 Z2380 109),Z7455,(R u109 Z2380 109),(R u109 Z2380 109)⟩,Z3493⟩,⟨⟨Z713,Z5028,Z713,Z713⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z6598 u64 64),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u120 Z2705 120),(R Z7732 u64 64),(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4274,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z969 u91 91),(R Z5463 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1937,(R Z6916 u64 64),Z1937,Z1937⟩,(R u57 Z2954 57)⟩,⟨⟨(R u68 Z365 68),Z4708,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1165,Z5994,Z1165,Z1165⟩,⟨Z2198,Z7244,Z2198,Z2198⟩,(R (R Z3263 u111 111) u125 125)⟩,⟨⟨(R u68 Z581 68),(R Z4825 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1484,Z6318,Z1484,Z1484⟩,⟨Z2459,Z7479,Z2459,Z2459⟩,Z3633⟩,⟨⟨Z734,(R Z5096 u91 91),Z734,Z734⟩,⟨(R u1 Z1663 1),Z6666,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z7839 u64 64),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,(R Z3986 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4048 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z805 u78 78) u96 96),(R Z5158 u112 112),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1782,(R Z6747 u64 64),Z1782,Z1782⟩,(R u120 (R u117 Z2835 117) 120)⟩,⟨⟨(R u65 Z214 65),Z4400,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u68 Z1015 68),Z5572,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2029 u111 111),(R (R Z7035 u64 64) u111 111),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨(R u65 Z428 65),(R Z4754 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1235,(R Z6090 u111 111),Z1235,Z1235⟩,⟨(R Z2267 u60 60),Z7366,(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3384⟩,⟨⟨Z653,(R (R Z4888 u78 78) u112 112),Z653,Z653⟩,⟨(R u32 (R u30 Z1515 30) 32),Z6418,(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨Z2585,Z7638,Z2585,Z2585⟩,Z3725⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4120,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z882,(R Z5257 u102 102),Z882,Z882⟩,⟨(R u4 Z1825 4),Z6784,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u120 Z2900 120)⟩,⟨⟨Z289,(R Z4528 u112 112),Z289,Z289⟩,⟨Z1076,Z5724,Z1076,Z1076⟩,⟨(R u121 Z2123 121),Z7141,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u124 Z3096 124)⟩,⟨⟨(R Z492 u78 78),(R (R Z4777 u78 78) u112 112),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1322,Z6170,Z1322,Z1322⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),Z7430,(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,Z3441⟩,⟨⟨(R u30 Z669 30),(R Z4972 u112 112),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u32 Z1563 32),(R Z6490 u64 64),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2649,(R Z7684 u64 64),Z2649,Z2649⟩,Z3787⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4198,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z922,(R Z5375 u112 112),Z922,Z922⟩,⟨(R u68 Z1862 68),(R Z6878 u111 111),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u121 Z2934 121)⟩,⟨⟨Z334,Z4614,Z334,Z334⟩,⟨(R Z1128 u94 94),(R Z5852 u112 112),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2178,Z7195,Z2178,Z2178⟩,(R (R Z3209 u94 94) u125 125)⟩,⟨⟨(R u4 Z551 4),(R (R Z4799 u78 78) u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1364,Z6246,Z1364,Z1364⟩,⟨Z2408,Z7459,Z2408,Z2408⟩,Z3501⟩,⟨⟨Z717,Z5050,Z717,Z717⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z6618 u111 111),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u53 Z2721 53),(R Z7786 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3878⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4296,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u4 Z978 4),(R Z5476 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1948,Z6935,Z1948,Z1948⟩,(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨(R u68 Z372 68),(R Z4734 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1176,Z6010,Z1176,Z1176⟩,⟨Z2219,Z7260,Z2219,Z2219⟩,Z3323⟩,⟨⟨(R u68 Z589 68),(R (R Z4847 u78 78) u102 102),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6334,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2467,(R Z7485 u64 64),Z2467,Z2467⟩,Z3645⟩,⟨⟨Z742,(R Z5108 u112 112),Z742,Z742⟩,⟨(R u65 Z1703 65),Z6682,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2763 53),(R (R Z7847 u64 64) u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R Z3994 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4062 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z5177 u112 112),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1790,Z6753,Z1790,Z1790⟩,(R u117 Z2846 117)⟩,⟨⟨Z228,Z4418,Z228,Z228⟩,⟨(R u53 Z1032 53),Z5586,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2053 u56 56),Z7053,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u124 Z3084 124)⟩,⟨⟨Z440,(R Z4759 u78 78),Z440,Z440⟩,⟨(R u121 Z1270 121),Z6110,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u124 Z2278 124),Z7398,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3412⟩,⟨⟨Z657,(R Z4897 u78 78),Z657,Z657⟩,⟨(R u30 Z1519 30),Z6434,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2602,Z7655,Z2602,Z2602⟩,Z3732⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4136,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z890,Z5276,Z890,Z890⟩,⟨(R u4 Z1833 4),Z6789,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u120 Z2904 120)⟩,⟨⟨Z304,Z4548,Z304,Z304⟩,⟨(R u30 Z1093 30),(R Z5773 u112 112),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2136,(R Z7167 u111 111),Z2136,Z2136⟩,(R u124 Z3100 124)⟩,⟨⟨Z515,(R Z4783 u78 78),Z515,Z515⟩,⟨Z1334,Z6186,Z1334,Z1334⟩,⟨Z2361,Z7435,Z2361,Z2361⟩,Z3465⟩,⟨⟨Z705,(R Z4992 u102 102),Z705,Z705⟩,⟨Z1570,Z6510,Z1570,Z1570⟩,⟨Z2669,Z7700,Z2669,Z2669⟩,Z3806⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4230,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z940,(R Z5401 u112 112),Z940,Z940⟩,⟨(R u53 Z1874 53),(R Z6898 u111 111),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u4 Z341 4),(R Z4669 u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1137,Z5958,Z1137,Z1137⟩,⟨Z2184,(R Z7199 u111 111),Z2184,Z2184⟩,(R Z3234 u64 64)⟩,⟨⟨(R u4 Z560 4),(R (R Z4814 u78 78) u102 102),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1396,Z6274,Z1396,Z1396⟩,⟨Z2418,(R Z7465 u111 111),Z2418,Z2418⟩,Z3540⟩,⟨⟨Z721,Z5072,Z721,Z721⟩,⟨(R u32 Z1611 32),Z6634,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u117 Z2740 117),(R Z7791 u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4326 u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u4 Z986 4),(R Z5498 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1986,Z6942,Z1986,Z1986⟩,(R u121 Z2980 121)⟩,⟨⟨(R u68 Z379 68),(R (R Z4739 u78 78) u102 102),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1180,(R Z6026 u64 64),Z1180,Z1180⟩,⟨Z2230,(R Z7284 u111 111),Z2230,Z2230⟩,Z3351⟩,⟨⟨Z599,(R Z4854 u78 78),Z599,Z599⟩,⟨(R Z1499 u125 125),Z6350,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2477 u64 64),(R Z7500 u64 64),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3672⟩,⟨⟨Z752,Z5114,Z752,Z752⟩,⟨Z1723,(R Z6698 u64 64),Z1723,Z1723⟩,(R u117 Z2784 117),(R Z4008 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4082,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z840 65),Z5192,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1808,(R Z6761 u111 111),Z1808,Z1808⟩,(R u120 Z2891 120)⟩,⟨⟨Z250,(R Z4506 u102 102),Z250,Z250⟩,⟨(R u117 Z1058 117),(R (R Z5687 u102 102) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u120 Z2066 120),Z7070,(R u120 Z2066 120),(R u120 Z2066 120)⟩,(R u124 Z3088 124)⟩,⟨⟨Z464,(R Z4766 u78 78),Z464,Z464⟩,⟨(R Z1282 u91 91),Z6126,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u109 Z2326 109),Z7412,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3418⟩,⟨⟨Z661,(R Z4922 u91 91),Z661,Z661⟩,⟨(R u32 Z1555 32),Z6450,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2610,(R Z7666 u64 64),Z2610,Z2610⟩,Z3758⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4166,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z899,Z5302,Z899,Z899⟩,⟨(R u4 Z1838 4),Z6825,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u120 Z2908 120)⟩,⟨⟨Z321,(R Z4564 u112 112),Z321,Z321⟩,⟨Z1114,(R Z5796 u112 112),Z1114,Z1114⟩,⟨Z2164,Z7179,Z2164,Z2164⟩,(R u124 Z3104 124)⟩,⟨⟨Z526,(R Z4788 u78 78),Z526,Z526⟩,⟨Z1338,Z6206,Z1338,Z1338⟩,⟨Z2365,Z7442,Z2365,Z2365⟩,Z3472⟩,⟨⟨Z709,Z5011,Z709,Z709⟩,⟨Z1593,Z6570,Z1593,Z1593⟩,⟨(R u124 (R u120 Z2697 120) 124),Z7718,(R u124 (R u120 Z2697 120) 124),(R u124 (R u120 Z2697 120) 124)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4254 u91 91),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z964 u91 91),(R Z5422 u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z6908,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,Z2946⟩,⟨⟨(R u4 Z351 4),Z4686,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1158,Z5974,Z1158,Z1158⟩,⟨Z2188,Z7234,Z2188,Z2188⟩,(R (R Z3258 u111 111) u125 125)⟩,⟨⟨(R u4 Z566 4),(R (R Z4819 u78 78) u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u124 Z1436 124),Z6298,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R Z2423 u45 45),Z7474,(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3581⟩,⟨⟨Z725,Z5082,Z725,Z725⟩,⟨(R u32 (R u30 Z1618 30) 32),(R Z6650 u64 64),(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨(R u117 Z2745 117),Z7833,(R u117 Z2745 117),(R u117 Z2745 117)⟩,(R Z3976 u78 78)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4346 u91 91),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u68 Z999 68),Z5533,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2004,(R Z6981 u64 64),Z2004,Z2004⟩,(R u57 Z3010 57)⟩,⟨⟨(R u1 Z392 1),(R (R Z4744 u78 78) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1205 u56 56),Z6042,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2238 u111 111),Z7295,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3357⟩,⟨⟨Z637,(R (R Z4861 u78 78) u112 112),Z637,Z637⟩,⟨(R u32 (R u30 Z1504 30) 32),Z6374,(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7587 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3682⟩,⟨⟨(R Z756 u111 111),(R Z5132 u102 102),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R Z1760 u102 102),Z6725,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u53 Z2817 53),(R (R Z4022 u78 78) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24523 ok24523)
